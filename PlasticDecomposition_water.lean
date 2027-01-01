License Apache 2.0  Takeo Yamamoto
/-- 加水分解が起こる環境 -/
inductive Environment where
  | water    -- 水中（淡水）
  | seawater -- 海中（塩分・イオンを含む）
  deriving Repr, DecidableEq

/-- プラスチックの状態（未分解の結合数と、分解で生じたモノマー数） -/
structure Plastic where
  remainingBonds : Nat
  monomers       : Nat
  deriving Repr, DecidableEq

/-- 環境ごとの1ステップあたりの加水分解速度（いずれも正の値） -/
def cleavageRate : Environment → Nat
  | .water    => 1
  | .seawater => 2

theorem cleavageRate_pos (env : Environment) : cleavageRate env > 0 := by
  cases env <;> decide

/-- 完全に加水分解された状態かどうかの述語 -/
def Plastic.isCompletelyHydrolyzed (p : Plastic) : Prop :=
  p.remainingBonds = 0

/-- 1ステップ分の加水分解反応（結合を切り、同数のモノマーを生じる） -/
def hydrolyzeStep (env : Environment) (p : Plastic) : Plastic :=
  let cleaved := min p.remainingBonds (cleavageRate env)
  { remainingBonds := p.remainingBonds - cleaved
    monomers       := p.monomers + cleaved }

/-- nステップ後の状態 -/
def hydrolyzeN (env : Environment) : Nat → Plastic → Plastic
  | 0,     p => p
  | n + 1, p => hydrolyzeStep env (hydrolyzeN env n p)

/-- 定理1：質量保存則（未分解の結合数とモノマー数の合計は常に一定） -/
theorem mass_conservation (env : Environment) (p : Plastic) :
    (hydrolyzeStep env p).remainingBonds + (hydrolyzeStep env p).monomers =
    p.remainingBonds + p.monomers := by
  simp [hydrolyzeStep]
  omega

/-- nステップ経過しても質量保存則が成り立つ -/
theorem mass_conservation_n (env : Environment) (n : Nat) (p : Plastic) :
    (hydrolyzeN env n p).remainingBonds + (hydrolyzeN env n p).monomers =
    p.remainingBonds + p.monomers := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [hydrolyzeN]
    rw [mass_conservation]
    exact ih

/-- 1ステップごとの未分解結合数の上界 -/
theorem hydrolyzeStep_le (env : Environment) (p : Plastic) :
    (hydrolyzeStep env p).remainingBonds ≤ p.remainingBonds - cleavageRate env := by
  simp [hydrolyzeStep]
  omega

/-- nステップ後の未分解結合数の上界 -/
theorem hydrolyzeN_le (env : Environment) (n : Nat) (p : Plastic) :
    (hydrolyzeN env n p).remainingBonds ≤ p.remainingBonds - n * cleavageRate env := by
  induction n with
  | zero =>
    simp [hydrolyzeN]
  | succ n ih =>
    simp [hydrolyzeN]
    have hstep := hydrolyzeStep_le env (hydrolyzeN env n p)
    have : (n + 1) * cleavageRate env = n * cleavageRate env + cleavageRate env :=
      Nat.succ_mul n (cleavageRate env)
    omega

/-- 定理2：水中・海中のどちらでも、有限ステップで必ず完全に加水分解される -/
theorem complete_hydrolysis_in_finite_steps (env : Environment) (p : Plastic) :
    ∃ n : Nat, (hydrolyzeN env n p).isCompletelyHydrolyzed := by
  refine ⟨p.remainingBonds, ?_⟩
  unfold Plastic.isCompletelyHydrolyzed
  have h := hydrolyzeN_le env p.remainingBonds p
  have hrate := cleavageRate_pos env
  have hmul : p.remainingBonds ≤ p.remainingBonds * cleavageRate env :=
    Nat.le_mul_of_pos_right p.remainingBonds hrate
  omega

/-- 定理3：一度完全に加水分解されると、その後も元に戻らない（不可逆性） -/
theorem stays_completely_hydrolyzed (env : Environment) (p : Plastic)
    (h : p.isCompletelyHydrolyzed) :
    (hydrolyzeStep env p).isCompletelyHydrolyzed := by
  unfold Plastic.isCompletelyHydrolyzed at *
  simp [hydrolyzeStep, h]

-- 動作確認例（初期結合数 5 のプラスチックを海中・水中で分解）
#eval hydrolyzeN .seawater 3 { remainingBonds := 5, monomers := 0 }
-- 結果: { remainingBonds := 0, monomers := 5 }

#eval hydrolyzeN .water 5 { remainingBonds := 5, monomers := 0 }
-- 結果: { remainingBonds := 0, monomers := 5 }
