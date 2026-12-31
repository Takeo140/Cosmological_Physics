License Apache-2.0  Takeo Yamamoto
/-!
# 先端科学・理論物理学のビッグアイデア 第2集（#11〜#20）：Lean 4 形式化コレクション

外部ライブラリ（Mathlib 等）に依存せず、Lean 4 コアのみでそのまま型検査できる
自己完結型の形式化コードです。全テーマで `sorry` なしの完全証明を収録しています。

検証方法:
  - ローカル環境: `lean BigIdeasFrontier.lean`
  - ブラウザ環境: https://live.lean-lang.org/ に貼り付けて実行
-/

/-!
## 11. ベルの不等式と量子非局所性（CHSH不等式と局所実在論の限界）
-/
namespace BellCHSH

/-- 局所隠れた変数モデルにおける2値測定結果（±1） -/
def IsSpin (x : Int) : Prop := x = 1 ∨ x = -1

/-- CHSH 相関量 S = a₀b₀ + a₀b₁ + a₁b₀ - a₁b₁ -/
def chshValue (a0 a1 b0 b1 : Int) : Int :=
  a0 * b0 + a0 * b1 + a1 * b0 - a1 * b1

/-- 古典・局所実在論の限界（Bell–CHSH の不等式）：|S| ≤ 2 -/
theorem chsh_classical_bound (a0 a1 b0 b1 : Int)
    (ha0 : IsSpin a0) (ha1 : IsSpin a1)
    (hb0 : IsSpin b0) (hb1 : IsSpin b1) :
    -2 ≤ chshValue a0 a1 b0 b1 ∧ chshValue a0 a1 b0 b1 ≤ 2 := by
  rcases ha0 with rfl | rfl <;>
  rcases ha1 with rfl | rfl <;>
  rcases hb0 with rfl | rfl <;>
  rcases hb1 with rfl | rfl <;>
  decide

/-- 量子/非局所相関（Popescu–Rohrlich ボックス）は古典限界 2 を厳密に破り得る -/
theorem nonlocal_pr_box_violates_chsh :
    ∃ e00 e01 e10 e11 : Int,
      IsSpin e00 ∧ IsSpin e01 ∧ IsSpin e10 ∧ IsSpin e11 ∧
      2 < e00 + e01 + e10 - e11 := by
  refine ⟨1, 1, 1, -1, ?_⟩
  decide

end BellCHSH


/-!
## 12. ネーターの定理（対称性と保存則の対応・離散運動量保存）
-/
namespace Noether

/-- 並進対称な2体相互作用の離散運動ステップ -/
structure TwoBodyState where
  x1 : Int
  x2 : Int
  p1 : Int
  p2 : Int

/-- 全運動量 P = p₁ + p₂ -/
def totalMomentum (s : TwoBodyState) : Int := s.p1 + s.p2

/-- 並進不変なポテンシャルから導かれる作用・反作用（F₁ = -F₂）による時間発展 -/
def symStep (force : Int → Int) (s : TwoBodyState) : TwoBodyState :=
  let f := force (s.x2 - s.x1)
  { x1 := s.x1 + s.p1
    x2 := s.x2 + s.p2
    p1 := s.p1 + f
    p2 := s.p2 - f }

/-- n ステップ時間発展 -/
def evolve (force : Int → Int) : Nat → TwoBodyState → TwoBodyState
  | 0,     s => s
  | n + 1, s => symStep force (evolve force n s)

/-- 1ステップで全運動量が厳密に保存される -/
theorem momentum_conserved_step (force : Int → Int) (s : TwoBodyState) :
    totalMomentum (symStep force s) = totalMomentum s := by
  unfold totalMomentum symStep
  dsimp
  omega

/-- 離散版ネーターの定理：並進対称な任意の力法則のもとで、全時刻にわたって運動量が保存される -/
theorem momentum_conserved_all_time (force : Int → Int) (s : TwoBodyState) :
    ∀ n : Nat, totalMomentum (evolve force n s) = totalMomentum s
  | 0     => rfl
  | n + 1 => by
      simp only [evolve]
      rw [momentum_conserved_step, momentum_conserved_all_time force s n]

/-- 抽象ネーター保存則：局所カレントの流入と流出が一致するなら総量は不変 -/
theorem current_conservation_implies_invariant (Q_before Q_after J_in J_out : Int)
    (h_cont : Q_after - Q_before = J_in - J_out)
    (h_periodic : J_in = J_out) :
    Q_after = Q_before := by
  omega

end Noether


/-!
## 13. 量子クローン不可能定理（線形性と量子情報の複製制約）
-/
namespace NoCloning

/-- 1量子ビットの振幅ベクトル (|0⟩, |1⟩) -/
structure Vec2 where
  c0 : Int
  c1 : Int

/-- 2量子ビットの振幅ベクトル (|00⟩, |01⟩, |10⟩, |11⟩) -/
structure Vec4 where
  c00 : Int
  c01 : Int
  c10 : Int
  c11 : Int

def add2 (u v : Vec2) : Vec2 := ⟨u.c0 + v.c0, u.c1 + v.c1⟩
def add4 (u v : Vec4) : Vec4 := ⟨u.c00 + v.c00, u.c01 + v.c01, u.c10 + v.c10, u.c11 + v.c11⟩

def ket0 : Vec2 := ⟨1, 0⟩
def ket1 : Vec2 := ⟨0, 1⟩
def ketPlusUnnorm : Vec2 := add2 ket0 ket1

def cloneTarget0 : Vec4 := ⟨1, 0, 0, 0⟩      -- |00⟩
def cloneTarget1 : Vec4 := ⟨0, 0, 0, 1⟩      -- |11⟩
def cloneTargetPlus : Vec4 := ⟨1, 1, 1, 1⟩   -- (|0⟩ + |1⟩) ⊗ (|0⟩ + |1⟩)

/-- 量子クローン不可能定理：
    基底状態 |0⟩, |1⟩ とその重ね合わせ |0⟩+|1⟩ を同時に複製する線形演算子は存在しない -/
theorem no_cloning (clone : Vec2 → Vec4)
    (h_lin : ∀ u v, clone (add2 u v) = add4 (clone u) (clone v))
    (h0 : clone ket0 = cloneTarget0)
    (h1 : clone ket1 = cloneTarget1)
    (hp : clone ketPlusUnnorm = cloneTargetPlus) : False := by
  have h_eq : cloneTargetPlus = add4 cloneTarget0 cloneTarget1 := by
    calc cloneTargetPlus
      _ = clone ketPlusUnnorm := hp.symm
      _ = clone (add2 ket0 ket1) := rfl
      _ = add4 (clone ket0) (clone ket1) := h_lin ket0 ket1
      _ = add4 cloneTarget0 cloneTarget1 := by rw [h0, h1]
  have h_cross : cloneTargetPlus.c01 = (add4 cloneTarget0 cloneTarget1).c01 :=
    congrArg Vec4.c01 h_eq
  dsimp [cloneTargetPlus, add4, cloneTarget0, cloneTarget1] at h_cross
  omega

end NoCloning


/-!
## 14. カオス理論とリアプノフ不安定性（バタフライ効果）
-/
namespace Chaos

/-- 2の累乗（正のリアプノフ指数 λ = 2 の離散増幅度） -/
def pow2 : Nat → Nat
  | 0     => 1
  | n + 1 => 2 * pow2 n

/-- 任意の自然数 n について n < 2^n -/
theorem nat_lt_pow2 : ∀ n : Nat, n < pow2 n
  | 0     => by simp [pow2]
  | n + 1 => by
      have ih := nat_lt_pow2 n
      simp [pow2]
      omega

/-- バタフライ効果（指数関数的誤差拡大）：
    毎ステップ誤差が2倍以上に広がる力学系では、時刻 n の誤差は δ₀ * 2^n 以上になる -/
theorem butterfly_effect (err : Nat → Nat)
    (h_lyap : ∀ n, 2 * err n ≤ err (n + 1)) :
    ∀ n : Nat, err 0 * pow2 n ≤ err n
  | 0     => by simp [pow2]
  | n + 1 => by
      have ih := butterfly_effect err h_lyap n
      have hstep := h_lyap n
      simp only [pow2]
      calc err 0 * (2 * pow2 n)
        _ = 2 * (err 0 * pow2 n) := by
              rw [← Nat.mul_assoc, Nat.mul_comm (err 0) 2, Nat.mul_assoc]
        _ ≤ 2 * err n := Nat.mul_le_mul_left 2 ih
        _ ≤ err (n + 1) := hstep

/-- 有限精度の予測不可能性：初期誤差が 1 以上あれば、どんな閾値 M も有限時間で必ず突破する -/
theorem finite_horizon_unpredictable (err : Nat → Nat)
    (h_init : 1 ≤ err 0)
    (h_lyap : ∀ n, 2 * err n ≤ err (n + 1))
    (threshold : Nat) :
    ∃ n : Nat, threshold < err n := by
  refine ⟨threshold, ?_⟩
  have h1 : threshold < pow2 threshold := nat_lt_pow2 threshold
  have h2 : pow2 threshold ≤ err 0 * pow2 threshold := by
    have := Nat.mul_le_mul_right (pow2 threshold) h_init
    simpa using this
  have h3 : err 0 * pow2 threshold ≤ err threshold :=
    butterfly_effect err h_lyap threshold
  exact Nat.lt_of_lt_of_le h1 (Nat.le_trans h2 h3)

end Chaos


/-!
## 15. 進化ゲーム理論と囚人のジレンマ（ナッシュ均衡と協力のパラドックス）
-/
namespace EvolutionaryGame

inductive Action where
  | Cooperate
  | Defect

/-- 囚人のジレンマの利得行列（T > R > P > S） -/
structure PDMatrix where
  T : Int  -- 裏切り誘惑 (Temptation)
  R : Int  -- 相互協力報酬 (Reward)
  P : Int  -- 相互裏切り罰 (Punishment)
  S : Int  -- お人好し損失 (Sucker)
  h_TR : R < T
  h_RP : P < R
  h_PS : S < P

/-- プレイヤー1の利得 -/
def payoff (m : PDMatrix) (me opp : Action) : Int :=
  match me, opp with
  | .Cooperate, .Cooperate => m.R
  | .Cooperate, .Defect    => m.S
  | .Defect,    .Cooperate => m.T
  | .Defect,    .Defect    => m.P

/-- 裏切りは相手の手によらず厳密支配戦略 -/
theorem defect_strictly_dominates (m : PDMatrix) (opp : Action) :
    payoff m .Cooperate opp < payoff m .Defect opp := by
  cases opp
  · exact m.h_TR
  · exact m.h_PS

/-- (裏切り, 裏切り) はナッシュ均衡 -/
theorem mutual_defect_is_nash (m : PDMatrix) (alt : Action) :
    payoff m alt .Defect ≤ payoff m .Defect .Defect := by
  cases alt
  · have := m.h_PS; dsimp [payoff]; omega
  · dsimp [payoff]; exact Int.le_refl _

/-- 社会的ジレンマ：相互協力はナッシュ均衡（相互裏切り）を厳密にパレート支配する -/
theorem dilemma_inefficiency (m : PDMatrix) :
    payoff m .Defect .Defect < payoff m .Cooperate .Cooperate :=
  m.h_RP

end EvolutionaryGame


/-!
## 16. 一般相対論のシュワルツシルト半径と事象の地平面（因果律の境界）
-/
namespace BlackHole

/-- 離散・整数スケールでの重力定数 G, 質量 M, 光速 c の組 -/
structure SchwarzschildConfig where
  twoGM : Nat  -- 2GM に対応
  cSq   : Nat  -- c² に対応
  h_c_pos : 0 < cSq

/-- 位置 r が事象の地平面の内側にある条件: r * c² < 2GM -/
def insideHorizon (cfg : SchwarzschildConfig) (r : Nat) : Prop :=
  r * cfg.cSq < cfg.twoGM

/-- 脱出条件（古典脱出速度が光速以下で足りる）: 2GM ≤ r * v² -/
def canEscapeWith (cfg : SchwarzschildConfig) (r vSq : Nat) : Prop :=
  cfg.twoGM ≤ r * vSq

/-- 事象の地平面の内側では、光速（v² ≤ c²）をもってしても重力圏から脱出できない -/
theorem no_escape_inside_horizon (cfg : SchwarzschildConfig) (r vSq : Nat)
    (h_in : insideHorizon cfg r) (h_rel : vSq ≤ cfg.cSq) :
    ¬ canEscapeWith cfg r vSq := by
  intro h_esc
  unfold insideHorizon at h_in
  unfold canEscapeWith at h_esc
  have h_bound : r * vSq ≤ r * cfg.cSq := Nat.mul_le_mul_left r h_rel
  omega

/-- ホーキング・ブラックホール単調性：質量が大きいほど事象の地平面の外側半径条件も厳しくなる -/
theorem heavier_bh_holds_more (cfg1 cfg2 : SchwarzschildConfig)
    (h_same_c : cfg1.cSq = cfg2.cSq)
    (h_mass : cfg1.twoGM ≤ cfg2.twoGM) (r : Nat)
    (h_in : insideHorizon cfg1 r) :
    insideHorizon cfg2 r := by
  unfold insideHorizon at *
  rw [← h_same_c]
  exact Nat.lt_of_lt_of_le h_in h_mass

end BlackHole


/-!
## 17. 熱力学的不確定性関係（TUR：精度と散逸のトレードオフ）
-/
namespace TUR

/-- 非平衡定常カレントの統計量（除算なしの整数形式） -/
structure CurrentStats where
  kB    : Nat  -- ボルツマン定数スケール
  sigma : Nat  -- エントロピー生成率 Σ
  meanJ : Nat  -- 平均カレント ⟨J⟩
  varJ  : Nat  -- 分散 Var(J)
  h_kB_pos : 0 < kB
  /-- 熱力学的不確定性関係: 2 k_B ⟨J⟩² ≤ Σ Var(J) -/
  h_tur : 2 * kB * (meanJ * meanJ) ≤ sigma * varJ

/-- 高い相対精度（Var(J) * K ≤ ⟨J⟩²、Var(J) > 0）を達成するには、最低でも 2 k_B K の散逸が必要 -/
theorem precision_requires_dissipation (s : CurrentStats) (K : Nat)
    (h_var_pos : 0 < s.varJ)
    (h_prec : s.varJ * K ≤ s.meanJ * s.meanJ) :
    2 * s.kB * K ≤ s.sigma := by
  have h1 : 2 * s.kB * (s.varJ * K) ≤ 2 * s.kB * (s.meanJ * s.meanJ) :=
    Nat.mul_le_mul_left (2 * s.kB) h_prec
  have h2 : 2 * s.kB * (s.varJ * K) ≤ s.sigma * s.varJ :=
    Nat.le_trans h1 s.h_tur
  have h3 : s.varJ * (2 * s.kB * K) ≤ s.varJ * s.sigma := by
    have h_l : s.varJ * (2 * s.kB * K) = 2 * s.kB * (s.varJ * K) := by
      rw [← Nat.mul_assoc, Nat.mul_comm s.varJ (2 * s.kB), Nat.mul_assoc]
    have h_r : s.varJ * s.sigma = s.sigma * s.varJ := Nat.mul_comm _ _
    rw [h_l, h_r]
    exact h2
  exact Nat.le_of_mul_le_mul_left h3 h_var_pos

/-- 散逸ゼロ（熱平衡 Σ = 0）のもとでは、正の平均カレントを維持できない -/
theorem zero_dissipation_implies_zero_current (s : CurrentStats) (h_eq : s.sigma = 0) :
    s.meanJ = 0 := by
  have h := s.h_tur
  rw [h_eq, Nat.zero_mul] at h
  have h_prod_zero : 2 * s.kB * (s.meanJ * s.meanJ) = 0 := by omega
  have h_pos_coeff : 0 < 2 * s.kB := by
    have := s.h_kB_pos
    omega
  have h_sq_zero : s.meanJ * s.meanJ = 0 :=
    (Nat.mul_eq_zero.mp h_prod_zero).resolve_left (by omega)
  cases Nat.mul_eq_zero.mp h_sq_zero with
  | inl h0 => exact h0
  | inr h0 => exact h0

end TUR


/-!
## 18. 情報理論のデータ処理不等式（情報処理は情報を増やせない）
-/
namespace InfoTheory

/-- マルコフ連鎖 X → Y → Z の相互情報量・条件付き相互情報量関係 -/
structure MarkovChainInfo where
  I_XY   : Int  -- I(X; Y)
  I_XZ   : Int  -- I(X; Z)
  I_XZ_Y : Int  -- I(X; Z | Y)
  I_XY_Z : Int  -- I(X; Y | Z)
  /-- 連鎖律: I(X; Y) + I(X; Z | Y) = I(X; Z) + I(X; Y | Z) -/
  h_chain : I_XY + I_XZ_Y = I_XZ + I_XY_Z
  /-- マルコフ性: Y を知れば X と Z は条件付き独立 ⇒ I(X; Z | Y) = 0 -/
  h_markov : I_XZ_Y = 0
  /-- 条件付き相互情報量の非負性 -/
  h_nonneg : 0 ≤ I_XY_Z

/-- データ処理不等式（DPI）: いかなる後処理 X → Y → Z を行っても情報は増えない -/
theorem data_processing_inequality (mc : MarkovChainInfo) :
    mc.I_XZ ≤ mc.I_XY := by
  have := mc.h_chain
  have := mc.h_markov
  have := mc.h_nonneg
  omega

/-- 多段データ処理不等式: X → Y → Z → W でも I(X; W) ≤ I(X; Y) -/
theorem dpi_two_step (I_XY I_XZ I_XW : Int)
    (h1 : I_XZ ≤ I_XY) (h2 : I_XW ≤ I_XZ) :
    I_XW ≤ I_XY :=
  Int.le_trans h2 h1

end InfoTheory


/-!
## 19. 生態系のロトカ・ヴォルテラ共存条件（捕食者・被食者ダイナミクス）
-/
namespace LotkaVolterra

/-- ロトカ・ヴォルテラ方程式のパラメータと正の共存平衡点 -/
structure LVModel where
  alpha : Int  -- 被食者の自然増加率
  beta  : Int  -- 捕食率
  delta : Int  -- 捕食者の増殖効率
  gamma : Int  -- 捕食者の死亡率
  xStar : Int  -- 被食者の平衡個体数
  yStar : Int  -- 捕食者の平衡個体数
  h_beta_pos  : 0 < beta
  h_delta_pos : 0 < delta
  h_eq_prey   : alpha = beta * yStar
  h_eq_pred   : delta * xStar = gamma

/-- 被食者の純変化率 dx/dt = x * (α - βy) -/
def dPrey (m : LVModel) (x y : Int) : Int :=
  x * (m.alpha - m.beta * y)

/-- 捕食者の純変化率 dy/dt = y * (δx - γ) -/
def dPred (m : LVModel) (x y : Int) : Int :=
  y * (m.delta * x - m.gamma)

/-- 共存平衡点 (x*, y*) では両種の個体数変化率が同時にゼロになる -/
theorem equilibrium_is_stationary (m : LVModel) :
    dPrey m m.xStar m.yStar = 0 ∧ dPred m m.xStar m.yStar = 0 := by
  constructor
  · unfold dPrey
    rw [m.h_eq_prey]
    simp
  · unfold dPred
    rw [m.h_eq_pred]
    simp

/-- 捕食者が平衡より少ないとき（y < y*）、被食者個体数は増加する -/
theorem prey_grows_below_pred_eq (m : LVModel) (x y : Int)
    (hx : 0 < x) (hy : y < m.yStar) :
    0 < dPrey m x y := by
  unfold dPrey
  rw [m.h_eq_prey]
  have h1 : m.beta * y < m.beta * m.yStar :=
    Int.mul_lt_mul_of_pos_left hy m.h_beta_pos
  have h2 : 0 < m.beta * m.yStar - m.beta * y := by omega
  exact Int.mul_pos hx h2

/-- 被食者が平衡より少ないとき（x < x*）、捕食者個体数は減少する -/
theorem pred_declines_below_prey_eq (m : LVModel) (x y : Int)
    (hy : 0 < y) (hx : x < m.xStar) :
    dPred m x y < 0 := by
  unfold dPred
  rw [← m.h_eq_pred]
  have h1 : m.delta * x < m.delta * m.xStar :=
    Int.mul_lt_mul_of_pos_left hx m.h_delta_pos
  have h2 : 0 < m.delta * m.xStar - m.delta * x := by omega
  have hpos : 0 < y * (m.delta * m.xStar - m.delta * x) := Int.mul_pos hy h2
  have hneg : y * (m.delta * x - m.delta * m.xStar) = -(y * (m.delta * m.xStar - m.delta * x)) := by
    have hsub : m.delta * x - m.delta * m.xStar = -(m.delta * m.xStar - m.delta * x) := by omega
    rw [hsub, Int.mul_neg]
  rw [hneg]
  omega

end LotkaVolterra


/-!
## 20. 自発的対称性の破れ（ヒッグス型メキシカンハット・ポテンシャル）
-/
namespace SymmetryBreaking

/-- 整数の2乗（非負性を構成的に保証） -/
def sq (x : Int) : Int :=
  Int.ofNat (x.natAbs * x.natAbs)

theorem sq_neg (x : Int) : sq (-x) = sq x := by
  unfold sq
  simp [Int.natAbs_neg]

theorem sq_nonneg (x : Int) : 0 ≤ sq x := by
  unfold sq
  exact Int.natCast_nonneg _

theorem sq_pos_of_ne_zero (x : Int) (h : x ≠ 0) : 0 < sq x := by
  unfold sq
  have habs : 0 < x.natAbs := by omega
  have hmul : 0 < x.natAbs * x.natAbs := Nat.mul_pos habs habs
  omega

/-- メキシカンハット（二重井戸）ポテンシャル: V(φ) = (φ² - v²)² -/
def potential (v phi : Int) : Int :=
  sq (sq phi - sq v)

/-- ラグランジアン／ポテンシャルは Z₂ 対称性 φ ↦ -φ を持つ -/
theorem potential_symmetric (v phi : Int) :
    potential v (-phi) = potential v phi := by
  unfold potential
  rw [sq_neg]

/-- ポテンシャルは常に非負 -/
theorem potential_nonneg (v phi : Int) :
    0 ≤ potential v phi :=
  sq_nonneg _

/-- φ = ±v が大域的最小エネルギー（縮退した真空状態）を達成する -/
theorem vacua_have_zero_energy (v : Int) :
    potential v v = 0 ∧ potential v (-v) = 0 := by
  constructor
  · unfold potential sq; simp
  · rw [potential_symmetric]; unfold potential sq; simp

/-- v ≠ 0 のとき、対称な原点 φ = 0 は真空よりエネルギーが厳密に高く不安定 -/
theorem symmetric_origin_unstable (v : Int) (hv : v ≠ 0) :
    potential v v < potential v 0 := by
  have hv_pos : 0 < sq v := sq_pos_of_ne_zero v hv
  have h_orig : potential v 0 = sq (0 - sq v) := rfl
  have h_vac : potential v v = 0 := (vacua_have_zero_energy v).1
  rw [h_vac, h_orig]
  exact sq_pos_of_ne_zero (0 - sq v) (by omega)

/-- 真空は対称性を自発的に破る（v ≠ -v であり、φ ↦ -φ の下で不変でない） -/
theorem vacuum_breaks_symmetry (v : Int) (hv : v ≠ 0) :
    v ≠ -v := by
  omega

end SymmetryBreaking

/-! ## Refinement: reusable consequences of the CHSH model -/
namespace BigIdeasFrontierRefinement

/-- A spin outcome squares to one. -/
theorem spin_mul_self {x : Int} (h : BellCHSH.IsSpin x) : x * x = 1 := by
  rcases h with rfl | rfl <;> decide

/-- A spin outcome lies between -1 and 1. -/
theorem spin_bounds {x : Int} (h : BellCHSH.IsSpin x) :
    -1 <= x ∧ x <= 1 := by
  rcases h with rfl | rfl <;> omega

/-- Flipping a spin outcome gives a spin outcome. -/
theorem spin_neg {x : Int} (h : BellCHSH.IsSpin x) :
    BellCHSH.IsSpin (-x) := by
  rcases h with rfl | rfl
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Upper half of the classical CHSH bound, as a standalone lemma. -/
theorem chsh_le_two (a0 a1 b0 b1 : Int)
    (ha0 : BellCHSH.IsSpin a0) (ha1 : BellCHSH.IsSpin a1)
    (hb0 : BellCHSH.IsSpin b0) (hb1 : BellCHSH.IsSpin b1) :
    BellCHSH.chshValue a0 a1 b0 b1 <= 2 :=
  (BellCHSH.chsh_classical_bound a0 a1 b0 b1 ha0 ha1 hb0 hb1).2

/-- Lower half of the classical CHSH bound, as a standalone lemma. -/
theorem neg_two_le_chsh (a0 a1 b0 b1 : Int)
    (ha0 : BellCHSH.IsSpin a0) (ha1 : BellCHSH.IsSpin a1)
    (hb0 : BellCHSH.IsSpin b0) (hb1 : BellCHSH.IsSpin b1) :
    -2 <= BellCHSH.chshValue a0 a1 b0 b1 :=
  (BellCHSH.chsh_classical_bound a0 a1 b0 b1 ha0 ha1 hb0 hb1).1

/-- The all-up assignment saturates the classical bound. -/
theorem chsh_all_up : BellCHSH.chshValue 1 1 1 1 = 2 := rfl

end BigIdeasFrontierRefinement
