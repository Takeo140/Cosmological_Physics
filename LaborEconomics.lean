License Apache-2.0  Takeo Yamamoto
/-
  労働経済学の基礎 (Lean 4、Mathlib 不要)
  量は整数で表す。
-/
namespace LaborEconomics

/-! ## 1. 競争・買手独占・最低賃金
    労働の限界収入生産物 a - bL、労働供給 (賃金) c + dL -/

structure Market where
  a : Int
  b : Int
  c : Int
  d : Int

def wage (m : Market) (L : Int) : Int := m.c + m.d * L
def mrp (m : Market) (L : Int) : Int := m.a - m.b * L

def Competitive (m : Market) (L : Int) : Prop := mrp m L = wage m L
/-- 限界労働費用は c + 2dL -/
def Monopsony (m : Market) (L : Int) : Prop := mrp m L = m.c + 2 * (m.d * L)

/-- 買手独占の雇用は競争均衡より少ない -/
theorem monopsony_employs_less (m : Market) (Lc Lm : Int)
    (hc : Competitive m Lc) (hm : Monopsony m Lm)
    (hb : 0 ≤ m.b) (hd : 0 < m.d) (hL : 0 < Lc) : Lm < Lc := by
  unfold Competitive mrp wage at hc
  unfold Monopsony mrp at hm
  apply Classical.byContradiction
  intro h
  have hle : Lc ≤ Lm := by omega
  have h1 := Int.mul_le_mul_of_nonneg_left hle hb
  have h2 := Int.mul_le_mul_of_nonneg_left hle (Int.le_of_lt hd)
  have h3 := Int.mul_pos hd hL
  omega

/-- 買手独占の下で、独占賃金と競争賃金の間の最低賃金は雇用を減らさない。
    L は最低賃金 wmin で供給される労働量 -/
theorem minimum_wage_monopsony (m : Market) (Lc Lm L wmin : Int)
    (hc : Competitive m Lc) (hd : 0 < m.d) (hb : 0 ≤ m.b)
    (hs : wage m L = wmin)
    (lo : wage m Lm ≤ wmin) (hi : wmin ≤ wage m Lc) :
    Lm ≤ L ∧ L ≤ Lc ∧ wmin ≤ mrp m L := by
  unfold wage at hs lo hi
  have h1 : Lm ≤ L := by
    apply Classical.byContradiction
    intro h
    have := Int.mul_lt_mul_of_pos_left (show L < Lm by omega) hd
    omega
  have h2 : L ≤ Lc := by
    apply Classical.byContradiction
    intro h
    have := Int.mul_lt_mul_of_pos_left (show Lc < L by omega) hd
    omega
  refine ⟨h1, h2, ?_⟩
  unfold Competitive mrp wage at hc
  have := Int.mul_le_mul_of_nonneg_left h2 hb
  unfold mrp
  omega

/-! ## 2. 失業のフロー: 労働力 N、離職率 s%、就職率 f% -/

/-- 定常状態: 失業への流入 = 失業からの流出 -/
def Steady (s f N U : Nat) : Prop := s * (N - U) = f * U

/-- 就職率が高い経済は定常失業が多くならない -/
theorem finding_rate_lowers_unemployment (s f f' N U U' : Nat)
    (hs : 0 < s) (hf : f ≤ f') (hN : U' ≤ N)
    (h : Steady s f N U) (h' : Steady s f' N U') : U' ≤ U := by
  unfold Steady at h h'
  apply Classical.byContradiction
  intro c
  have hlt : U < U' := by omega
  have x : s * (N - U') < s * (N - U) := Nat.mul_lt_mul_of_pos_left (by omega) hs
  have y : f * U ≤ f' * U' := Nat.mul_le_mul hf (Nat.le_of_lt hlt)
  omega

/-! ## 3. 職探し (有限期間の McCall 型、割引なし)
    毎期、賃金を一様に1つ提示され、受諾するか失業給付を得て待つ -/

def total (ws : List Nat) (v : Nat) : Nat :=
  ws.foldr (fun w acc => max w v + acc) 0

/-- 残り t 回の機会を持つときの留保賃金 -/
def reservation (ws : List Nat) (b : Nat) : Nat → Nat
  | 0     => b
  | t + 1 => b + total ws (reservation ws b t) / ws.length

theorem total_mono (ws : List Nat) {v v' : Nat} (h : v ≤ v') :
    total ws v ≤ total ws v' := by
  induction ws with
  | nil => exact Nat.le_refl _
  | cons w t ih => simp only [total, List.foldr] at *; omega

theorem avg_mono (ws : List Nat) {v v' : Nat} (h : v ≤ v') :
    total ws v / ws.length ≤ total ws v' / ws.length := by
  rcases Nat.eq_zero_or_pos ws.length with hz | hz
  · simp [hz]
  · rw [Nat.le_div_iff_mul_le hz]
    exact Nat.le_trans (Nat.div_mul_le_self _ _) (total_mono ws h)

/-- 失業給付が高いほど留保賃金は下がらない -/
theorem benefit_raises_reservation (ws : List Nat) (b b' t : Nat) (h : b ≤ b') :
    reservation ws b t ≤ reservation ws b' t := by
  induction t with
  | zero => exact h
  | succ t ih =>
    exact Nat.add_le_add h (avg_mono ws ih)

/-- 残りの機会が多いほど留保賃金は下がらない -/
theorem horizon_raises_reservation (ws : List Nat) (b t : Nat) :
    reservation ws b t ≤ reservation ws b (t + 1) := by
  induction t with
  | zero => exact Nat.le_add_right _ _
  | succ t ih =>
    exact Nat.add_le_add_left (avg_mono ws ih) b

/-! ## 4. 賃金格差の Oaxaca–Blinder 分解
    賃金 = 切片 α + 収益率 β × 属性 x -/

structure Group where
  α : Int
  β : Int
  x : Int

def pay (g : Group) : Int := g.α + g.β * g.x

/-- 属性の差で説明される部分 (基準の収益率を指定) -/
def explained (A B : Group) (β : Int) : Int := β * (A.x - B.x)
def unexplained (A B : Group) : Int := (A.α - B.α) + (A.β - B.β) * B.x

theorem oaxaca (A B : Group) :
    pay A - pay B = explained A B A.β + unexplained A B := by
  simp only [pay, explained, unexplained, Int.mul_sub, Int.sub_mul]
  omega

/-- 基準の取り方で「説明される部分」は変わる (指数問題) -/
theorem index_number_problem (A B : Group) :
    explained A B A.β - explained A B B.β = (A.β - B.β) * (A.x - B.x) := by
  simp only [explained, Int.sub_mul]

/-! ## 数値例 -/

def offers : List Nat := [100, 200, 300, 400, 500]

#eval (List.range 6).map (reservation offers 0)
#eval (List.range 6).map (reservation offers 50)

end LaborEconomics
