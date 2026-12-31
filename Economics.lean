License Apache-2.0  Takeo Yamamoto
/-
  ミクロ経済学とマクロ経済学の基礎 (Lean 4、Mathlib 不要)
  量は整数で表す。
-/
namespace Economics

/-! # I. ミクロ経済学 -/

namespace Micro

/-! ## 有限和 -/
section Sum
variable {α β : Type}

def sumL (l : List α) (f : α → Int) : Int :=
  match l with
  | [] => 0
  | a :: t => f a + sumL t f

theorem sumL_congr (l : List α) (f g : α → Int) (h : ∀ a ∈ l, f a = g a) :
    sumL l f = sumL l g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [sumL]
    rw [h a (List.mem_cons_self _ _),
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem sumL_add (l : List α) (f g : α → Int) :
    sumL l (fun a => f a + g a) = sumL l f + sumL l g := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [sumL, ih]; omega

theorem sumL_zero (l : List α) : sumL l (fun _ => (0 : Int)) = 0 := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [sumL, ih]

theorem sumL_mul (l : List α) (c : Int) (f : α → Int) :
    sumL l (fun a => c * f a) = c * sumL l f := by
  induction l with
  | nil => simp [sumL]
  | cons a t ih => simp only [sumL, ih, Int.mul_add]

theorem sumL_swap (l : List α) (m : List β) (f : α → β → Int) :
    sumL l (fun a => sumL m (f a)) = sumL m (fun b => sumL l (fun a => f a b)) := by
  induction l with
  | nil => simp [sumL, sumL_zero]
  | cons a t ih => simp only [sumL, ih, sumL_add]

theorem sumL_le (l : List α) (f g : α → Int) (h : ∀ a ∈ l, f a ≤ g a) :
    sumL l f ≤ sumL l g := by
  induction l with
  | nil => simp [sumL]
  | cons a t ih =>
    have h1 := h a (List.mem_cons_self _ _)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [sumL]; omega

theorem sumL_lt (l : List α) (f g : α → Int) (h : ∀ a ∈ l, f a ≤ g a)
    (s : ∃ a ∈ l, f a < g a) : sumL l f < sumL l g := by
  induction l with
  | nil => simp at s
  | cons a t ih =>
    have h1 := h a (List.mem_cons_self _ _)
    have ht : ∀ x ∈ t, f x ≤ g x := fun x hx => h x (List.mem_cons_of_mem _ hx)
    obtain ⟨b, hb, hlt⟩ := s
    simp only [sumL]
    rcases List.mem_cons.mp hb with rfl | hbt
    · have := sumL_le t f g ht; omega
    · have := ih ht ⟨b, hbt, hlt⟩; omega

end Sum

/-! ## 厚生経済学の第一基本定理 (純粋交換経済) -/

structure Exchange (I G : Type) where
  agents : List I
  goods  : List G
  endow  : I → G → Int
  u      : I → (G → Int) → Int

variable {I G : Type}

def value (E : Exchange I G) (p x : G → Int) : Int :=
  sumL E.goods (fun g => p g * x g)

def Feasible (E : Exchange I G) (x : I → G → Int) : Prop :=
  ∀ g ∈ E.goods, sumL E.agents (fun i => x i g) = sumL E.agents (fun i => E.endow i g)

structure CompetitiveEq (E : Exchange I G) (p : G → Int) (x : I → G → Int) : Prop where
  feasible : Feasible E x
  /-- より好ましい消費は予算を超える (効用最大化) -/
  better : ∀ i ∈ E.agents, ∀ y, E.u i (x i) < E.u i y →
    value E p (E.endow i) < value E p y
  /-- 同等以上の消費には所得以上の支出が必要 (局所非飽和性の帰結を仮定) -/
  weakly : ∀ i ∈ E.agents, ∀ y, E.u i (x i) ≤ E.u i y →
    value E p (E.endow i) ≤ value E p y

def ParetoDominates (E : Exchange I G) (y x : I → G → Int) : Prop :=
  (∀ i ∈ E.agents, E.u i (x i) ≤ E.u i (y i)) ∧
  (∃ i ∈ E.agents, E.u i (x i) < E.u i (y i))

/-- 競争均衡はパレート効率的 -/
theorem first_welfare (E : Exchange I G) (p : G → Int) (x : I → G → Int)
    (eq : CompetitiveEq E p x) :
    ¬ ∃ y, Feasible E y ∧ ParetoDominates E y x := by
  intro ⟨y, fy, weak, strict⟩
  have lt : sumL E.agents (fun i => value E p (E.endow i))
      < sumL E.agents (fun i => value E p (y i)) := by
    apply sumL_lt
    · exact fun i hi => eq.weakly i hi _ (weak i hi)
    · obtain ⟨i, hi, h⟩ := strict
      exact ⟨i, hi, eq.better i hi _ h⟩
  have same : sumL E.agents (fun i => value E p (y i))
      = sumL E.agents (fun i => value E p (E.endow i)) := by
    unfold value
    rw [sumL_swap, sumL_swap E.agents]
    apply sumL_congr
    intro g hg
    rw [sumL_mul, sumL_mul, fy g hg]
  omega

/-! ## 部分均衡: 需要 P = a - bq、供給 (限界費用) P = c + dq -/

structure Market where
  a : Int
  b : Int
  c : Int
  d : Int

def Competitive (m : Market) (q : Int) : Prop := m.a - m.b * q = m.c + m.d * q
def Monopoly (m : Market) (q : Int) : Prop := m.a - 2 * (m.b * q) = m.c + m.d * q

/-- 総余剰の2倍 -/
def surplus2 (m : Market) (q : Int) : Int :=
  2 * ((m.a - m.c) * q) - (m.b + m.d) * (q * q)

theorem two_mul' (x : Int) : 2 * x = x + x := by omega

/-- 余剰の損失は (b+d)(q* - q)² -/
theorem surplus_gap (m : Market) (qs q : Int) (h : Competitive m qs) :
    surplus2 m qs - surplus2 m q = (m.b + m.d) * ((qs - q) * (qs - q)) := by
  unfold Competitive at h
  have e : m.a - m.c = m.b * qs + m.d * qs := by omega
  unfold surplus2
  rw [e]
  simp only [two_mul']
  simp only [Int.sub_mul, Int.mul_sub, Int.add_mul, Int.mul_add,
    Int.mul_assoc, Int.mul_comm, Int.mul_left_comm]
  omega

/-- 競争均衡の取引量は総余剰を最大化する -/
theorem competitive_maximizes (m : Market) (qs q : Int)
    (h : Competitive m qs) (hs : 0 ≤ m.b + m.d) :
    surplus2 m q ≤ surplus2 m qs := by
  have gap := surplus_gap m qs q h
  have sq : 0 ≤ (qs - q) * (qs - q) := by
    by_cases hx : 0 ≤ qs - q
    · exact Int.mul_nonneg hx hx
    · exact Int.le_of_lt (Int.mul_pos_of_neg_of_neg (by omega) (by omega))
  have := Int.mul_nonneg hs sq
  omega

/-- 独占の生産量は競争均衡より少ない -/
theorem monopoly_underproduces (m : Market) (qs qm : Int)
    (hc : Competitive m qs) (hm : Monopoly m qm)
    (hb : 0 < m.b) (hd : 0 ≤ m.d) (hq : 0 < qs) : qm < qs := by
  unfold Competitive at hc
  unfold Monopoly at hm
  apply Classical.byContradiction
  intro h
  have hle : qs ≤ qm := by omega
  have h1 := Int.mul_le_mul_of_nonneg_left hle (Int.le_of_lt hb)
  have h2 := Int.mul_le_mul_of_nonneg_left hle hd
  have h3 := Int.mul_pos hb hq
  omega

end Micro

/-! # II. マクロ経済学 -/

namespace Macro

/-! ## ケインズの45度線モデル (限界消費性向 MPC = b/n) -/

structure Keynes where
  c0 : Int
  I  : Int
  G  : Int
  T  : Int

/-- Y = c0 + (b/n)(Y - T) + I + G を n 倍した式 -/
def Equil (b n : Int) (k : Keynes) (Y : Int) : Prop :=
  n * Y = n * (k.c0 + k.I + k.G) + b * (Y - k.T)

/-- 政府支出乗数: ΔY = n/(n-b) ΔG -/
theorem spending_multiplier (b n : Int) (k : Keynes) (Y Y' dG : Int)
    (h : Equil b n k Y) (h' : Equil b n { k with G := k.G + dG } Y') :
    n * (Y' - Y) - b * (Y' - Y) = n * dG := by
  simp only [Equil, Int.mul_add, Int.mul_sub] at *
  omega

/-- 租税乗数: ΔY = -b/(n-b) ΔT -/
theorem tax_multiplier (b n : Int) (k : Keynes) (Y Y' dT : Int)
    (h : Equil b n k Y) (h' : Equil b n { k with T := k.T + dT } Y') :
    n * (Y' - Y) - b * (Y' - Y) = -(b * dT) := by
  simp only [Equil, Int.mul_add, Int.mul_sub] at *
  omega

/-- 均衡予算乗数は 1 -/
theorem balanced_budget (b n : Int) (hb : b < n) (k : Keynes) (Y Y' dG : Int)
    (h : Equil b n k Y)
    (h' : Equil b n { k with G := k.G + dG, T := k.T + dG } Y') :
    Y' - Y = dG := by
  have key : (n - b) * (Y' - Y) = (n - b) * dG := by
    simp only [Equil, Int.mul_add, Int.mul_sub, Int.sub_mul] at *
    omega
  exact Int.eq_of_mul_eq_mul_left (by omega) key

/-! ## IS-LM: IS は Y + k r = A、LM は h Y - l r = M -/

def ISLM (k h l A M Y r : Int) : Prop := Y + k * r = A ∧ h * Y - l * r = M

/-- 財政拡張は所得と利子率をともに上げる -/
theorem fiscal_expansion (k h l A A' M Y r Y' r' : Int)
    (hk : 0 < k) (hh : 0 < h) (hl : 0 < l) (hA : A < A')
    (e : ISLM k h l A M Y r) (e' : ISLM k h l A' M Y' r') :
    Y < Y' ∧ r < r' := by
  obtain ⟨is1, lm1⟩ := e
  obtain ⟨is2, lm2⟩ := e'
  have hr : r < r' := by
    apply Classical.byContradiction
    intro c
    have c' : r' ≤ r := by omega
    have a := Int.mul_le_mul_of_nonneg_left c' (Int.le_of_lt hl)
    have b := Int.mul_le_mul_of_nonneg_left c' (Int.le_of_lt hk)
    have hY : Y < Y' := by omega
    have d := Int.mul_lt_mul_of_pos_left hY hh
    omega
  refine ⟨?_, hr⟩
  have a := Int.mul_lt_mul_of_pos_left hr hl
  apply Classical.byContradiction
  intro c
  have c' : Y' ≤ Y := by omega
  have d := Int.mul_le_mul_of_nonneg_left c' (Int.le_of_lt hh)
  omega

theorem div100_mono {a b : Nat} (h : a ≤ b) : a / 100 ≤ b / 100 := by
  omega

/-! ## ソロー成長モデル (離散版、貯蓄率 s% と減耗率 δ%) -/

def solow (f : Nat → Nat) (s δ k0 : Nat) : Nat → Nat
  | 0     => k0
  | t + 1 =>
    let k := solow f s δ k0 t
    k * (100 - δ) / 100 + s * f k / 100

/-- 貯蓄率が高い経済は、すべての時点で資本が少なくならない -/
theorem saving_raises_capital (f : Nat → Nat) (mono : ∀ x y, x ≤ y → f x ≤ f y)
    (s s' δ k0 : Nat) (hs : s ≤ s') (t : Nat) :
    solow f s δ k0 t ≤ solow f s' δ k0 t := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    simp only [solow]
    apply Nat.add_le_add
    · exact div100_mono (Nat.mul_le_mul_right _ ih)
    · exact div100_mono (Nat.mul_le_mul hs (mono _ _ ih))

/-! ## 数値例 -/

/-- 整数の平方根 (ニュートン法) を使う生産関数 f(k) = 10√k -/
def isqrt (n : Nat) : Nat :=
  (List.range 40).foldl (fun x _ => if x = 0 then 0 else min x ((x + n / x) / 2)) n

def prod (k : Nat) : Nat := 10 * isqrt k

#eval (List.range 8).map (fun i => solow prod 20 10 100 (i * 10))
#eval (List.range 8).map (fun i => solow prod 30 10 100 (i * 10))

end Macro
end Economics
