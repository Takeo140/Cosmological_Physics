License Apache-2.0  Takeo Yamamoto
/-
  行動遺伝学の基礎 (Lean 4、Mathlib 不要)
  双生児法と分散分解。分数を避けるため整数と定数倍で表す。

  仮定: 加算的モデル、遺伝と環境の相関・交互作用なし、任意交配、
        一卵性と二卵性で共有環境の似かたが同じ (等環境仮定)
-/
namespace BehaviorGenetics

/-! ## 1. メンデル分離から 1/2 と 1/4 を導く -/

/-- 子が父と母のそれぞれ2本のどちらを受け継ぐか -/
structure Child where
  pat : Bool
  mat : Bool

def children : List Child :=
  [⟨false, false⟩, ⟨false, true⟩, ⟨true, false⟩, ⟨true, true⟩]

/-- きょうだいが同祖的に共有するアレル数 (0, 1, 2) -/
def shared (x y : Child) : Nat :=
  (if x.pat == y.pat then 1 else 0) + (if x.mat == y.mat then 1 else 0)

def sibPairs : List Nat :=
  children.flatMap (fun x => children.map (shared x))

/-- 共有数 0 : 1 : 2 = 1 : 2 : 1 -/
theorem ibd_distribution :
    sibPairs.countP (· == 0) = 4 ∧
    sibPairs.countP (· == 1) = 8 ∧
    sibPairs.countP (· == 2) = 4 := by decide

/-- 加算効果の係数: 平均共有割合は 1/2 -/
theorem additive_coefficient :
    2 * sibPairs.foldl (· + ·) 0 = 2 * sibPairs.length := by decide

/-- 優性効果の係数: 2本とも共有する確率は 1/4 -/
theorem dominance_coefficient :
    4 * sibPairs.countP (· == 2) = sibPairs.length := by decide

/-! ## 2. 分散分解 -/

/-- A: 相加的遺伝、D: 優性、C: 共有環境、E: 非共有環境 (誤差を含む) -/
structure Components where
  A : Int
  D : Int
  C : Int
  E : Int

def total (v : Components) : Int := v.A + v.D + v.C + v.E
def covMZ (v : Components) : Int := v.A + v.D + v.C
/-- 二卵性の共分散の4倍: 4 (A/2 + D/4 + C) -/
def covDZ4 (v : Components) : Int := 2 * v.A + v.D + 4 * v.C

/-- 双生児研究で観測できる量 -/
structure Observed where
  vp   : Int
  mz   : Int
  dz4  : Int

def observe (v : Components) : Observed := ⟨total v, covMZ v, covDZ4 v⟩

/-! ## 3. Falconer の公式とその偏り (いずれも分散の単位) -/

/-- h² の推定量 2 (MZ - DZ) の2倍 -/
def falconerA2 (o : Observed) : Int := 4 * o.mz - o.dz4
/-- c² の推定量 2 DZ - MZ の2倍 -/
def falconerC2 (o : Observed) : Int := o.dz4 - 2 * o.mz
/-- e² の推定量 1 - MZ -/
def falconerE (o : Observed) : Int := o.vp - o.mz

/-- 推定される遺伝分散は A + (3/2) D: 優性があると過大になる -/
theorem falconerA_bias (v : Components) :
    falconerA2 (observe v) = 2 * v.A + 3 * v.D := by
  simp only [falconerA2, observe, covMZ, covDZ4]; omega

/-- 推定される共有環境は C - D/2: 優性があると過小になる -/
theorem falconerC_bias (v : Components) :
    falconerC2 (observe v) = 2 * v.C - v.D := by
  simp only [falconerC2, observe, covMZ, covDZ4]; omega

theorem falconerE_exact (v : Components) : falconerE (observe v) = v.E := by
  simp only [falconerE, observe, total, covMZ]; omega

/-! ## 4. 識別可能性 -/

/-- ACE モデル (D = 0) は観測量から一意に定まる -/
theorem ACE_identifiable (u v : Components)
    (hu : u.D = 0) (hv : v.D = 0) (h : observe u = observe v) : u = v := by
  obtain ⟨a, d, c, e⟩ := u
  obtain ⟨a', d', c', e'⟩ := v
  simp only [observe, total, covMZ, covDZ4, Observed.mk.injEq] at h
  simp only at hu hv
  simp only [Components.mk.injEq]
  omega

/-- ACDE モデルは双生児データだけでは識別できない -/
theorem ACDE_not_identifiable :
    ∃ u v : Components, u.A ≠ v.A ∧ observe u = observe v :=
  ⟨⟨50, 0, 20, 30⟩, ⟨20, 20, 30, 30⟩, by decide, by
    simp [observe, total, covMZ, covDZ4]⟩

/-! ## 5. 遺伝率は集団と環境に依存する -/

/-- h²(u) < h²(v) を分母を払って表す -/
def LessHeritable (u v : Components) : Prop :=
  u.A * total v < v.A * total u

/-- 遺伝分散が同じでも、環境のばらつきが減れば遺伝率は上がる -/
theorem equal_environment_raises_h2 (v : Components) (c' : Int)
    (hA : 0 < v.A) (hc : c' < v.C) :
    LessHeritable v { v with C := c' } := by
  unfold LessHeritable
  apply Int.mul_lt_mul_of_pos_left _ hA
  simp only [total]; omega

/-! ## 6. 数値例 (分散の合計を 100 とする) -/

def example1 : Components := ⟨40, 10, 20, 30⟩

-- (2×推定A, 2×推定C, 推定E)
#eval (falconerA2 (observe example1),
       falconerC2 (observe example1),
       falconerE (observe example1))

end BehaviorGenetics
