License Apache-2.0  Takeo Yamamoto
/-!
# 自由エネルギー原理 (Free Energy Principle) の Lean 4 形式化

有限・離散状態空間における自由エネルギー原理（FEP）と能動的推論（Active Inference）の
中核的な定義と定理を、Mathlib を用いて形式化したファイルです。

## 主な内容
1. **離散確率分布 (`PosDist`)** — 厳密に正の確率を持つ有限離散分布
2. **情報理論量** — KL ダイバージェンス、シャノンエントロピー、サプライザル、ギブスの不等式
3. **生成モデル (`GenerativeModel`)** — 事前分布・尤度・同時分布・周辺エビデンス・事後分布
4. **変分自由エネルギー (`variationalFreeEnergy`)** と主要定理:
   - `vfe_eq_kl_add_surprisal`: $F(q, o) = D_{\mathrm{KL}}(q(s) \| p(s \mid o)) - \ln p(o)$
   - `surprisal_le_vfe`: $-\ln p(o) \le F(q, o)$（サプライザルの上界）
   - `vfe_eq_surprisal_iff`: $F(q, o) = -\ln p(o) \iff q = p(\cdot \mid o)$
   - `vfe_eq_complexity_sub_accuracy`: $F(q, o) = D_{\mathrm{KL}}(q(s) \| p(s)) - \mathbb{E}_q[\ln p(o \mid s)]$
   - `posterior_minimizes_vfe`: $F(p(\cdot \mid o), o) \le F(q, o)$
5. **能動的推論と期待自由エネルギー (`ActiveGenerativeModel`)** — リスクと曖昧さへの分解
6. **マルコフブランケット (`MarkovBlanket`)** — 内部状態と外部状態の条件付き独立構造

> Note: この環境のサンドボックスには Lean コンパイラが含まれていないため、
> Mathlib 環境（Lean 4）での型チェック・ビルド確認を推奨します。
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

open scoped BigOperators
open Finset

namespace FreeEnergyPrinciple

/-! ## 1. 厳密に正の有限離散確率分布 -/

/-- `log 0` の特異点を避けるため、全要素が厳密に正の離散確率分布を定義する。 -/
structure PosDist (α : Type*) [Fintype α] where
  prob : α → ℝ
  pos : ∀ x, 0 < prob x
  sum_eq_one : ∑ x : α, prob x = 1

namespace PosDist

variable {α : Type*} [Fintype α]

instance : CoeFun (PosDist α) (fun _ => α → ℝ) := ⟨PosDist.prob⟩

lemma nonneg (p : PosDist α) (x : α) : 0 ≤ p x :=
  le_of_lt (p.pos x)

lemma ne_zero (p : PosDist α) (x : α) : p x ≠ 0 :=
  ne_of_gt (p.pos x)

/-- 確率分布上の期待値 $\mathbb{E}_p[f]$ -/
def expectation (p : PosDist α) (f : α → ℝ) : ℝ :=
  ∑ x : α, p x * f x

/-- 2 つの分布がすべての点で等しければ構造体としても等しい -/
@[ext]
lemma ext_prob {p q : PosDist α} (h : ∀ x, p x = q x) : p = q := by
  cases p; cases q
  congr
  funext x
  exact h x

end PosDist

/-! ## 2. 情報理論量とギブスの不等式 -/

variable {α : Type*} [Fintype α]

/-- KL ダイバージェンス $D_{\mathrm{KL}}(q \| p) = \sum_x q(x) \ln \frac{q(x)}{p(x)}$ -/
noncomputable def klDiv (q p : PosDist α) : ℝ :=
  ∑ x : α, q x * Real.log (q x / p x)

/-- シャノンエントロピー $H(q) = -\sum_x q(x) \ln q(x)$ -/
noncomputable def entropy (q : PosDist α) : ℝ :=
  -∑ x : α, q x * Real.log (q x)

/-- ギブスの不等式: $D_{\mathrm{KL}}(q \| p) \ge 0$ -/
theorem klDiv_nonneg (q p : PosDist α) : 0 ≤ klDiv q p := by
  -- 対数の不等式 log(x) ≤ x - 1 を x = p(x) / q(x) に適用する
  have hterm : ∀ x : α, p x - q x ≥ -(q x * Real.log (q x / p x)) := by
    intro x
    have hx_pos : 0 < p x / q x := div_pos (p.pos x) (q.pos x)
    have hlog := Real.log_le_sub_one_of_pos hx_pos
    have hmul : q x * Real.log (p x / q x) ≤ q x * (p x / q x - 1) :=
      mul_le_mul_of_nonneg_left hlog (q.nonneg x)
    have hsimp : q x * (p x / q x - 1) = p x - q x := by
      have hq : q x ≠ 0 := q.ne_zero x
      field_simp [hq]
    have hinv : Real.log (p x / q x) = -Real.log (q x / p x) := by
      rw [← Real.log_inv, inv_div]
    rw [hinv, hsimp] at hmul
    linarith
  have hsum : ∑ x : α, -(q x * Real.log (q x / p x)) ≤ ∑ x : α, (p x - q x) :=
    Finset.sum_le_sum (fun x _ => hterm x)
  rw [Finset.sum_neg_distrib, Finset.sum_sub_distrib, p.sum_eq_one, q.sum_eq_one, sub_self] at hsum
  unfold klDiv
  linarith

/-- KL ダイバージェンスが 0 になるのは、2 つの分布が完全に一致するときに限る -/
theorem klDiv_eq_zero_iff (q p : PosDist α) : klDiv q p = 0 ↔ ∀ x, q x = p x := by
  constructor
  · intro hkl
    by_contra hne
    push_neg at hne
    obtain ⟨x₀, hx₀⟩ := hne
    have hterm_le : ∀ x : α, -(q x * Real.log (q x / p x)) ≤ p x - q x := by
      intro x
      have hx_pos : 0 < p x / q x := div_pos (p.pos x) (q.pos x)
      have hlog := Real.log_le_sub_one_of_pos hx_pos
      have hmul : q x * Real.log (p x / q x) ≤ q x * (p x / q x - 1) :=
        mul_le_mul_of_nonneg_left hlog (q.nonneg x)
      have hsimp : q x * (p x / q x - 1) = p x - q x := by
        have hq : q x ≠ 0 := q.ne_zero x
        field_simp [hq]
      have hinv : Real.log (p x / q x) = -Real.log (q x / p x) := by
        rw [← Real.log_inv, inv_div]
      rw [hinv, hsimp] at hmul
      linarith
    have hterm_lt : -(q x₀ * Real.log (q x₀ / p x₀)) < p x₀ - q x₀ := by
      have hx_pos : 0 < p x₀ / q x₀ := div_pos (p.pos x₀) (q.pos x₀)
      have hx_ne_one : p x₀ / q x₀ ≠ 1 := by
        intro h1
        have : p x₀ = q x₀ := (div_eq_one_iff_eq (q.ne_zero x₀)).mp h1
        exact hx₀ this.symm
      have hlog := Real.log_lt_sub_one_of_pos hx_pos hx_ne_one
      have hmul : q x₀ * Real.log (p x₀ / q x₀) < q x₀ * (p x₀ / q x₀ - 1) :=
        mul_lt_mul_of_pos_left hlog (q.pos x₀)
      have hsimp : q x₀ * (p x₀ / q x₀ - 1) = p x₀ - q x₀ := by
        have hq : q x₀ ≠ 0 := q.ne_zero x₀
        field_simp [hq]
      have hinv : Real.log (p x₀ / q x₀) = -Real.log (q x₀ / p x₀) := by
        rw [← Real.log_inv, inv_div]
      rw [hinv, hsimp] at hmul
      linarith
    have hsum_lt :
        ∑ x : α, -(q x * Real.log (q x / p x)) < ∑ x : α, (p x - q x) :=
      Finset.sum_lt_sum (fun x _ => hterm_le x) ⟨x₀, Finset.mem_univ x₀, hterm_lt⟩
    rw [Finset.sum_neg_distrib, Finset.sum_sub_distrib, p.sum_eq_one, q.sum_eq_one, sub_self] at hsum_lt
    unfold klDiv at hkl
    linarith
  · intro heq
    unfold klDiv
    apply Finset.sum_eq_zero
    intro x _
    rw [heq x, div_self (p.ne_zero x), Real.log_one, mul_zero]

/-! ## 3. 生成モデルとベイズ推論 -/

/-- 隠れ状態 `S` と観測 `O` からなる離散生成モデル $p(s, o) = p(s) p(o \mid s)$ -/
structure GenerativeModel (S O : Type*) [Fintype S] [Fintype O] [Nonempty S] where
  /-- 隠れ状態の事前分布 $p(s)$ -/
  prior : PosDist S
  /-- 尤度 $p(o \mid s)$ -/
  likelihood : S → PosDist O

namespace GenerativeModel

variable {S O : Type*} [Fintype S] [Fintype O] [Nonempty S]

/-- 同時分布 $p(s, o) = p(s) p(o \mid s)$ -/
def joint (gm : GenerativeModel S O) (s : S) (o : O) : ℝ :=
  gm.prior s * gm.likelihood s o

lemma joint_pos (gm : GenerativeModel S O) (s : S) (o : O) : 0 < gm.joint s o :=
  mul_pos (gm.prior.pos s) ((gm.likelihood s).pos o)

/-- 観測の周辺確率（モデルエビデンス）$p(o) = \sum_s p(s, o)$ -/
def evidence (gm : GenerativeModel S O) (o : O) : ℝ :=
  ∑ s : S, gm.joint s o

lemma evidence_pos (gm : GenerativeModel S O) (o : O) : 0 < gm.evidence o := by
  unfold evidence
  apply Finset.sum_pos
  · intro s _
    exact gm.joint_pos s o
  · exact Finset.univ_nonempty

/-- サプライザル（自己情報量）$-\ln p(o)$ -/
noncomputable def surprisal (gm : GenerativeModel S O) (o : O) : ℝ :=
  -Real.log (gm.evidence o)

/-- 真のベイズ事後分布 $p(s \mid o) = \frac{p(s, o)}{p(o)}$ -/
noncomputable def posterior (gm : GenerativeModel S O) (o : O) : PosDist S where
  prob s := gm.joint s o / gm.evidence o
  pos s := div_pos (gm.joint_pos s o) (gm.evidence_pos o)
  sum_eq_one := by
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt (gm.evidence_pos o))

lemma joint_eq_posterior_mul_evidence (gm : GenerativeModel S O) (s : S) (o : O) :
    gm.joint s o = gm.posterior o s * gm.evidence o := by
  unfold posterior
  have hev : gm.evidence o ≠ 0 := ne_of_gt (gm.evidence_pos o)
  field_simp [hev]

/-! ## 4. 変分自由エネルギーと主要定理 -/

/--
変分自由エネルギー (Variational Free Energy):
$$F(q, o) = \mathbb{E}_q[-\ln p(s, o)] - H(q) = \sum_s q(s) \ln \frac{q(s)}{p(s, o)}$$
-/
noncomputable def variationalFreeEnergy (gm : GenerativeModel S O) (q : PosDist S) (o : O) : ℝ :=
  (∑ s : S, q s * (-Real.log (gm.joint s o))) - entropy q

/-- 変分自由エネルギーの等価な表現: $\sum_s q(s) \ln \frac{q(s)}{p(s, o)}$ -/
lemma vfe_eq_sum_log_ratio (gm : GenerativeModel S O) (q : PosDist S) (o : O) :
    gm.variationalFreeEnergy q o = ∑ s : S, q s * Real.log (q s / gm.joint s o) := by
  unfold variationalFreeEnergy entropy
  rw [sub_neg_eq_add, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  rw [Real.log_div (q.ne_zero s) (ne_of_gt (gm.joint_pos s o))]
  ring

/--
**定理 1（KL ダイバージェンスとサプライザルへの分解 / ELBO 分解）**:
$$F(q, o) = D_{\mathrm{KL}}\!\left(q(s) \,\|\, p(s \mid o)\right) - \ln p(o)$$
-/
theorem vfe_eq_kl_add_surprisal (gm : GenerativeModel S O) (q : PosDist S) (o : O) :
    gm.variationalFreeEnergy q o = klDiv q (gm.posterior o) + gm.surprisal o := by
  rw [vfe_eq_sum_log_ratio]
  unfold klDiv surprisal
  have hpoint : ∀ s : S,
      q s * Real.log (q s / gm.joint s o) =
      q s * Real.log (q s / gm.posterior o s) + q s * (-Real.log (gm.evidence o)) := by
    intro s
    have hq := q.ne_zero s
    have hpost := (gm.posterior o).ne_zero s
    have hev := ne_of_gt (gm.evidence_pos o)
    have hratio : q s / gm.joint s o = (q s / gm.posterior o s) / gm.evidence o := by
      rw [gm.joint_eq_posterior_mul_evidence s o]
      field_simp [hpost, hev]
    rw [hratio, Real.log_div (div_ne_zero hq hpost) hev]
    ring
  calc
    ∑ s : S, q s * Real.log (q s / gm.joint s o)
        = ∑ s : S, (q s * Real.log (q s / gm.posterior o s) + q s * (-Real.log (gm.evidence o))) := by
            apply Finset.sum_congr rfl
            intro s _
            exact hpoint s
    _ = (∑ s : S, q s * Real.log (q s / gm.posterior o s)) +
        (∑ s : S, q s * (-Real.log (gm.evidence o))) := Finset.sum_add_distrib
    _ = (∑ s : S, q s * Real.log (q s / gm.posterior o s)) +
        (∑ s : S, q s) * (-Real.log (gm.evidence o)) := by rw [Finset.sum_mul]
    _ = (∑ s : S, q s * Real.log (q s / gm.posterior o s)) + (-Real.log (gm.evidence o)) := by
        rw [q.sum_eq_one, one_mul]

/--
**定理 2（サプライザルの上界）**:
任意の認識分布 $q$ に対して $-\ln p(o) \le F(q, o)$。
-/
theorem surprisal_le_vfe (gm : GenerativeModel S O) (q : PosDist S) (o : O) :
    gm.surprisal o ≤ gm.variationalFreeEnergy q o := by
  rw [gm.vfe_eq_kl_add_surprisal q o]
  linarith [klDiv_nonneg q (gm.posterior o)]

/--
**定理 3（正確ベイズ推論の最適性）**:
変分自由エネルギーがサプライザルと一致するのは、認識分布 $q$ が真の事後分布 $p(\cdot \mid o)$ に一致するときに限る。
-/
theorem vfe_eq_surprisal_iff (gm : GenerativeModel S O) (q : PosDist S) (o : O) :
    gm.variationalFreeEnergy q o = gm.surprisal o ↔ q = gm.posterior o := by
  rw [gm.vfe_eq_kl_add_surprisal q o]
  constructor
  · intro h
    have hkl : klDiv q (gm.posterior o) = 0 := by linarith
    exact PosDist.ext_prob ((klDiv_eq_zero_iff q (gm.posterior o)).mp hkl)
  · intro h
    rw [h]
    have hkl : klDiv (gm.posterior o) (gm.posterior o) = 0 :=
      (klDiv_eq_zero_iff (gm.posterior o) (gm.posterior o)).mpr (fun _ => rfl)
    linarith

/--
**定理 4（複雑さと正確さへの分解）**:
$$F(q, o) = \underbrace{D_{\mathrm{KL}}(q(s) \| p(s))}_{\text{Complexity}} - \underbrace{\mathbb{E}_q[\ln p(o \mid s)]}_{\text{Accuracy}}$$
-/
theorem vfe_eq_complexity_sub_accuracy (gm : GenerativeModel S O) (q : PosDist S) (o : O) :
    gm.variationalFreeEnergy q o =
      klDiv q gm.prior - q.expectation (fun s => Real.log (gm.likelihood s o)) := by
  rw [vfe_eq_sum_log_ratio]
  unfold klDiv PosDist.expectation
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s _
  have hq := q.ne_zero s
  have hpr := gm.prior.ne_zero s
  have hlik := (gm.likelihood s).ne_zero o
  unfold joint
  rw [Real.log_div hq (mul_ne_zero hpr hlik),
      Real.log_mul hpr hlik,
      Real.log_div hq hpr]
  ring

/--
**定理 5（変分原理）**:
真のベイズ事後分布は、変分自由エネルギー $F(\cdot, o)$ の最小解である。
-/
theorem posterior_minimizes_vfe (gm : GenerativeModel S O) (q : PosDist S) (o : O) :
    gm.variationalFreeEnergy (gm.posterior o) o ≤ gm.variationalFreeEnergy q o := by
  have hmin : gm.variationalFreeEnergy (gm.posterior o) o = gm.surprisal o :=
    (gm.vfe_eq_surprisal_iff (gm.posterior o) o).mpr rfl
  rw [hmin]
  exact gm.surprisal_le_vfe q o

end GenerativeModel

/-! ## 5. 能動的推論と期待自由エネルギー (Expected Free Energy) -/

/-- 方策（行動）`A` を含む能動的推論の生成モデル -/
structure ActiveGenerativeModel (S O A : Type*) [Fintype S] [Fintype O] [Fintype A] where
  /-- 選好観測分布（目標事前分布）$\tilde{p}(o)$ -/
  preference : PosDist O
  /-- 方策 $a$ の下での予測隠れ状態分布 $q(s \mid a)$ -/
  predictedState : A → PosDist S
  /-- 尤度モデル $p(o \mid s)$ -/
  likelihood : S → PosDist O

namespace ActiveGenerativeModel

variable {S O A : Type*} [Fintype S] [Fintype O] [Fintype A] [Nonempty S]

/-- 方策 $a$ の下での予測観測分布 $q(o \mid a) = \sum_s q(s \mid a) p(o \mid s)$ -/
noncomputable def predictedObs (agm : ActiveGenerativeModel S O A) (a : A) : PosDist O where
  prob o := ∑ s : S, agm.predictedState a s * agm.likelihood s o
  pos o := by
    apply Finset.sum_pos
    · intro s _
      exact mul_pos ((agm.predictedState a).pos s) ((agm.likelihood s).pos o)
    · exact Finset.univ_nonempty
  sum_eq_one := by
    rw [Finset.sum_comm]
    calc
      ∑ s : S, ∑ o : O, agm.predictedState a s * agm.likelihood s o
          = ∑ s : S, agm.predictedState a s * ∑ o : O, agm.likelihood s o := by
              apply Finset.sum_congr rfl
              intro s _
              rw [← Finset.mul_sum]
      _ = ∑ s : S, agm.predictedState a s * 1 := by
              apply Finset.sum_congr rfl
              intro s _
              rw [(agm.likelihood s).sum_eq_one]
      _ = 1 := by
              simp [(agm.predictedState a).sum_eq_one]

/-- リスク項: 予測観測と選好分布の乖離 $D_{\mathrm{KL}}(q(o \mid a) \| \tilde{p}(o))$ -/
noncomputable def risk (agm : ActiveGenerativeModel S O A) (a : A) : ℝ :=
  klDiv (agm.predictedObs a) agm.preference

/-- 曖昧さ項: 予測状態のもとでの観測の条件付きエントロピー $\mathbb{E}_{q(s \mid a)}[H(p(o \mid s))]$ -/
noncomputable def ambiguity (agm : ActiveGenerativeModel S O A) (a : A) : ℝ :=
  (agm.predictedState a).expectation (fun s => entropy (agm.likelihood s))

/-- 期待自由エネルギー $G(a) = \text{Risk}(a) + \text{Ambiguity}(a)$ -/
noncomputable def expectedFreeEnergy (agm : ActiveGenerativeModel S O A) (a : A) : ℝ :=
  agm.risk a + agm.ambiguity a

/-- リスクは常に非負である -/
theorem risk_nonneg (agm : ActiveGenerativeModel S O A) (a : A) : 0 ≤ agm.risk a :=
  klDiv_nonneg (agm.predictedObs a) agm.preference

/-- 期待自由エネルギーを最小化する最適方策 -/
def isOptimalPolicy (agm : ActiveGenerativeModel S O A) (aStar : A) : Prop :=
  ∀ a : A, agm.expectedFreeEnergy aStar ≤ agm.expectedFreeEnergy a

end ActiveGenerativeModel

/-! ## 6. マルコフブランケット (Markov Blanket) -/

/--
内部状態 (internal) と外部状態 (external) を、感覚状態 (sensory) と能動状態 (active) で
統計的に遮蔽するマルコフブランケット構造。
-/
structure MarkovBlanket (Ω : Type*) [Fintype Ω] where
  Internal : Type*
  Sensory : Type*
  Active : Type*
  External : Type*
  [finI : Fintype Internal]
  [finS : Fintype Sensory]
  [finA : Fintype Active]
  [finE : Fintype External]
  /-- 全状態空間の4分割同型 -/
  decomp : Ω ≃ Internal × Sensory × Active × External
  /-- 同時分布 -/
  dist : PosDist Ω
  /-- 条件付き独立性: ブランケット状態 $(s, a)$ を固定すると、内部状態 $\mu$ と外部状態 $\eta$ は独立 -/
  cond_indep :
    ∃ (pSA : Sensory × Active → ℝ)
      (pI : Internal → Sensory × Active → ℝ)
      (pE : External → Sensory × Active → ℝ),
      ∀ (i : Internal) (s : Sensory) (a : Active) (e : External),
        dist (decomp.symm (i, s, a, e)) = pSA (s, a) * pI i (s, a) * pE e (s, a)

end FreeEnergyPrinciple
