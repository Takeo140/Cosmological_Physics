import Mathlib.Data.Real.Basic
import Mathlib.Topology.Basic
import Mathlib.Logic.Basic
import Mathlib.Tactic

namespace FTheory

/-!
F-Theory Cosmological Physics
Proof-oriented structural formalization.

Refined version: the original obverse/reverse coupled state and extremal
principle are kept, and the structural consequences are made explicit --
energy conditions, barotropic equation of state, uniqueness of the action
value at extremals, and consistency transport along density-preserving maps.
All statements are structural; no empirical cosmology is claimed.
-/

variable {X : Type*} [TopologicalSpace X]

/-- Obverse: the material aspect, density and pressure fields. -/
structure Obverse (X : Type*) where
  ρ : X → ℝ
  p : X → ℝ

/-- Reverse: the mathematical aspect, a formal law constraint on density. -/
structure Reverse (X : Type*) where
  Law : (X → ℝ) → Prop

/-- Coupled state. -/
structure Psi (X : Type*) where
  phys : Obverse X
  math : Reverse X

/-- Extremal principle: `Ψ₀` minimizes the action `A`. -/
def Extremal (A : Psi X → ℝ) (Ψ₀ : Psi X) : Prop :=
  ∀ Ψ, A Ψ₀ ≤ A Ψ

/-- Obverse-reverse consistency: the density obeys the law. -/
def Consistent (Ψ : Psi X) : Prop :=
  Ψ.math.Law Ψ.phys.ρ

/-- Integrated F-Theory model. -/
structure FTheoryModel (X : Type*) [TopologicalSpace X] where
  A : Psi X → ℝ
  Ψ₀ : Psi X
  extremal_condition : Extremal A Ψ₀
  consistency_condition : Consistent Ψ₀

/-- Main structural theorem. -/
theorem internal_coherence (M : FTheoryModel X) :
    Extremal M.A M.Ψ₀ ∧ Consistent M.Ψ₀ :=
  ⟨M.extremal_condition, M.consistency_condition⟩

/-- The extremal action value is unique: any two extremals of the same
action assign it the same value. -/
theorem extremal_action_unique {A : Psi X → ℝ} {Ψ₁ Ψ₂ : Psi X}
    (h₁ : Extremal A Ψ₁) (h₂ : Extremal A Ψ₂) : A Ψ₁ = A Ψ₂ :=
  le_antisymm (h₁ Ψ₂) (h₂ Ψ₁)

/-- An extremal state beats every competitor, in particular itself. -/
theorem extremal_self {A : Psi X → ℝ} {Ψ₀ : Psi X}
    (h : Extremal A Ψ₀) : A Ψ₀ ≤ A Ψ₀ :=
  h Ψ₀

/-- Weak energy condition: density is everywhere nonnegative. -/
def WeakEnergyCondition (Ψ : Psi X) : Prop :=
  ∀ x, 0 ≤ Ψ.phys.ρ x

/-- Null energy condition: density plus pressure is everywhere nonnegative. -/
def NullEnergyCondition (Ψ : Psi X) : Prop :=
  ∀ x, 0 ≤ Ψ.phys.ρ x + Ψ.phys.p x

/-- Dominant energy condition: pressure is bounded by density in absolute
value, everywhere. -/
def DominantEnergyCondition (Ψ : Psi X) : Prop :=
  ∀ x, |Ψ.phys.p x| ≤ Ψ.phys.ρ x

/-- The dominant energy condition implies the weak one. -/
theorem dominant_implies_weak {Ψ : Psi X}
    (h : DominantEnergyCondition Ψ) : WeakEnergyCondition Ψ := by
  intro x
  exact le_trans (abs_nonneg _) (h x)

/-- The dominant energy condition implies the null one. -/
theorem dominant_implies_null {Ψ : Psi X}
    (h : DominantEnergyCondition Ψ) : NullEnergyCondition Ψ := by
  intro x
  have h1 := neg_abs_le (Ψ.phys.p x)
  have h2 := h x
  linarith

/-- Barotropic equation of state with constant `w`: pressure is `w` times
density, everywhere. -/
def Barotropic (w : ℝ) (Ψ : Psi X) : Prop :=
  ∀ x, Ψ.phys.p x = w * Ψ.phys.ρ x

/-- A barotropic state with `|w| ≤ 1` and nonnegative density satisfies
the dominant energy condition. -/
theorem barotropic_dominant {w : ℝ} {Ψ : Psi X}
    (hw : |w| ≤ 1) (hρ : WeakEnergyCondition Ψ)
    (hb : Barotropic w Ψ) : DominantEnergyCondition Ψ := by
  intro x
  rw [hb x, abs_mul, abs_of_nonneg (hρ x)]
  exact mul_le_of_le_one_left (hρ x) hw

/-- Dust (`w = 0`) has zero pressure. -/
theorem dust_pressure_zero {Ψ : Psi X} (hb : Barotropic 0 Ψ) :
    ∀ x, Ψ.phys.p x = 0 := by
  intro x
  rw [hb x, zero_mul]

/-- Consistency transports along a density-preserving change of state:
if the law and the density are unchanged, consistency is unchanged. -/
theorem consistent_transport {Ψ Ψ' : Psi X}
    (hlaw : Ψ'.math.Law = Ψ.math.Law) (hρ : Ψ'.phys.ρ = Ψ.phys.ρ)
    (h : Consistent Ψ) : Consistent Ψ' := by
  unfold Consistent at *
  rw [hlaw, hρ]
  exact h

/-- A model whose extremal state satisfies the dominant energy condition
satisfies both weaker energy conditions at its extremal state. -/
theorem model_energy_conditions (M : FTheoryModel X)
    (h : DominantEnergyCondition M.Ψ₀) :
    WeakEnergyCondition M.Ψ₀ ∧ NullEnergyCondition M.Ψ₀ :=
  ⟨dominant_implies_weak h, dominant_implies_null h⟩

/-! ### Added Theorems: Strong Energy Condition, Cosmological Epochs,
    Action Invariance, Uniqueness, and Pullback Transport -/

/-- Strong energy condition (perfect fluid form): `ρ + 3p ≥ 0` everywhere. -/
def StrongEnergyCondition (Ψ : Psi X) : Prop :=
  ∀ x, 0 ≤ Ψ.phys.ρ x + 3 * Ψ.phys.p x

/-- Nonnegative density and nonnegative pressure imply the strong energy condition. -/
theorem strong_of_wec_nonneg_p {Ψ : Psi X}
    (hρ : WeakEnergyCondition Ψ) (hp : ∀ x, 0 ≤ Ψ.phys.p x) :
    StrongEnergyCondition Ψ := by
  intro x
  linarith [hρ x, hp x]

/-- A barotropic state with `w ≥ -1` and nonnegative density satisfies NEC. -/
theorem barotropic_null {w : ℝ} {Ψ : Psi X}
    (hw : -1 ≤ w) (hρ : WeakEnergyCondition Ψ) (hb : Barotropic w Ψ) :
    NullEnergyCondition Ψ := by
  intro x
  rw [hb x]
  nlinarith [hρ x]

/-- A barotropic state with `w ≥ -1/3` and nonnegative density satisfies SEC. -/
theorem barotropic_strong {w : ℝ} {Ψ : Psi X}
    (hw : -(1 / 3 : ℝ) ≤ w) (hρ : WeakEnergyCondition Ψ) (hb : Barotropic w Ψ) :
    StrongEnergyCondition Ψ := by
  intro x
  rw [hb x]
  nlinarith [hρ x]

/-- Vacuum energy / cosmological constant (`w = -1`) sits on the NEC boundary. -/
theorem vacuum_nec_zero {Ψ : Psi X} (hb : Barotropic (-1) Ψ) :
    ∀ x, Ψ.phys.ρ x + Ψ.phys.p x = 0 := by
  intro x
  rw [hb x]
  ring

/-- Vacuum energy (`w = -1`) with strictly positive density violates SEC
    (`ρ + 3p < 0`, the structural signature of accelerated expansion). -/
theorem vacuum_sec_violated {Ψ : Psi X} (hb : Barotropic (-1) Ψ)
    {x : X} (hρ : 0 < Ψ.phys.ρ x) :
    Ψ.phys.ρ x + 3 * Ψ.phys.p x < 0 := by
  rw [hb x]
  linarith

/-- Radiation (`w = 1/3`) satisfies the conformal trace-free condition `ρ - 3p = 0`. -/
theorem radiation_trace_free {Ψ : Psi X} (hb : Barotropic (1 / 3 : ℝ) Ψ) :
    ∀ x, Ψ.phys.ρ x - 3 * Ψ.phys.p x = 0 := by
  intro x
  rw [hb x]
  ring

/-- Stiff matter (`w = 1`) with nonnegative density saturates the DEC boundary. -/
theorem stiff_dominant_boundary {Ψ : Psi X}
    (hρ : WeakEnergyCondition Ψ) (hb : Barotropic 1 Ψ) :
    ∀ x, |Ψ.phys.p x| = Ψ.phys.ρ x := by
  intro x
  rw [hb x, one_mul, abs_of_nonneg (hρ x)]

/-- Strict extremal principle: `Ψ₀` uniquely minimizes `A`. -/
def StrictExtremal (A : Psi X → ℝ) (Ψ₀ : Psi X) : Prop :=
  ∀ Ψ, Ψ ≠ Ψ₀ → A Ψ₀ < A Ψ

/-- Every strict extremal is an extremal. -/
theorem strict_extremal_implies_extremal {A : Psi X → ℝ} {Ψ₀ : Psi X}
    (h : StrictExtremal A Ψ₀) : Extremal A Ψ₀ := by
  intro Ψ
  by_cases hEq : Ψ = Ψ₀
  · rw [hEq]
  · exact le_of_lt (h Ψ hEq)

/-- A strict extremal state is unique. -/
theorem strict_extremal_unique {A : Psi X → ℝ} {Ψ₁ Ψ₂ : Psi X}
    (h₁ : StrictExtremal A Ψ₁) (h₂ : StrictExtremal A Ψ₂) : Ψ₁ = Ψ₂ := by
  by_contra hne
  have hlt1 : A Ψ₁ < A Ψ₂ := h₁ Ψ₂ (Ne.symm hne)
  have hlt2 : A Ψ₂ < A Ψ₁ := h₂ Ψ₁ hne
  linarith

/-- Adding any constant shift to the action preserves extremals. -/
theorem extremal_add_const {A : Psi X → ℝ} {Ψ₀ : Psi X} (c : ℝ)
    (h : Extremal A Ψ₀) : Extremal (fun Ψ => A Ψ + c) Ψ₀ := by
  intro Ψ
  linarith [h Ψ]

/-- Scaling the action by a nonnegative constant preserves extremals. -/
theorem extremal_nonneg_scale {A : Psi X → ℝ} {Ψ₀ : Psi X} {c : ℝ}
    (hc : 0 ≤ c) (h : Extremal A Ψ₀) : Extremal (fun Ψ => c * A Ψ) Ψ₀ := by
  intro Ψ
  exact mul_le_mul_of_nonneg_left (h Ψ) hc

/-- Composing the action with any monotone function preserves extremals. -/
theorem extremal_mono_comp {A : Psi X → ℝ} {Ψ₀ : Psi X} {f : ℝ → ℝ}
    (hf : Monotone f) (h : Extremal A Ψ₀) : Extremal (fun Ψ => f (A Ψ)) Ψ₀ := by
  intro Ψ
  exact hf (h Ψ)

/-- If `Ψ₀` simultaneously minimizes `A₁` and `A₂`, it minimizes `A₁ + A₂`. -/
theorem extremal_add {A₁ A₂ : Psi X → ℝ} {Ψ₀ : Psi X}
    (h₁ : Extremal A₁ Ψ₀) (h₂ : Extremal A₂ Ψ₀) :
    Extremal (fun Ψ => A₁ Ψ + A₂ Ψ) Ψ₀ := by
  intro Ψ
  linarith [h₁ Ψ, h₂ Ψ]

/-- Consistency is equivalent under equal law and equal density. -/
theorem consistent_iff_of_eq {Ψ Ψ' : Psi X}
    (hlaw : Ψ'.math.Law = Ψ.math.Law) (hρ : Ψ'.phys.ρ = Ψ.phys.ρ) :
    Consistent Ψ' ↔ Consistent Ψ := by
  unfold Consistent
  rw [hlaw, hρ]

/-- Pullback of the material aspect `Obverse` along any map `f : Y → X`. -/
def pullbackObverse {Y : Type*} (f : Y → X) (o : Obverse X) : Obverse Y :=
  { ρ := o.ρ ∘ f, p := o.p ∘ f }

/-- Pullback of a coupled state `Psi` along a map `f : Y → X`,
    lifting the law to the preimage. -/
def pullbackPsi {Y : Type*} (f : Y → X) (Ψ : Psi X) : Psi Y :=
  { phys := pullbackObverse f Ψ.phys
    math := { Law := fun ρY => ∃ ρX, Ψ.math.Law ρX ∧ ρY = ρX ∘ f } }

/-- Pullback preserves consistency. -/
theorem consistent_pullback {Y : Type*} (f : Y → X) {Ψ : Psi X}
    (h : Consistent Ψ) : Consistent (pullbackPsi f Ψ) :=
  ⟨Ψ.phys.ρ, h, rfl⟩

/-- Pullback preserves the weak energy condition. -/
theorem weak_energy_pullback {Y : Type*} (f : Y → X) {Ψ : Psi X}
    (h : WeakEnergyCondition Ψ) : WeakEnergyCondition (pullbackPsi f Ψ) :=
  fun y => h (f y)

/-- Pullback preserves the null energy condition. -/
theorem null_energy_pullback {Y : Type*} (f : Y → X) {Ψ : Psi X}
    (h : NullEnergyCondition Ψ) : NullEnergyCondition (pullbackPsi f Ψ) :=
  fun y => h (f y)

/-- Pullback preserves the dominant energy condition. -/
theorem dominant_energy_pullback {Y : Type*} (f : Y → X) {Ψ : Psi X}
    (h : DominantEnergyCondition Ψ) : DominantEnergyCondition (pullbackPsi f Ψ) :=
  fun y => h (f y)

/-- Pullback preserves the strong energy condition. -/
theorem strong_energy_pullback {Y : Type*} (f : Y → X) {Ψ : Psi X}
    (h : StrongEnergyCondition Ψ) : StrongEnergyCondition (pullbackPsi f Ψ) :=
  fun y => h (f y)

/-- Pullback preserves a barotropic equation of state. -/
theorem barotropic_pullback {Y : Type*} (f : Y → X) {w : ℝ} {Ψ : Psi X}
    (h : Barotropic w Ψ) : Barotropic w (pullbackPsi f Ψ) :=
  fun y => h (f y)

/-- Integrated summary theorem for a barotropic F-Theory model with `0 ≤ w ≤ 1`:
    internal coherence and all four standard energy conditions hold at `Ψ₀`. -/
theorem model_barotropic_summary (M : FTheoryModel X) {w : ℝ}
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1)
    (hρ : WeakEnergyCondition M.Ψ₀) (hb : Barotropic w M.Ψ₀) :
    Extremal M.A M.Ψ₀ ∧ Consistent M.Ψ₀ ∧
    WeakEnergyCondition M.Ψ₀ ∧ NullEnergyCondition M.Ψ₀ ∧
    DominantEnergyCondition M.Ψ₀ ∧ StrongEnergyCondition M.Ψ₀ := by
  have hwabs : |w| ≤ 1 := abs_le.mpr ⟨by linarith, hw1⟩
  have hdec : DominantEnergyCondition M.Ψ₀ := barotropic_dominant hwabs hρ hb
  have hnec : NullEnergyCondition M.Ψ₀ := dominant_implies_null hdec
  have hsec : StrongEnergyCondition M.Ψ₀ := barotropic_strong (by linarith) hρ hb
  exact ⟨M.extremal_condition, M.consistency_condition, hρ, hnec, hdec, hsec⟩

end FTheory
