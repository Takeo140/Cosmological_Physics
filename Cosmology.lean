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

end FTheory
