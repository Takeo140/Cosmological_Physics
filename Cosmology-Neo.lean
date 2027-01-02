License Apache 2.0  Takeo Yamamoto
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Basic
import Mathlib.Logic.Basic
import Mathlib.Tactic

namespace FTheory

/-!
F-Theory Cosmological Physics (Astrophysical Specialization)
Proof-oriented structural formalization.

This extends the original obverse/reverse coupled state and extremal
principle with FLRW cosmological kinematics and dynamics (natural units c = 1):
- Strong Energy Condition (SEC)
- Cosmological barotropic components (dust, radiation, dark energy / Λ)
- Friedmann, acceleration, and fluid continuity laws as `Reverse` constraints
- Deceleration under SEC, acceleration under w < -1/3 or Λ > 0,
  critical density for flat universes, and density evolution.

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

/-- The extremal action value is unique. -/
theorem extremal_action_unique {A : Psi X → ℝ} {Ψ₁ Ψ₂ : Psi X}
    (h₁ : Extremal A Ψ₁) (h₂ : Extremal A Ψ₂) : A Ψ₁ = A Ψ₂ :=
  le_antisymm (h₁ Ψ₂) (h₂ Ψ₁)

/-! ### Energy Conditions -/

/-- Weak energy condition (WEC): density is everywhere nonnegative. -/
def WeakEnergyCondition (Ψ : Psi X) : Prop :=
  ∀ x, 0 ≤ Ψ.phys.ρ x

/-- Null energy condition (NEC): ρ + p ≥ 0 everywhere. -/
def NullEnergyCondition (Ψ : Psi X) : Prop :=
  ∀ x, 0 ≤ Ψ.phys.ρ x + Ψ.phys.p x

/-- Dominant energy condition (DEC): |p| ≤ ρ everywhere. -/
def DominantEnergyCondition (Ψ : Psi X) : Prop :=
  ∀ x, |Ψ.phys.p x| ≤ Ψ.phys.ρ x

/-- Strong energy condition (SEC): ρ + p ≥ 0 and ρ + 3p ≥ 0 everywhere. -/
def StrongEnergyCondition (Ψ : Psi X) : Prop :=
  NullEnergyCondition Ψ ∧ ∀ x, 0 ≤ Ψ.phys.ρ x + 3 * Ψ.phys.p x

theorem dominant_implies_weak {Ψ : Psi X}
    (h : DominantEnergyCondition Ψ) : WeakEnergyCondition Ψ := by
  intro x
  exact le_trans (abs_nonneg _) (h x)

theorem dominant_implies_null {Ψ : Psi X}
    (h : DominantEnergyCondition Ψ) : NullEnergyCondition Ψ := by
  intro x
  have h1 := neg_abs_le (Ψ.phys.p x)
  have h2 := h x
  linarith

/-! ### Barotropic Equation of State & Cosmological Components -/

/-- Barotropic equation of state with constant `w`: p = w * ρ. -/
def Barotropic (w : ℝ) (Ψ : Psi X) : Prop :=
  ∀ x, Ψ.phys.p x = w * Ψ.phys.ρ x

theorem barotropic_dominant {w : ℝ} {Ψ : Psi X}
    (hw : |w| ≤ 1) (hρ : WeakEnergyCondition Ψ)
    (hb : Barotropic w Ψ) : DominantEnergyCondition Ψ := by
  intro x
  rw [hb x, abs_mul, abs_of_nonneg (hρ x)]
  exact mul_le_of_le_one_left (hρ x) hw

/-- A barotropic fluid with w ≥ -1/3 and nonnegative density satisfies SEC. -/
theorem barotropic_strong {w : ℝ} {Ψ : Psi X}
    (hw : -1 / 3 ≤ w) (hρ : WeakEnergyCondition Ψ)
    (hb : Barotropic w Ψ) : StrongEnergyCondition Ψ := by
  constructor
  · intro x
    have := hρ x
    rw [hb x]
    nlinarith
  · intro x
    have := hρ x
    rw [hb x]
    nlinarith

/-- Dust / non-relativistic matter (w = 0) has zero pressure. -/
theorem dust_pressure_zero {Ψ : Psi X} (hb : Barotropic 0 Ψ) :
    ∀ x, Ψ.phys.p x = 0 := by
  intro x
  rw [hb x, zero_mul]

/-- Radiation (w = 1/3) has a traceless stress-energy tensor: ρ - 3p = 0. -/
theorem radiation_trace_zero {Ψ : Psi X} (hb : Barotropic (1 / 3) Ψ) :
    ∀ x, Ψ.phys.ρ x - 3 * Ψ.phys.p x = 0 := by
  intro x
  rw [hb x]
  ring

/-- Cosmological constant / dark energy (w = -1) satisfies ρ + p = 0. -/
theorem dark_energy_null_boundary {Ψ : Psi X} (hb : Barotropic (-1) Ψ) :
    ∀ x, Ψ.phys.ρ x + Ψ.phys.p x = 0 := by
  intro x
  rw [hb x]
  ring

/-- Cosmological constant (w = -1) with strictly positive density violates SEC. -/
theorem dark_energy_violates_SEC {Ψ : Psi X} (hb : Barotropic (-1) Ψ)
    {x : X} (hρ : 0 < Ψ.phys.ρ x) :
    ¬ (0 ≤ Ψ.phys.ρ x + 3 * Ψ.phys.p x) := by
  rw [hb x]
  linarith

/-! ### FLRW Cosmology (Natural Units c = 1) -/

/-- Fundamental cosmological parameters.
`κ` represents the Einstein gravitational constant `8πG > 0`.
`k` is the spatial curvature parameter (-1, 0, +1 or general ℝ).
`Λ` is the cosmological constant. -/
structure CosmoParams where
  κ : ℝ
  k : ℝ
  Λ : ℝ
  κ_pos : 0 < κ

/-- FLRW geometric and kinematic fields over time `ℝ`.
`a`, `a_dot`, `a_ddot` represent the scale factor and its first two
time derivatives; `H` is the Hubble parameter; `ρ_dot` is the time
derivative of density. -/
structure FLRWFields where
  a : ℝ → ℝ
  a_dot : ℝ → ℝ
  a_ddot : ℝ → ℝ
  H : ℝ → ℝ
  ρ_dot : ℝ → ℝ
  a_pos : ∀ t, 0 < a t
  hubble_def : ∀ t, H t = a_dot t / a t

/-- The FLRW cosmological law bundle encoded as a `Reverse` constraint:
1. First Friedmann equation: `H² = (κ / 3) ρ - k / a² + Λ / 3`
2. Acceleration equation:   `ä / a = -(κ / 6) (ρ + 3p) + Λ / 3`
3. Continuity equation:     `ρ̇ + 3 H (ρ + p) = 0` -/
def FLRWLaws (P : CosmoParams) (G : FLRWFields) (p : ℝ → ℝ) :
    (ℝ → ℝ) → Prop :=
  fun ρ =>
    (∀ t, (G.H t) ^ 2 = (P.κ / 3) * ρ t - P.k / (G.a t) ^ 2 + P.Λ / 3) ∧
    (∀ t, G.a_ddot t / G.a t = -(P.κ / 6) * (ρ t + 3 * p t) + P.Λ / 3) ∧
    (∀ t, G.ρ_dot t + 3 * G.H t * (ρ t + p t) = 0)

/-- Construct the coupled F-Theory state `Psi ℝ` for an FLRW universe. -/
def flrwPsi (P : CosmoParams) (G : FLRWFields) (ρ p : ℝ → ℝ) : Psi ℝ where
  phys := { ρ := ρ, p := p }
  math := { Law := FLRWLaws P G p }

/-- Under `Λ = 0`, the Strong Energy Condition implies cosmic deceleration (`ä ≤ 0`). -/
theorem deceleration_under_SEC (P : CosmoParams) (G : FLRWFields)
    (ρ p : ℝ → ℝ)
    (hΛ : P.Λ = 0)
    (hcons : Consistent (flrwPsi P G ρ p))
    (hsec : StrongEnergyCondition (flrwPsi P G ρ p)) :
    ∀ t, G.a_ddot t ≤ 0 := by
  intro t
  have hacc := hcons.2.1 t
  rw [hΛ] at hacc
  have ha : 0 < G.a t := G.a_pos t
  have hκ : 0 < P.κ := P.κ_pos
  have h3p : 0 ≤ ρ t + 3 * p t := hsec.2 t
  have hdiv : G.a_ddot t / G.a t ≤ 0 := by nlinarith
  have hmul : G.a_ddot t = G.a_ddot t / G.a t * G.a t := by
    field_simp [ne_of_gt ha]
  rw [hmul]
  nlinarith

/-- Under `Λ = 0`, a barotropic fluid with `w < -1/3` and `ρ > 0` drives
accelerated expansion (`ä > 0`). -/
theorem acceleration_from_dark_energy (P : CosmoParams) (G : FLRWFields)
    (ρ p : ℝ → ℝ) (w : ℝ)
    (hΛ : P.Λ = 0)
    (hw : w < -1 / 3)
    (hb : Barotropic w (flrwPsi P G ρ p))
    (hcons : Consistent (flrwPsi P G ρ p))
    {t : ℝ} (hρ : 0 < ρ t) :
    0 < G.a_ddot t := by
  have hacc := hcons.2.1 t
  have hpt : p t = w * ρ t := hb t
  rw [hΛ, hpt] at hacc
  have ha : 0 < G.a t := G.a_pos t
  have hκ : 0 < P.κ := P.κ_pos
  have hdiv : 0 < G.a_ddot t / G.a t := by nlinarith
  have hmul : G.a_ddot t = G.a_ddot t / G.a t * G.a t := by
    field_simp [ne_of_gt ha]
  rw [hmul]
  nlinarith

/-- In a vacuum (`ρ = 0`, `p = 0`), a positive cosmological constant (`Λ > 0`)
causes de Sitter-type accelerated expansion (`ä > 0`). -/
theorem lambda_causes_acceleration (P : CosmoParams) (G : FLRWFields)
    (ρ p : ℝ → ℝ)
    (hΛ : 0 < P.Λ)
    (hcons : Consistent (flrwPsi P G ρ p))
    {t : ℝ} (hρ : ρ t = 0) (hp : p t = 0) :
    0 < G.a_ddot t := by
  have hacc := hcons.2.1 t
  rw [hρ, hp] at hacc
  have ha : 0 < G.a t := G.a_pos t
  have hdiv : 0 < G.a_ddot t / G.a t := by linarith
  have hmul : G.a_ddot t = G.a_ddot t / G.a t * G.a t := by
    field_simp [ne_of_gt ha]
  rw [hmul]
  nlinarith

/-- In a spatially flat (`k = 0`) universe with `Λ = 0`, density equals
the critical density `ρ_c = 3 H² / κ`. -/
theorem flat_universe_critical_density (P : CosmoParams) (G : FLRWFields)
    (ρ p : ℝ → ℝ)
    (hk : P.k = 0) (hΛ : P.Λ = 0)
    (hcons : Consistent (flrwPsi P G ρ p)) :
    ∀ t, ρ t = 3 * (G.H t) ^ 2 / P.κ := by
  intro t
  have hf := hcons.1 t
  rw [hk, hΛ] at hf
  have hκ : P.κ ≠ 0 := ne_of_gt P.κ_pos
  field_simp [hκ] at hf ⊢
  linarith

/-- For a cosmological constant (`w = -1`), the continuity equation enforces
constant energy density (`ρ̇ = 0`). -/
theorem continuity_cosmological_constant (P : CosmoParams) (G : FLRWFields)
    (ρ p : ℝ → ℝ)
    (hb : Barotropic (-1) (flrwPsi P G ρ p))
    (hcons : Consistent (flrwPsi P G ρ p)) :
    ∀ t, G.ρ_dot t = 0 := by
  intro t
  have hc := hcons.2.2 t
  have hnull : ρ t + p t = 0 := dark_energy_null_boundary hb t
  rw [hnull] at hc
  linarith

/-- In an expanding universe (`H ≥ 0`) satisfying the Null Energy Condition,
the fluid continuity equation forces density to be non-increasing (`ρ̇ ≤ 0`). -/
theorem continuity_density_nonincreasing (P : CosmoParams) (G : FLRWFields)
    (ρ p : ℝ → ℝ)
    (hH : ∀ t, 0 ≤ G.H t)
    (hnec : NullEnergyCondition (flrwPsi P G ρ p))
    (hcons : Consistent (flrwPsi P G ρ p)) :
    ∀ t, G.ρ_dot t ≤ 0 := by
  intro t
  have hc := hcons.2.2 t
  have h1 := hH t
  have h2 := hnec t
  nlinarith

/-- Consistency transports along a density-preserving change of state. -/
theorem consistent_transport {Ψ Ψ' : Psi X}
    (hlaw : Ψ'.math.Law = Ψ.math.Law) (hρ : Ψ'.phys.ρ = Ψ.phys.ρ)
    (h : Consistent Ψ) : Consistent Ψ' := by
  unfold Consistent at *
  rw [hlaw, hρ]
  exact h

/-- A model whose extremal state satisfies DEC satisfies both WEC and NEC. -/
theorem model_energy_conditions (M : FTheoryModel X)
    (h : DominantEnergyCondition M.Ψ₀) :
    WeakEnergyCondition M.Ψ₀ ∧ NullEnergyCondition M.Ψ₀ :=
  ⟨dominant_implies_weak h, dominant_implies_null h⟩

end FTheory
