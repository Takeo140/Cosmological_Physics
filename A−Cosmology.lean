License Apache-2.0  Takeo Yamamoto
import Mathlib.Data.Real.Basic
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic

namespace AbstractCosmology

/-!
Abstract Cosmology Formalization (Lean 4 / Mathlib)

Integrates:
1. Topological structure: fields `ρ`, `p` are continuous maps `C(X, ℝ)`, and
   compactness yields existence of an extremal state (`exists_extremal_on_compact`).
2. Standard energy conditions (WEC = `ρ ≥ 0 ∧ ρ + p ≥ 0`, NEC, DEC) and their
   implications, plus barotropic equation of state `p = w * ρ`.
3. FLRW-style 1D cosmic time specialization with positive differentiable scale
   factor `a(t)`, Hubble parameter `H = a'/a`, and continuity equation
   `ρ' + 3 H (ρ + p) = 0`.
4. Non-trivial conservation theorem: under a barotropic law,
   `ρ(t) * a(t)^(3*(1+w))` is constant in time, with corollaries for dust
   (`w = 0`), radiation (`w = 1/3`), and dark energy (`w = -1`).

Note: Renamed from `FTheory` to `AbstractCosmology` to avoid collision with
string-theoretic F-theory.
-/

/-! ### Part 1: Topological Variational Skeleton -/

variable {X : Type*} [TopologicalSpace X]

/-- Obverse: continuous material fields (density and pressure) on space/spacetime `X`. -/
structure Obverse (X : Type*) [TopologicalSpace X] where
  ρ : C(X, ℝ)
  p : C(X, ℝ)

/-- Reverse: formal law constraint on the density and pressure fields. -/
structure Reverse (X : Type*) [TopologicalSpace X] where
  Law : C(X, ℝ) → C(X, ℝ) → Prop

/-- Coupled state. -/
structure Psi (X : Type*) [TopologicalSpace X] where
  phys : Obverse X
  math : Reverse X

/-- Extremal principle: `Ψ₀` minimizes the action `A` on a feasible set `S`. -/
def ExtremalOn (A : Psi X → ℝ) (S : Set (Psi X)) (Ψ₀ : Psi X) : Prop :=
  Ψ₀ ∈ S ∧ ∀ Ψ ∈ S, A Ψ₀ ≤ A Ψ

/-- Obverse-reverse consistency: `(ρ, p)` obeys `Law`. -/
def Consistent (Ψ : Psi X) : Prop :=
  Ψ.math.Law Ψ.phys.ρ Ψ.phys.p

/-- Integrated abstract cosmological model on a feasible domain `S`. -/
structure Model (X : Type*) [TopologicalSpace X] where
  S : Set (Psi X)
  A : Psi X → ℝ
  Ψ₀ : Psi X
  extremal_condition : ExtremalOn A S Ψ₀
  consistency_condition : Consistent Ψ₀

/-- Main structural coherence theorem. -/
theorem internal_coherence (M : Model X) :
    ExtremalOn M.A M.S M.Ψ₀ ∧ Consistent M.Ψ₀ :=
  ⟨M.extremal_condition, M.consistency_condition⟩

/-- Uniqueness of the extremal action value on `S`. -/
theorem extremal_action_unique {A : Psi X → ℝ} {S : Set (Psi X)} {Ψ₁ Ψ₂ : Psi X}
    (h₁ : ExtremalOn A S Ψ₁) (h₂ : ExtremalOn A S Ψ₂) : A Ψ₁ = A Ψ₂ :=
  le_antisymm (h₁.2 Ψ₂ h₂.1) (h₂.2 Ψ₁ h₁.1)

/-- Using topology: if the admissible state space `S` is compact and nonempty
and the action `A` is continuous on `S`, an extremal state exists. -/
theorem exists_extremal_on_compact [TopologicalSpace (Psi X)]
    {A : Psi X → ℝ} {S : Set (Psi X)}
    (hS : IsCompact S) (hne : S.Nonempty) (hA : ContinuousOn A S) :
    ∃ Ψ₀, ExtremalOn A S Ψ₀ := by
  obtain ⟨Ψ₀, hmem, hmin⟩ := hS.exists_isMinOn hne hA
  exact ⟨Ψ₀, hmem, fun Ψ hΨ => hmin hΨ⟩

/-- Consistency transports along a law- and field-preserving change of state. -/
theorem consistent_transport {Ψ Ψ' : Psi X}
    (hlaw : Ψ'.math.Law = Ψ.math.Law)
    (hρ : Ψ'.phys.ρ = Ψ.phys.ρ)
    (hp : Ψ'.phys.p = Ψ.phys.p)
    (h : Consistent Ψ) : Consistent Ψ' := by
  unfold Consistent at *
  rw [hlaw, hρ, hp]
  exact h

/-! ### Part 2: Energy Conditions and Barotropic State -/

/-- Null energy condition: `ρ + p ≥ 0` everywhere. -/
def NullEnergyCondition (Ψ : Psi X) : Prop :=
  ∀ x, 0 ≤ Ψ.phys.ρ x + Ψ.phys.p x

/-- Weak energy condition (perfect fluid): `ρ ≥ 0` and `ρ + p ≥ 0` everywhere. -/
def WeakEnergyCondition (Ψ : Psi X) : Prop :=
  ∀ x, 0 ≤ Ψ.phys.ρ x ∧ 0 ≤ Ψ.phys.ρ x + Ψ.phys.p x

/-- Dominant energy condition: `|p| ≤ ρ` everywhere. -/
def DominantEnergyCondition (Ψ : Psi X) : Prop :=
  ∀ x, |Ψ.phys.p x| ≤ Ψ.phys.ρ x

/-- DEC implies NEC. -/
theorem dominant_implies_null {Ψ : Psi X}
    (h : DominantEnergyCondition Ψ) : NullEnergyCondition Ψ := by
  intro x
  have h1 := neg_abs_le (Ψ.phys.p x)
  have h2 := h x
  linarith

/-- DEC implies WEC. -/
theorem dominant_implies_weak {Ψ : Psi X}
    (h : DominantEnergyCondition Ψ) : WeakEnergyCondition Ψ := by
  intro x
  refine ⟨le_trans (abs_nonneg _) (h x), dominant_implies_null h x⟩

/-- Barotropic equation of state: `p = w * ρ` everywhere. -/
def Barotropic (w : ℝ) (Ψ : Psi X) : Prop :=
  ∀ x, Ψ.phys.p x = w * Ψ.phys.ρ x

/-- Barotropic state with `|w| ≤ 1` and `ρ ≥ 0` satisfies DEC. -/
theorem barotropic_dominant {w : ℝ} {Ψ : Psi X}
    (hw : |w| ≤ 1) (hρ : ∀ x, 0 ≤ Ψ.phys.ρ x)
    (hb : Barotropic w Ψ) : DominantEnergyCondition Ψ := by
  intro x
  rw [hb x, abs_mul, abs_of_nonneg (hρ x)]
  exact mul_le_of_le_one_left (hρ x) hw

/-- Dust (`w = 0`) has zero pressure. -/
theorem dust_pressure_zero {Ψ : Psi X} (hb : Barotropic 0 Ψ) :
    ∀ x, Ψ.phys.p x = 0 := by
  intro x
  rw [hb x, zero_mul]

/-- If a model's extremal state satisfies DEC, it satisfies both WEC and NEC. -/
theorem model_energy_conditions (M : Model X)
    (h : DominantEnergyCondition M.Ψ₀) :
    WeakEnergyCondition M.Ψ₀ ∧ NullEnergyCondition M.Ψ₀ :=
  ⟨dominant_implies_weak h, dominant_implies_null h⟩

/-! ### Part 3: FLRW 1D Time Specialization & Continuity Law -/

/-- Hubble parameter `H(t) = a'(t) / a(t)`. -/
noncomputable def hubble (a a' : ℝ → ℝ) (t : ℝ) : ℝ :=
  a' t / a t

/-- Cosmological continuity equation (energy conservation):
`ρ'(t) + 3 H(t) (ρ(t) + p(t)) = 0`. -/
def ContinuityLaw (a a' ρ' : ℝ → ℝ) : C(ℝ, ℝ) → C(ℝ, ℝ) → Prop :=
  fun ρ p => ∀ t, ρ' t + 3 * hubble a a' t * (ρ t + p t) = 0

/-- Smooth FLRW background coupled with an abstract `Psi ℝ` state. -/
structure FLRWState where
  a : ℝ → ℝ
  a' : ℝ → ℝ
  ρ' : ℝ → ℝ
  ha_pos : ∀ t, 0 < a t
  ha_deriv : ∀ t, HasDerivAt a (a' t) t
  hρ_deriv : ∀ t, HasDerivAt state.phys.ρ (ρ' t) t
  state : Psi ℝ
  law_eq : state.math.Law = ContinuityLaw a a' ρ'

/-- **Main cosmological theorem (fluid scaling conservation):**
If an FLRW state is consistent with the continuity equation and obeys a
barotropic equation of state `p = w * ρ`, then `ρ(t) * a(t)^(3*(1+w))` is
constant in cosmic time. -/
theorem barotropic_conservation (F : FLRWState) {w : ℝ}
    (hcons : Consistent F.state) (hb : Barotropic w F.state) (t t₀ : ℝ) :
    F.state.phys.ρ t * F.a t ^ (3 * (1 + w)) =
      F.state.phys.ρ t₀ * F.a t₀ ^ (3 * (1 + w)) := by
  set r : ℝ := 3 * (1 + w)
  set Q : ℝ → ℝ := fun s => F.state.phys.ρ s * F.a s ^ r
  have hcont : ContinuityLaw F.a F.a' F.ρ' F.state.phys.ρ F.state.phys.p := by
    unfold Consistent at hcons
    rwa [F.law_eq] at hcons
  have hQ_deriv : ∀ s, HasDerivAt Q 0 s := by
    intro s
    have hpos : 0 < F.a s := F.ha_pos s
    have hne : F.a s ≠ 0 := ne_of_gt hpos
    have hpow : HasDerivAt (fun x => F.a x ^ r) (r * F.a s ^ (r - 1) * F.a' s) s :=
      (F.ha_deriv s).rpow_const (Or.inl hne)
    have hmul :
        HasDerivAt Q
          (F.ρ' s * F.a s ^ r + F.state.phys.ρ s * (r * F.a s ^ (r - 1) * F.a' s)) s :=
      (F.hρ_deriv s).mul hpow
    have hzero :
        F.ρ' s * F.a s ^ r + F.state.phys.ρ s * (r * F.a s ^ (r - 1) * F.a' s) = 0 := by
      have hsub : F.a s ^ (r - 1) = F.a s ^ r / F.a s := by
        rw [Real.rpow_sub hpos, Real.rpow_one]
      have hlaw_s := hcont s
      rw [hb s] at hlaw_s
      unfold hubble at hlaw_s
      rw [hsub]
      calc
        F.ρ' s * F.a s ^ r + F.state.phys.ρ s * (r * (F.a s ^ r / F.a s) * F.a' s)
            = F.a s ^ r * (F.ρ' s + 3 * (F.a' s / F.a s) * (F.state.phys.ρ s + w * F.state.phys.ρ s)) := by
              ring
        _ = F.a s ^ r * 0 := by rw [hlaw_s]
        _ = 0 := by ring
    simpa [hzero] using hmul
  exact is_const_of_deriv_eq_zero
    (fun s => (hQ_deriv s).differentiableAt)
    (fun s => (hQ_deriv s).deriv)
    t t₀

/-- Dust corollary (`w = 0`): `ρ(t) * a(t)^3` is constant. -/
theorem dust_conservation (F : FLRWState)
    (hcons : Consistent F.state) (hb : Barotropic 0 F.state) (t t₀ : ℝ) :
    F.state.phys.ρ t * F.a t ^ (3 : ℝ) = F.state.phys.ρ t₀ * F.a t₀ ^ (3 : ℝ) := by
  simpa using barotropic_conservation F hcons hb t t₀

/-- Radiation corollary (`w = 1/3`): `ρ(t) * a(t)^4` is constant. -/
theorem radiation_conservation (F : FLRWState)
    (hcons : Consistent F.state) (hb : Barotropic (1 / 3) F.state) (t t₀ : ℝ) :
    F.state.phys.ρ t * F.a t ^ (4 : ℝ) = F.state.phys.ρ t₀ * F.a t₀ ^ (4 : ℝ) := by
  have h := barotropic_conservation F hcons hb t t₀
  norm_num at h
  exact h

/-- Cosmological constant corollary (`w = -1`): density `ρ(t)` is constant. -/
theorem dark_energy_constant (F : FLRWState)
    (hcons : Consistent F.state) (hb : Barotropic (-1) F.state) (t t₀ : ℝ) :
    F.state.phys.ρ t = F.state.phys.ρ t₀ := by
  simpa using barotropic_conservation F hcons hb t t₀

end AbstractCosmology
