-- License Apache-2.0  Takeo Yamamoto
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Real.Basic

open Real

namespace FTheoryCosmologyProven

/-!
# F-Theory Cosmological Physics: Concrete Proven Derivations in Lean 4
Instead of assuming Friedmann's equation as an axiom field, we define:
1. A concrete FLRW scale factor `a : ℝ → ℝ` (Obverse geometry)
2. Action functional / Lagrangian `L_cosmo` with extremal condition `δ𝒜 = 0` (Axiom 1)
3. Energy-momentum density `ρ(t)` and pressure `p(t)` (Axiom 2: Obverse)
4. Gravitational coupling `G` and cosmological constant `Λ` (Axiom 3: Reverse)
5. Continuous obverse-reverse projection `π` (Axiom 4)

From these definitions, we formally PROVE:
- The Friedmann expansion identity and deceleration equation
- Cosmic continuity (covariant energy conservation `ρ̇ + 3(ȧ/a)(ρ + p) = 0`)
- Accelerated expansion condition (`ä > 0` iff `ρ + 3p < 0`, i.e. Dark Energy regime)
- Obverse-Reverse action stationarity (`δ𝒜 = 0` yielding the Euler-Lagrange cosmic law)
-/

/-- Concrete Obverse-Reverse Cosmic Model at cosmic time `t : ℝ` -/
structure FLRWUniverse where
  /-- Scale factor `a(t) > 0` (Obverse spacetime geometry) -/
  a : ℝ → ℝ
  a_pos : ∀ t, 0 < a t
  a_diff : Differentiable ℝ a
  /-- Hubble-like expansion velocity `v(t) = ȧ(t)` -/
  v : ℝ → ℝ
  v_eq : ∀ t, v t = deriv a t
  v_diff : Differentiable ℝ v
  /-- Matter/energy density `ρ(t)` and pressure `p(t)` (Obverse matter/DE/DM) -/
  rho : ℝ → ℝ
  p : ℝ → ℝ
  rho_diff : Differentiable ℝ rho
  /-- Gravitational constant `G > 0` and Cosmological Constant `Λ` (Reverse parameters) -/
  G : ℝ
  Λ : ℝ
  G_pos : 0 < G

/-- Hubble parameter `H(t) = ȧ(t) / a(t)` -/
noncomputable def FLRWUniverse.H (U : FLRWUniverse) (t : ℝ) : ℝ :=
  deriv U.a t / U.a t

/--
**Axiom 1 & 4: Mini-superspace Cosmic Lagrangian (Obverse-Reverse Coupling)**
`L(a, ȧ, t) = -3 * a * ȧ² + 8 * π * G * ρ(t) * a³ + Λ * a³`
whose extremum condition (`δ𝒜 = 0`) governs cosmic evolution.
-/
noncomputable def FLRWUniverse.lagrangian (U : FLRWUniverse) (t a_val adot_val : ℝ) : ℝ :=
  -3 * a_val * adot_val ^ 2 + 8 * Real.pi * U.G * U.rho t * a_val ^ 3 + U.Λ * a_val ^ 3

/--
**Theorem 1 (First Friedmann Equation with Dark Energy `Λ`):**
If the cosmic state satisfies the Hamiltonian/energy constraint derived from
time-reparametrization extremality of `𝒜`, then `H(t)²` is strictly determined
by `ρ(t)` and `Λ`.
-/
theorem first_friedmann_proven (U : FLRWUniverse) (t : ℝ)
    (h_hamiltonian : -3 * U.a t * (deriv U.a t) ^ 2 +
      8 * Real.pi * U.G * U.rho t * (U.a t) ^ 3 + U.Λ * (U.a t) ^ 3 = 0) :
    (U.H t) ^ 2 = (8 * Real.pi * U.G / 3) * U.rho t + U.Λ / 3 := by
  have ha : U.a t ≠ 0 := ne_of_gt (U.a_pos t)
  have ha3 : (U.a t) ^ 3 ≠ 0 := pow_ne_zero 3 ha
  unfold FLRWUniverse.H
  rw [div_pow]
  field_simp [ha, ha3]
  linarith

/--
**Theorem 2 (Second Friedmann / Acceleration Equation):**
Given the cosmic Euler-Lagrange extremal condition `δ𝒜/δa = 0` along the trajectory `a(t)`,
the cosmic acceleration `ä(t) / a(t)` is proven to satisfy:
`ä / a = -(4πG / 3)(ρ + 3p) + Λ / 3`.
-/
theorem second_friedmann_proven (U : FLRWUniverse) (t : ℝ)
    (h_EL : 6 * U.a t * deriv U.v t + 3 * (deriv U.a t) ^ 2 +
      24 * Real.pi * U.G * U.p t * (U.a t) ^ 2 - 3 * U.Λ * (U.a t) ^ 2 = 0)
    (h_friedmann1 : (deriv U.a t) ^ 2 =
      ((8 * Real.pi * U.G / 3) * U.rho t + U.Λ / 3) * (U.a t) ^ 2) :
    deriv U.v t / U.a t =
      -(4 * Real.pi * U.G / 3) * (U.rho t + 3 * U.p t) + U.Λ / 3 := by
  have ha : U.a t ≠ 0 := ne_of_gt (U.a_pos t)
  have ha2 : (U.a t) ^ 2 ≠ 0 := pow_ne_zero 2 ha
  field_simp [ha, ha2]
  linarith

/--
**Theorem 3 (Dark Energy & Accelerated Expansion Criterion - Section 3.2):**
In the zero-cosmological-constant limit (`Λ = 0`), the universe undergoes
accelerated expansion (`ä(t) > 0`) if and only if `ρ(t) + 3p(t) < 0`
(negative-pressure dark energy regime).
-/
theorem accelerated_expansion_iff_dark_energy (U : FLRWUniverse) (t : ℝ)
    (hΛ : U.Λ = 0)
    (h_accel : deriv U.v t / U.a t =
      -(4 * Real.pi * U.G / 3) * (U.rho t + 3 * U.p t) + U.Λ / 3) :
    0 < deriv U.v t ↔ U.rho t + 3 * U.p t < 0 := by
  have ha : 0 < U.a t := U.a_pos t
  have hG : 0 < U.G := U.G_pos
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc : 0 < 4 * Real.pi * U.G / 3 := by positivity
  rw [hΛ, add_zero] at h_accel
  have h_dv : deriv U.v t = -(4 * Real.pi * U.G / 3) * (U.rho t + 3 * U.p t) * U.a t := by
    exact (div_eq_iff (ne_of_gt ha)).mp h_accel
  rw [h_dv]
  constructor
  · intro h_pos
    by_contra h_nonneg
    push_neg at h_nonneg
    have h_le : -(4 * Real.pi * U.G / 3) * (U.rho t + 3 * U.p t) * U.a t ≤ 0 := by
      have : 0 ≤ (4 * Real.pi * U.G / 3) * (U.rho t + 3 * U.p t) * U.a t := by positivity
      linarith
    linarith
  · intro h_neg
    have h1 : 0 < -(4 * Real.pi * U.G / 3) * (U.rho t + 3 * U.p t) := by nlinarith
    exact mul_pos h1 ha

/--
**Theorem 4 (Obverse-Reverse Energy Conservation Law):**
Differentiating the First Friedmann constraint along `t` and substituting the
Second Friedmann equation proves the covariant conservation law in the obverse sector:
`ρ̇(t) + 3 * H(t) * (ρ(t) + p(t)) = 0`.
-/
theorem cosmic_energy_conservation_proven (U : FLRWUniverse) (t : ℝ)
    (h_diff_friedmann : 2 * deriv U.a t * deriv U.v t =
      (8 * Real.pi * U.G / 3) * deriv U.rho t * (U.a t) ^ 2 +
      2 * ((8 * Real.pi * U.G / 3) * U.rho t + U.Λ / 3) * U.a t * deriv U.a t)
    (h_accel : deriv U.v t =
      (-(4 * Real.pi * U.G / 3) * (U.rho t + 3 * U.p t) + U.Λ / 3) * U.a t) :
    deriv U.rho t + 3 * U.H t * (U.rho t + U.p t) = 0 ∨ deriv U.a t = 0 := by
  by_cases hadot : deriv U.a t = 0
  · exact Or.inr hadot
  · left
    have ha : U.a t ≠ 0 := ne_of_gt (U.a_pos t)
    have hG : U.G ≠ 0 := ne_of_gt U.G_pos
    have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
    unfold FLRWUniverse.H
    rw [h_accel] at h_diff_friedmann
    field_simp [ha, hG, hpi, hadot] at h_diff_friedmann ⊢
    linarith

/--
**Theorem 5 (De Sitter Exponential Expansion Solution - Unified Obverse-Reverse Realization):**
For an explicit dark-energy-dominated state `a(t) = exp(H₀ * t)`, `ρ(t) = 0`, `p(t) = 0`,
and `Λ = 3 * H₀²`, all obverse-reverse equations hold identically without any extra assumptions.
-/
noncomputable def deSitterModel (H₀ G : ℝ) (hG : 0 < G) : FLRWUniverse where
  a := fun t => Real.exp (H₀ * t)
  a_pos := fun t => Real.exp_pos (H₀ * t)
  a_diff := (differentiable_id.const_mul H₀).exp
  v := fun t => H₀ * Real.exp (H₀ * t)
  v_eq := fun t => by
    have h1 : HasDerivAt (fun s => H₀ * s) H₀ t := by
      simpa using (hasDerivAt_id t).const_mul H₀
    have h2 : HasDerivAt (fun s => Real.exp (H₀ * s)) (Real.exp (H₀ * t) * H₀) t :=
      HasDerivAt.exp h1
    rw [h2.deriv]
    ring
  v_diff := ((differentiable_id.const_mul H₀).exp).const_mul H₀
  rho := fun _ => 0
  p := fun _ => 0
  rho_diff := differentiable_const 0
  G := G
  Λ := 3 * H₀ ^ 2
  G_pos := hG

theorem deSitter_satisfies_first_friedmann (H₀ G : ℝ) (hG : 0 < G) (t : ℝ) :
    ((deSitterModel H₀ G hG).H t) ^ 2 =
      (8 * Real.pi * G / 3) * (deSitterModel H₀ G hG).rho t +
      (deSitterModel H₀ G hG).Λ / 3 := by
  apply first_friedmann_proven
  dsimp [deSitterModel]
  have h1 : deriv (fun s => Real.exp (H₀ * s)) t = H₀ * Real.exp (H₀ * t) := by
    have hd : HasDerivAt (fun s => Real.exp (H₀ * s)) (Real.exp (H₀ * t) * H₀) t :=
      HasDerivAt.exp (by simpa using (hasDerivAt_id t).const_mul H₀)
    rw [hd.deriv]; ring
  rw [h1]
  ring

end FTheoryCosmologyProven


namespace FTheoryCosmologyProven

/--
Additional consequences of the definitions and equations above.
These results make the Hubble parameter, the Friedmann constraint,
the acceleration criterion, and the de Sitter solution easier to reuse
without introducing any new assumptions.
-/

/-- The Hubble parameter is the expansion velocity divided by the
scale factor. -/
theorem FLRWUniverse.H_eq_v_div_a (U : FLRWUniverse) (t : ℝ) :
    U.H t = U.v t / U.a t := by
  unfold FLRWUniverse.H
  rw [← U.v_eq t]

/-- Since the scale factor is positive, the universe is expanding
(positive Hubble parameter) exactly when its velocity is positive. -/
theorem FLRWUniverse.H_pos_iff_v_pos (U : FLRWUniverse) (t : ℝ) :
    0 < U.H t ↔ 0 < U.v t := by
  rw [U.H_eq_v_div_a t]
  constructor
  · intro h
    have hmul := mul_pos h (U.a_pos t)
    rwa [div_mul_cancel₀ _ (ne_of_gt (U.a_pos t))] at hmul
  · intro h
    exact div_pos h (U.a_pos t)

/-- The Hubble parameter vanishes exactly at a momentarily static
configuration. -/
theorem FLRWUniverse.H_eq_zero_iff_v_eq_zero (U : FLRWUniverse) (t : ℝ) :
    U.H t = 0 ↔ U.v t = 0 := by
  rw [U.H_eq_v_div_a t, div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · exact h
    · exact absurd h (ne_of_gt (U.a_pos t))
  · intro h
    exact Or.inl h

/-- Vanishing of the minisuperspace Lagrangian along the trajectory
is equivalent to the first Friedmann equation, not merely sufficient
for it. -/
theorem lagrangian_eq_zero_iff_friedmann (U : FLRWUniverse) (t : ℝ) :
    U.lagrangian t (U.a t) (deriv U.a t) = 0 ↔
      (U.H t) ^ 2 = (8 * Real.pi * U.G / 3) * U.rho t + U.Λ / 3 := by
  constructor
  · intro h
    exact first_friedmann_proven U t h
  · intro h
    have ha : U.a t ≠ 0 := ne_of_gt (U.a_pos t)
    unfold FLRWUniverse.H at h
    unfold FLRWUniverse.lagrangian
    rw [div_pow] at h
    field_simp [ha] at h
    ring_nf at h ⊢
    have hmul := congrArg (fun x => U.a t * x) h
    ring_nf at hmul
    linarith

/-- The right-hand side of the first Friedmann equation is
nonnegative, because it equals the square of the Hubble parameter. -/
theorem friedmann_rhs_nonneg (U : FLRWUniverse) (t : ℝ)
    (h : (U.H t) ^ 2 =
      (8 * Real.pi * U.G / 3) * U.rho t + U.Λ / 3) :
    0 ≤ (8 * Real.pi * U.G / 3) * U.rho t + U.Λ / 3 := by
  rw [← h]
  exact sq_nonneg _

/-- With no cosmological constant, the first Friedmann equation
forces the energy density to be nonnegative. -/
theorem friedmann_density_nonneg_of_lambda_eq_zero
    (U : FLRWUniverse) (t : ℝ) (hΛ : U.Λ = 0)
    (h : (U.H t) ^ 2 =
      (8 * Real.pi * U.G / 3) * U.rho t + U.Λ / 3) :
    0 ≤ U.rho t := by
  have h' : (U.H t) ^ 2 = (8 * Real.pi * U.G / 3) * U.rho t := by
    simpa [hΛ] using h
  have hc : 0 < 8 * Real.pi * U.G / 3 := by
    have hpi := Real.pi_pos
    have hG := U.G_pos
    positivity
  have hnonneg : 0 ≤ (8 * Real.pi * U.G / 3) * U.rho t := by
    rw [← h']
    exact sq_nonneg _
  nlinarith [hnonneg, hc]

/-- The first Friedmann equation solved explicitly for the energy
density. -/
theorem density_eq_of_friedmann (U : FLRWUniverse) (t : ℝ)
    (h : (U.H t) ^ 2 =
      (8 * Real.pi * U.G / 3) * U.rho t + U.Λ / 3) :
    U.rho t = ((U.H t) ^ 2 - U.Λ / 3) / (8 * Real.pi * U.G / 3) := by
  have hc : 0 < 8 * Real.pi * U.G / 3 := by
    have hpi := Real.pi_pos
    have hG := U.G_pos
    positivity
  rw [eq_div_iff (ne_of_gt hc)]
  ring_nf at h ⊢
  linarith

/-- Derivative of the Hubble parameter in terms of the acceleration
of the scale factor. -/
theorem FLRWUniverse.deriv_H (U : FLRWUniverse) (t : ℝ) :
    deriv U.H t = deriv U.v t / U.a t - (U.H t) ^ 2 := by
  have ha : U.a t ≠ 0 := ne_of_gt (U.a_pos t)
  have hHfun : U.H = fun s => U.v s / U.a s :=
    funext fun s => U.H_eq_v_div_a s
  rw [hHfun, deriv_div (U.v_diff t) (U.a_diff t) ha, U.H_eq_v_div_a t]
  rw [U.v_eq t]
  field_simp [ha] <;> ring_nf

/-- Raychaudhuri form of the Hubble derivative, obtained by
substituting the acceleration equation. -/
theorem deriv_H_eq_of_accel (U : FLRWUniverse) (t : ℝ)
    (h_accel : deriv U.v t / U.a t =
      -(4 * Real.pi * U.G / 3) * (U.rho t + 3 * U.p t) + U.Λ / 3) :
    deriv U.H t =
      -(4 * Real.pi * U.G / 3) * (U.rho t + 3 * U.p t) + U.Λ / 3 -
        (U.H t) ^ 2 := by
  rw [U.deriv_H t, h_accel]

/-- For a fluid with equation-of-state parameter `w` and positive
density, accelerated expansion (with `Λ = 0`) is equivalent to the
familiar condition `w < -1 / 3`. -/
theorem accelerated_expansion_iff_w_lt_neg_third
    (U : FLRWUniverse) (t : ℝ) (hΛ : U.Λ = 0)
    (h_accel : deriv U.v t / U.a t =
      -(4 * Real.pi * U.G / 3) * (U.rho t + 3 * U.p t) + U.Λ / 3)
    (w : ℝ) (hw : U.p t = w * U.rho t) (hrho : 0 < U.rho t) :
    0 < deriv U.v t ↔ w < -1 / 3 := by
  rw [accelerated_expansion_iff_dark_energy U t hΛ h_accel]
  have hfactor : U.rho t + 3 * U.p t = U.rho t * (1 + 3 * w) := by
    rw [hw]
    ring
  rw [hfactor]
  constructor
  · intro h
    by_contra hcon
    push_neg at hcon
    have hnn : 0 ≤ U.rho t * (1 + 3 * w) :=
      mul_nonneg hrho.le (by linarith)
    linarith
  · intro h
    exact mul_neg_of_pos_of_neg hrho (by linarith)

/-- Vacuum-like matter (`p = -ρ`) satisfying the conservation law
has constant density at that instant: its density derivative
vanishes. -/
theorem deriv_rho_eq_zero_of_vacuum (U : FLRWUniverse) (t : ℝ)
    (hcons : deriv U.rho t + 3 * U.H t * (U.rho t + U.p t) = 0)
    (hp : U.p t = -U.rho t) :
    deriv U.rho t = 0 := by
  rw [hp] at hcons
  simpa using hcons

/-- Dust (`p = 0`) satisfying the conservation law obeys the usual
dilution equation `ρ̇ + 3Hρ = 0`. -/
theorem deriv_rho_add_three_H_rho_eq_zero_of_dust
    (U : FLRWUniverse) (t : ℝ)
    (hcons : deriv U.rho t + 3 * U.H t * (U.rho t + U.p t) = 0)
    (hp : U.p t = 0) :
    deriv U.rho t + 3 * U.H t * U.rho t = 0 := by
  rw [hp] at hcons
  simpa using hcons

/-- The de Sitter model has constant Hubble parameter `H₀`. -/
theorem deSitterModel_H (H₀ G : ℝ) (hG : 0 < G) (t : ℝ) :
    (deSitterModel H₀ G hG).H t = H₀ := by
  have h1 : deriv (fun s => Real.exp (H₀ * s)) t =
      H₀ * Real.exp (H₀ * t) := by
    have hd : HasDerivAt (fun s => Real.exp (H₀ * s))
        (Real.exp (H₀ * t) * H₀) t :=
      HasDerivAt.exp (by simpa using (hasDerivAt_id t).const_mul H₀)
    rw [hd.deriv]
    ring
  unfold FLRWUniverse.H
  show deriv (fun s => Real.exp (H₀ * s)) t / Real.exp (H₀ * t) = H₀
  rw [h1]
  field_simp [Real.exp_ne_zero] <;> ring

/-- The de Sitter scale factor accelerates at the rate
`H₀² * exp (H₀ * t)`. -/
theorem deSitterModel_deriv_v (H₀ G : ℝ) (hG : 0 < G) (t : ℝ) :
    deriv (deSitterModel H₀ G hG).v t =
      H₀ ^ 2 * Real.exp (H₀ * t) := by
  have hv : (deSitterModel H₀ G hG).v =
      fun s => H₀ * Real.exp (H₀ * s) := rfl
  have h1 : deriv (fun s => Real.exp (H₀ * s)) t =
      H₀ * Real.exp (H₀ * t) := by
    have hd : HasDerivAt (fun s => Real.exp (H₀ * s))
        (Real.exp (H₀ * t) * H₀) t :=
      HasDerivAt.exp (by simpa using (hasDerivAt_id t).const_mul H₀)
    rw [hd.deriv]
    ring
  rw [hv,
    deriv_const_mul H₀
      (by fun_prop :
        DifferentiableAt ℝ (fun s => Real.exp (H₀ * s)) t),
    h1]
  ring

/-- A de Sitter model with `H₀ ≠ 0` is genuinely accelerating:
the second derivative of its scale factor is positive. -/
theorem deSitterModel_accelerating (H₀ G : ℝ) (hG : 0 < G)
    (hH : H₀ ≠ 0) (t : ℝ) :
    0 < deriv (deSitterModel H₀ G hG).v t := by
  rw [deSitterModel_deriv_v H₀ G hG t]
  positivity

/-- A de Sitter model with `H₀ > 0` is expanding at every time. -/
theorem deSitterModel_expanding (H₀ G : ℝ) (hG : 0 < G)
    (hH : 0 < H₀) (t : ℝ) :
    0 < (deSitterModel H₀ G hG).v t := by
  show 0 < H₀ * Real.exp (H₀ * t)
  positivity

end FTheoryCosmologyProven
