/-
  F-Theory Cosmological Physics — Digital Twin Version (`FTheoryTwin`)

  Lean 4 core only (no Mathlib dependency). Zero `sorry`.
  Pairs a physical cosmological snapshot (`PhysCosmoSnapshot`) with a
  synchronized virtual twin (`FTheoryTwin`) over finite sites `Fin n`,
  exact integers `Int`, `Bool`, and a 5-bit compliance mask `BitVec 5`.

  Key guarantees:
    1. Exact telemetry resynchronization (`syncFromPhysical_zero_rho_err`,
       `syncFromPhysical_zero_p_err`, `syncFromPhysical_is_synced`)
    2. Non-destructive shadow "what-if" simulation (`simulateWhatIf_preserves_phys`)
    3. Robust energy-condition transfer from twin margin to physical state:
       WEC, NEC, DEC, and SEC (`twin_wec_transfers_to_phys`,
       `twin_nec_transfers_to_phys`, `twin_dec_transfers_to_phys`,
       `twin_sec_transfers_to_phys`)
    4. Barotropic equation-of-state residual bound on the physical system
       (`twin_barotropic_residual_bound`)
-/

namespace FTheoryTwin

/-! ## Core Primitives & 5-Bit Compliance Mask -/

def absInt (z : Int) : Int :=
  if 0 ≤ z then z else -z

def allSites {n : Nat} (pred : Fin n → Bool) : Bool :=
  (List.finRange n).all pred

abbrev TwinCosmoMask := BitVec 5

def bitSynced     : TwinCosmoMask := 0b00001#5  -- ρ and p within tolerance
def bitWEC        : TwinCosmoMask := 0b00010#5  -- ∀ x, 0 ≤ twin.ρ x
def bitNEC        : TwinCosmoMask := 0b00100#5  -- ∀ x, 0 ≤ twin.ρ x + twin.p x
def bitDEC        : TwinCosmoMask := 0b01000#5  -- ∀ x, |twin.p x| ≤ twin.ρ x
def bitConsistent : TwinCosmoMask := 0b10000#5  -- law(twin.ρ) = true
def healthyMask   : TwinCosmoMask := bitSynced ||| bitWEC ||| bitNEC ||| bitDEC ||| bitConsistent

/-! ## Physical Snapshot & Virtual F-Theory Twin -/

/-- Telemetry snapshot of physical density and pressure fields at discrete tick `tick`. -/
structure PhysCosmoSnapshot (n : Nat) where
  tick : Nat
  ρ    : Fin n → Int
  p    : Fin n → Int

/-- Virtual F-Theory twin paired with a physical snapshot. -/
structure FTheoryTwin (n : Nat) where
  phys     : PhysCosmoSnapshot n
  twinTick : Nat
  ρ        : Fin n → Int
  p        : Fin n → Int
  law      : (Fin n → Int) → Bool
  tolRho   : Int
  tolP     : Int
  hTolRho  : 0 ≤ tolRho
  hTolP    : 0 ≤ tolP

def rhoErr {n : Nat} (ft : FTheoryTwin n) (x : Fin n) : Int :=
  absInt (ft.phys.ρ x - ft.ρ x)

def pErr {n : Nat} (ft : FTheoryTwin n) (x : Fin n) : Int :=
  absInt (ft.phys.p x - ft.p x)

/-- Twin is synchronized with the physical snapshot within `(tolRho, tolP)`. -/
def IsSynced {n : Nat} (ft : FTheoryTwin n) : Prop :=
  ∀ x : Fin n, rhoErr ft x ≤ ft.tolRho ∧ pErr ft x ≤ ft.tolP

def isSyncedBool {n : Nat} (ft : FTheoryTwin n) : Bool :=
  allSites (fun x => decide (rhoErr ft x ≤ ft.tolRho ∧ pErr ft x ≤ ft.tolP))

/-- Drift alarm: true when density or pressure exceeds tolerance at any site. -/
def hasDrift {n : Nat} (ft : FTheoryTwin n) : Bool :=
  !isSyncedBool ft

/-- Twin-side energy conditions. -/
def twinWEC {n : Nat} (ft : FTheoryTwin n) : Bool :=
  allSites (fun x => decide (0 ≤ ft.ρ x))

def twinNEC {n : Nat} (ft : FTheoryTwin n) : Bool :=
  allSites (fun x => decide (0 ≤ ft.ρ x + ft.p x))

def twinDEC {n : Nat} (ft : FTheoryTwin n) : Bool :=
  allSites (fun x => decide (ft.p x ≤ ft.ρ x ∧ -ft.p x ≤ ft.ρ x))

def twinSEC {n : Nat} (ft : FTheoryTwin n) : Bool :=
  allSites (fun x => decide (0 ≤ ft.ρ x + 3 * ft.p x))

/-- Resynchronize the virtual twin from the latest physical telemetry snapshot. -/
def syncFromPhysical {n : Nat} (ft : FTheoryTwin n) : FTheoryTwin n :=
  { ft with
    twinTick := ft.phys.tick
    ρ        := ft.phys.ρ
    p        := ft.phys.p }

/-- Non-destructive shadow "what-if" simulation: updates only the twin fields. -/
def simulateWhatIf {n : Nat} (ft : FTheoryTwin n)
    (candRho candP : Fin n → Int) : FTheoryTwin n :=
  { ft with ρ := candRho, p := candP }

/-- Compute the 5-bit compliance status mask for the F-Theory twin. -/
def evaluateCosmoTwin {n : Nat} (ft : FTheoryTwin n) : TwinCosmoMask :=
  (if isSyncedBool ft then bitSynced     else 0#5) |||
  (if twinWEC ft      then bitWEC        else 0#5) |||
  (if twinNEC ft      then bitNEC        else 0#5) |||
  (if twinDEC ft      then bitDEC        else 0#5) |||
  (if ft.law ft.ρ     then bitConsistent else 0#5)

/-! ## Core Theorems (Lean 4 Core Only, Zero `sorry`) -/

lemma absInt_self_zero (z : Int) : absInt (z - z) = 0 := by
  simp [absInt]

lemma absInt_bounds (z : Int) : -absInt z ≤ z ∧ z ≤ absInt z := by
  unfold absInt
  split <;> omega

lemma absInt_add_le (a b : Int) : absInt (a + b) ≤ absInt a + absInt b := by
  unfold absInt
  split <;> split <;> split <;> omega

lemma absInt_mul_nonneg_left {c : Int} (hc : 0 ≤ c) (z : Int) :
    absInt (c * z) = c * absInt z := by
  unfold absInt
  by_cases hz : 0 ≤ z
  · have hcz : 0 ≤ c * z := Int.mul_nonneg hc hz
    simp [hz, hcz]
  · simp only [hz, ↓reduceIte]
    have hzn : z ≤ 0 := by omega
    have hcz : c * z ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos hc hzn
    by_cases hcz0 : c * z = 0
    · simp [hcz0]
    · have hnot : ¬ (0 ≤ c * z) := by omega
      simp [hnot, Int.mul_neg]

theorem syncFromPhysical_zero_rho_err {n : Nat} (ft : FTheoryTwin n) (x : Fin n) :
    rhoErr (syncFromPhysical ft) x = 0 := by
  simp [rhoErr, syncFromPhysical, absInt_self_zero]

theorem syncFromPhysical_zero_p_err {n : Nat} (ft : FTheoryTwin n) (x : Fin n) :
    pErr (syncFromPhysical ft) x = 0 := by
  simp [pErr, syncFromPhysical, absInt_self_zero]

theorem syncFromPhysical_is_synced {n : Nat} (ft : FTheoryTwin n) :
    IsSynced (syncFromPhysical ft) := by
  intro x
  rw [syncFromPhysical_zero_rho_err, syncFromPhysical_zero_p_err]
  exact ⟨ft.hTolRho, ft.hTolP⟩

theorem simulateWhatIf_preserves_phys {n : Nat} (ft : FTheoryTwin n)
    (candRho candP : Fin n → Int) :
    (simulateWhatIf ft candRho candP).phys = ft.phys := rfl

/-- Robust WEC transfer: margin `tolRho ≤ twin.ρ x` guarantees `0 ≤ phys.ρ x`. -/
theorem twin_wec_transfers_to_phys {n : Nat} (ft : FTheoryTwin n)
    (hsync : IsSynced ft) (x : Fin n) (hmargin : ft.tolRho ≤ ft.ρ x) :
    0 ≤ ft.phys.ρ x := by
  have er := absInt_bounds (ft.phys.ρ x - ft.ρ x)
  have sr : rhoErr ft x ≤ ft.tolRho := (hsync x).1
  unfold rhoErr at sr
  omega

/-- Robust NEC transfer: margin `tolRho + tolP ≤ twin.ρ x + twin.p x`
    guarantees `0 ≤ phys.ρ x + phys.p x`. -/
theorem twin_nec_transfers_to_phys {n : Nat} (ft : FTheoryTwin n)
    (hsync : IsSynced ft) (x : Fin n)
    (hmargin : ft.tolRho + ft.tolP ≤ ft.ρ x + ft.p x) :
    0 ≤ ft.phys.ρ x + ft.phys.p x := by
  have er := absInt_bounds (ft.phys.ρ x - ft.ρ x)
  have ep := absInt_bounds (ft.phys.p x - ft.p x)
  have sr : rhoErr ft x ≤ ft.tolRho := (hsync x).1
  have sp : pErr ft x ≤ ft.tolP := (hsync x).2
  unfold rhoErr pErr at sr sp
  omega

/-- Robust DEC transfer: twin DEC with `(tolRho, tolP)` margin guarantees physical DEC. -/
theorem twin_dec_transfers_to_phys {n : Nat} (ft : FTheoryTwin n)
    (hsync : IsSynced ft) (x : Fin n)
    (hpos : ft.p x + ft.tolP ≤ ft.ρ x - ft.tolRho)
    (hneg : -ft.p x + ft.tolP ≤ ft.ρ x - ft.tolRho) :
    ft.phys.p x ≤ ft.phys.ρ x ∧ -ft.phys.p x ≤ ft.phys.ρ x := by
  have er := absInt_bounds (ft.phys.ρ x - ft.ρ x)
  have ep := absInt_bounds (ft.phys.p x - ft.p x)
  have sr : rhoErr ft x ≤ ft.tolRho := (hsync x).1
  have sp : pErr ft x ≤ ft.tolP := (hsync x).2
  unfold rhoErr pErr at sr sp
  omega

/-- Robust SEC transfer: margin `tolRho + 3 * tolP ≤ twin.ρ x + 3 * twin.p x`
    guarantees `0 ≤ phys.ρ x + 3 * phys.p x`. -/
theorem twin_sec_transfers_to_phys {n : Nat} (ft : FTheoryTwin n)
    (hsync : IsSynced ft) (x : Fin n)
    (hmargin : ft.tolRho + 3 * ft.tolP ≤ ft.ρ x + 3 * ft.p x) :
    0 ≤ ft.phys.ρ x + 3 * ft.phys.p x := by
  have er := absInt_bounds (ft.phys.ρ x - ft.ρ x)
  have ep := absInt_bounds (ft.phys.p x - ft.p x)
  have sr : rhoErr ft x ≤ ft.tolRho := (hsync x).1
  have sp : pErr ft x ≤ ft.tolP := (hsync x).2
  unfold rhoErr pErr at sr sp
  omega

/-- Barotropic residual bound:
    if the twin obeys `wDen * twin.p x = wNum * twin.ρ x` (`wDen ≥ 0`)
    and is synced within `(tolRho, tolP)`, then the physical residual
    `|wDen * phys.p x - wNum * phys.ρ x|` is bounded by
    `wDen * tolP + |wNum| * tolRho`. -/
theorem twin_barotropic_residual_bound {n : Nat} (ft : FTheoryTwin n)
    (hsync : IsSynced ft) (x : Fin n) (wNum wDen : Int) (hwDen : 0 ≤ wDen)
    (hbaro : wDen * ft.p x = wNum * ft.ρ x) :
    absInt (wDen * ft.phys.p x - wNum * ft.phys.ρ x) ≤
      wDen * ft.tolP + absInt wNum * ft.tolRho := by
  have sr : rhoErr ft x ≤ ft.tolRho := (hsync x).1
  have sp : pErr ft x ≤ ft.tolP := (hsync x).2
  unfold rhoErr pErr at sr sp
  have hrewrite :
      wDen * ft.phys.p x - wNum * ft.phys.ρ x =
      wDen * (ft.phys.p x - ft.p x) + (-wNum) * (ft.phys.ρ x - ft.ρ x) := by
    rw [Int.mul_sub, Int.neg_mul, Int.mul_sub]
    omega
  rw [hrewrite]
  have htri := absInt_add_le
    (wDen * (ft.phys.p x - ft.p x))
    ((-wNum) * (ft.phys.ρ x - ft.ρ x))
  have hp_bound : absInt (wDen * (ft.phys.p x - ft.p x)) ≤ wDen * ft.tolP := by
    rw [absInt_mul_nonneg_left hwDen]
    exact Int.mul_le_mul_of_nonneg_left sp hwDen
  have hr_bound : absInt ((-wNum) * (ft.phys.ρ x - ft.ρ x)) ≤ absInt wNum * ft.tolRho := by
    have hneg_abs : absInt (-wNum) = absInt wNum := by
      unfold absInt
      by_cases h : wNum = 0
      · simp [h]
      · by_cases hpos : 0 ≤ wNum
        · have hn : ¬ (0 ≤ -wNum) := by omega
          simp [hpos, hn]
        · have hp : 0 ≤ -wNum := by omega
          simp [hpos, hp]
    have hmul : absInt ((-wNum) * (ft.phys.ρ x - ft.ρ x)) =
        absInt (-wNum) * absInt (ft.phys.ρ x - ft.ρ x) := by
      unfold absInt
      by_cases h1 : 0 ≤ -wNum
      · simp only [h1, ↓reduceIte]
        by_cases h2 : 0 ≤ ft.phys.ρ x - ft.ρ x
        · simp [h2, Int.mul_nonneg h1 h2]
        · simp only [h2, ↓reduceIte]
          have hle : (-wNum) * (ft.phys.ρ x - ft.ρ x) ≤ 0 :=
            Int.mul_nonpos_of_nonneg_of_nonpos h1 (by omega)
          by_cases hz : (-wNum) * (ft.phys.ρ x - ft.ρ x) = 0
          · simp [hz]
          · simp [show ¬ (0 ≤ (-wNum) * (ft.phys.ρ x - ft.ρ x)) by omega, Int.mul_neg]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : 0 ≤ ft.phys.ρ x - ft.ρ x
        · simp only [h2, ↓reduceIte]
          have hle : (-wNum) * (ft.phys.ρ x - ft.ρ x) ≤ 0 :=
            Int.mul_nonpos_of_nonpos_of_nonneg (by omega) h2
          by_cases hz : (-wNum) * (ft.phys.ρ x - ft.ρ x) = 0
          · simp [hz]
          · simp [show ¬ (0 ≤ (-wNum) * (ft.phys.ρ x - ft.ρ x)) by omega, Int.neg_mul]
        · simp only [h2, ↓reduceIte]
          have hnn : 0 ≤ (-wNum) * (ft.phys.ρ x - ft.ρ x) :=
            Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
          simp [hnn, Int.neg_mul_neg]
    rw [hmul, hneg_abs]
    exact Int.mul_le_mul_of_nonneg_left sr (by unfold absInt; split <;> omega)
  omega

/-! ## Concrete Verified Examples -/

def nonnegLaw (n : Nat) : (Fin n → Int) → Bool :=
  fun ρ => allSites (fun x => decide (0 ≤ ρ x))

def physSnap : PhysCosmoSnapshot 4 :=
  { tick := 5
    ρ    := fun _ => 30
    p    := fun _ => 10 }

def sampleRadiationTwin : FTheoryTwin 4 :=
  { phys     := physSnap
    twinTick := 5
    ρ        := fun _ => 29
    p        := fun _ => 9
    law      := nonnegLaw 4
    tolRho   := 2
    tolP     := 2
    hTolRho  := by decide
    hTolP    := by decide }

def driftedTwin : FTheoryTwin 4 :=
  { sampleRadiationTwin with
    ρ := fun _ => 20 }  -- error |30 - 20| = 10 > tolRho = 2

theorem sample_cosmo_twin_healthy :
    evaluateCosmoTwin sampleRadiationTwin = healthyMask := by
  decide

theorem drifted_cosmo_twin_triggers_alarm :
    hasDrift driftedTwin = true := by
  decide

theorem resynced_cosmo_twin_clears_drift :
    hasDrift (syncFromPhysical driftedTwin) = false := by
  decide

end FTheoryTwin
