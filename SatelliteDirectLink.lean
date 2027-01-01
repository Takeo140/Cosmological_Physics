/-
  Direct Satellite-to-Smartphone Link (`SatPhoneLink`)

  Lean 4 core only (no Mathlib dependency). Zero `sorry`.
  Formalizes a Direct-to-Cell (D2D / NTN) satellite-smartphone link using
  exact integer link-budget math, 5-bit health/gate masks (`BitVec 5`),
  byte-XOR packet integrity checking (`BitVec 32` → `BitVec 8`), and a
  verified connection/handover state machine (`BitVec 2`).
-/

namespace SatPhoneLink

/-! ## Helpers & Bitmasks -/

def absInt (z : Int) : Int :=
  if 0 ≤ z then z else -z

abbrev LinkMask := BitVec 5

def bitVisible    : LinkMask := 0b00001#5  -- Elevation ≥ minElevDeg
def bitDopplerOK  : LinkMask := 0b00010#5  -- |dopplerHz| ≤ maxDopplerHz
def bitLinkBudget : LinkMask := 0b00100#5  -- (rxPower - noiseFloor) ≥ minSnrDb
def bitAuthOK     : LinkMask := 0b01000#5  -- Valid session authentication
def bitConnected  : LinkMask := 0b10000#5  -- Link actively connected

def readyMask : LinkMask :=
  bitVisible ||| bitDopplerOK ||| bitLinkBudget ||| bitAuthOK

def hasAllBits5 (flags mask : LinkMask) : Bool :=
  (flags &&& mask) == mask

abbrev LinkPhase2 := BitVec 2

def phaseIdle      : LinkPhase2 := 0b00#2
def phaseAcquiring : LinkPhase2 := 0b01#2
def phaseConnected : LinkPhase2 := 0b10#2
def phaseHandover  : LinkPhase2 := 0b11#2

/-! ## RF / Orbital Link Conditions (Exact Integer Units) -/

structure LinkMetrics where
  elevDeg      : Int   -- Satellite elevation above horizon (degrees)
  minElevDeg   : Int   -- Minimum usable elevation (degrees)
  dopplerHz    : Int   -- Carrier Doppler shift (Hz)
  maxDopplerHz : Int   -- Receiver compensation limit (Hz)
  rxPowerDbm   : Int   -- Received power at phone antenna (dBm, scaled)
  noiseFloorDbm: Int   -- Thermal + interference noise floor (dBm, scaled)
  minSnrDb     : Int   -- Required minimum SNR margin (dB, scaled)
  authValid    : Bool  -- Mutual authentication verified
  deriving Repr, DecidableEq, Inhabited

def isVisible (m : LinkMetrics) : Bool :=
  decide (m.minElevDeg ≤ m.elevDeg)

def isDopplerOK (m : LinkMetrics) : Bool :=
  decide (absInt m.dopplerHz ≤ m.maxDopplerHz)

def isBudgetOK (m : LinkMetrics) : Bool :=
  decide (m.minSnrDb ≤ m.rxPowerDbm - m.noiseFloorDbm)

/-- Compute the 4 precondition bits from live RF/orbital metrics. -/
def evaluatePreconditions (m : LinkMetrics) : LinkMask :=
  (if isVisible m    then bitVisible    else 0#5) |||
  (if isDopplerOK m  then bitDopplerOK  else 0#5) |||
  (if isBudgetOK m   then bitLinkBudget else 0#5) |||
  (if m.authValid    then bitAuthOK     else 0#5)

def linkReady (m : LinkMetrics) : Bool :=
  hasAllBits5 (evaluatePreconditions m) readyMask

/-! ## Packet Framing & Parity Integrity -/

structure Packet where
  seq     : Nat
  srcId   : BitVec 16
  dstId   : BitVec 16
  payload : BitVec 32
  parity  : BitVec 8
  deriving Repr, DecidableEq, Inhabited

/-- 4-byte XOR fold parity over a 32-bit payload. -/
def computeParity (payload : BitVec 32) : BitVec 8 :=
  let b0 : BitVec 8 := payload.truncate 8
  let b1 : BitVec 8 := (payload >>> 8).truncate 8
  let b2 : BitVec 8 := (payload >>> 16).truncate 8
  let b3 : BitVec 8 := (payload >>> 24).truncate 8
  b0 ^^^ b1 ^^^ b2 ^^^ b3

def encodePacket (seq : Nat) (src dst : BitVec 16) (payload : BitVec 32) : Packet :=
  { seq := seq, srcId := src, dstId := dst, payload := payload, parity := computeParity payload }

def verifyPacket (pkt : Packet) : Bool :=
  computeParity pkt.payload == pkt.parity

/-! ## Direct-Link Connection & Handover State Machine -/

structure LinkState where
  satId    : BitVec 16
  phoneId  : BitVec 16
  phase    : LinkPhase2
  metrics  : LinkMetrics
  seqCount : Nat
  deriving Repr, DecidableEq, Inhabited

/-- Current 5-bit status mask including connection bit. -/
def statusMask (st : LinkState) : LinkMask :=
  evaluatePreconditions st.metrics |||
  (if st.phase == phaseConnected then bitConnected else 0#5)

/-- Step 1: Begin acquisition from idle when RF preconditions are visible & in Doppler range. -/
def attemptAcquire (st : LinkState) : LinkState :=
  if st.phase == phaseIdle && isVisible st.metrics && isDopplerOK st.metrics then
    { st with phase := phaseAcquiring }
  else
    st

/-- Step 2: Complete connection only when all 4 gates (`readyMask`) pass. -/
def completeConnect (st : LinkState) : LinkState :=
  if (st.phase == phaseAcquiring || st.phase == phaseHandover) && linkReady st.metrics then
    { st with phase := phaseConnected }
  else
    st

/-- Initiate seamless handover to a next satellite while preserving `seqCount`. -/
def triggerHandover (st : LinkState) (nextSatId : BitVec 16) (nextMetrics : LinkMetrics) : LinkState :=
  if st.phase == phaseConnected && linkReady nextMetrics then
    { st with
      satId   := nextSatId
      phase   := phaseHandover
      metrics := nextMetrics }
  else
    st

/-- Send a verified packet over an active connection, incrementing `seqCount`. -/
def sendPacket (st : LinkState) (payload : BitVec 32) : Option (Packet × LinkState) :=
  if st.phase == phaseConnected && linkReady st.metrics then
    let pkt := encodePacket st.seqCount st.phoneId st.satId payload
    some (pkt, { st with seqCount := st.seqCount + 1 })
  else
    none

/-- Full acquisition-to-connection pipeline. -/
def connectDirect (st : LinkState) : LinkState :=
  completeConnect (attemptAcquire st)

/-! ## Core Verification Theorems (Zero `sorry`) -/

/-- Any freshly encoded packet passes parity verification. -/
theorem encode_verify_sound (seq : Nat) (src dst : BitVec 16) (payload : BitVec 32) :
    verifyPacket (encodePacket seq src dst payload) = true := by
  unfold verifyPacket encodePacket
  simp

/-- Flipping any non-zero error mask in the lowest byte of `payload`
    is guaranteed to be detected by `verifyPacket`. -/
theorem low_byte_error_detected (payload : BitVec 32) (err : BitVec 8) (herr : err ≠ 0#8) :
    verifyPacket { seq := 0, srcId := 0#16, dstId := 0#16
                   payload := payload ^^^ err.zeroExtend 32
                   parity := computeParity payload } = false := by
  unfold verifyPacket computeParity
  bv_decide

/-- Entering `phaseConnected` via `completeConnect` requires all 4 gates. -/
theorem connect_requires_all_gates (st : LinkState)
    (hwas : st.phase ≠ phaseConnected)
    (hnow : (completeConnect st).phase = phaseConnected) :
    isVisible st.metrics = true ∧
    isDopplerOK st.metrics = true ∧
    isBudgetOK st.metrics = true ∧
    st.metrics.authValid = true := by
  unfold completeConnect at hnow
  by_cases h : ((st.phase == phaseAcquiring || st.phase == phaseHandover) &&
                linkReady st.metrics) = true
  · simp only [Bool.and_eq_true] at h
    have hready : linkReady st.metrics = true := h.2
    unfold linkReady hasAllBits5 evaluatePreconditions readyMask
      bitVisible bitDopplerOK bitLinkBudget bitAuthOK at hready
    cases hv : isVisible st.metrics <;>
    cases hd : isDopplerOK st.metrics <;>
    cases hb : isBudgetOK st.metrics <;>
    cases ha : st.metrics.authValid <;>
    simp [hv, hd, hb, ha] at hready ⊢
  · simp only [h, Bool.false_eq_true, ↓reduceIte] at hnow
    exact absurd hnow hwas

/-- Without mutual authentication, `completeConnect` never connects a non-connected link. -/
theorem no_connect_without_auth (st : LinkState)
    (hwas : st.phase ≠ phaseConnected)
    (hnoauth : st.metrics.authValid = false) :
    (completeConnect st).phase ≠ phaseConnected := by
  intro hnow
  have ⟨_, _, _, ha⟩ := connect_requires_all_gates st hwas hnow
  rw [hnoauth] at ha
  exact Bool.noConfusion ha

/-- Below minimum elevation, `completeConnect` never connects a non-connected link. -/
theorem no_connect_low_elevation (st : LinkState)
    (hwas : st.phase ≠ phaseConnected)
    (hlow : st.metrics.elevDeg < st.metrics.minElevDeg) :
    (completeConnect st).phase ≠ phaseConnected := by
  intro hnow
  have ⟨hv, _, _, _⟩ := connect_requires_all_gates st hwas hnow
  simp only [isVisible, decide_eq_true_eq] at hv
  omega

/-- Handover strictly preserves the active packet sequence counter. -/
theorem handover_preserves_seq (st : LinkState) (nextSat : BitVec 16) (nextM : LinkMetrics) :
    (triggerHandover st nextSat nextM).seqCount = st.seqCount := by
  unfold triggerHandover
  split <;> rfl

/-- `sendPacket` emits a valid packet and increments `seqCount` by exactly 1. -/
theorem sendPacket_sound (st : LinkState) (payload : BitVec 32)
    (pkt : Packet) (st' : LinkState)
    (h : sendPacket st payload = some (pkt, st')) :
    verifyPacket pkt = true ∧ st'.seqCount = st.seqCount + 1 := by
  unfold sendPacket at h
  by_cases hc : (st.phase == phaseConnected && linkReady st.metrics) = true
  · simp only [hc, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨hpkt, hst⟩ := h
    subst hpkt
    subst hst
    exact ⟨encode_verify_sound .., rfl⟩
  · simp [hc] at h

/-! ## Concrete Verified Examples -/

def goodMetrics : LinkMetrics :=
  { elevDeg       := 42
    minElevDeg    := 15
    dopplerHz     := 12000
    maxDopplerHz  := 40000
    rxPowerDbm    := -110
    noiseFloorDbm := -120
    minSnrDb      := 5
    authValid     := true }

def lowElevMetrics : LinkMetrics :=
  { goodMetrics with elevDeg := 8 }

def sampleSatLink : LinkState :=
  { satId    := 0x1001#16
    phoneId  := 0xBEEF#16
    phase    := phaseIdle
    metrics  := goodMetrics
    seqCount := 0 }

def sampleBlockedLink : LinkState :=
  { sampleSatLink with metrics := lowElevMetrics }

theorem sample_good_pass_connects :
    (connectDirect sampleSatLink).phase = phaseConnected := by
  decide

theorem sample_low_elevation_blocked :
    (connectDirect sampleBlockedLink).phase = phaseIdle := by
  decide

theorem sample_handover_reconnects :
    let connected := connectDirect sampleSatLink
    let ho := triggerHandover connected 0x1002#16 goodMetrics
    (completeConnect ho).phase = phaseConnected ∧
    (completeConnect ho).satId = 0x1002#16 := by
  decide

theorem sample_packet_verified :
    verifyPacket (encodePacket 0 0xBEEF#16 0x1001#16 0xDEADBEEF#32) = true := by
  decide

end SatPhoneLink
