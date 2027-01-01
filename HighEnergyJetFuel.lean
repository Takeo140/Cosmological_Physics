/-!
  HighEnergyJetFuel.lean
  高発熱量・高エネルギー密度 航空ジェット燃料の組成モデルと形式検証
  License: Apache 2.0
-/

import Mathlib.Data.List.Basic
import Mathlib.Data.Rat.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace HighEnergyJetFuel

inductive JetComponentKind : Type
  | IsoParaffin
  | NParaffin
  | CycloParaffin
  | ExoTHDCPD
  | AlkylAromatic
  deriving Repr, DecidableEq, BEq

structure JetComponent where
  kind         : JetComponentKind
  mass_frac    : ℚ
  lhv_mj_kg    : ℚ
  vol_mj_l     : ℚ
  freeze_c     : ℚ
  soot_index   : ℚ
  is_aromatic  : Bool
  deriving Repr, DecidableEq

structure JetFuelBlend where
  name       : String
  components : List JetComponent
  deriving Repr

def totalFraction (b : JetFuelBlend) : ℚ :=
  (b.components.map (·.mass_frac)).sum

def weightedLHV (b : JetFuelBlend) : ℚ :=
  (b.components.map (fun c => c.mass_frac * c.lhv_mj_kg)).sum

def weightedVolEnergy (b : JetFuelBlend) : ℚ :=
  (b.components.map (fun c => c.mass_frac * c.vol_mj_l)).sum

def weightedFreezePoint (b : JetFuelBlend) : ℚ :=
  (b.components.map (fun c => c.mass_frac * c.freeze_c)).sum

def weightedSoot (b : JetFuelBlend) : ℚ :=
  (b.components.map (fun c => c.mass_frac * c.soot_index)).sum

def aromaticFraction (b : JetFuelBlend) : ℚ :=
  (b.components.filter (·.is_aromatic) |>.map (·.mass_frac)).sum

def thrustEnergyScore (b : JetFuelBlend) : ℚ :=
  (weightedLHV b + weightedVolEnergy b) * (1 - (3 / 10 : ℚ) * weightedSoot b)

def IsValidBlend (b : JetFuelBlend) : Prop :=
  (∀ c ∈ b.components, 0 ≤ c.mass_frac) ∧ totalFraction b = 1

def IsHighMassEnergyJet (b : JetFuelBlend) : Prop :=
  IsValidBlend b ∧
  (435 / 10 : ℚ) ≤ weightedLHV b ∧
  weightedFreezePoint b ≤ -47 ∧
  aromaticFraction b ≤ (15 / 100 : ℚ)

def IsHighVolEnergyJet (b : JetFuelBlend) : Prop :=
  IsValidBlend b ∧
  38 ≤ weightedVolEnergy b ∧
  weightedFreezePoint b ≤ -60 ∧
  aromaticFraction b ≤ (5 / 100 : ℚ)

def max_mass_energy_jet : JetFuelBlend :=
  { name := "MaxMassEnergy_Jet_Model"
    components :=
      [ { kind := .IsoParaffin,   mass_frac := 60/100, lhv_mj_kg := 443/10, vol_mj_l := 337/10,
          freeze_c := -58, soot_index := 8/100,  is_aromatic := false }
      , { kind := .NParaffin,     mass_frac := 15/100, lhv_mj_kg := 448/10, vol_mj_l := 335/10,
          freeze_c := -18, soot_index := 7/100,  is_aromatic := false }
      , { kind := .CycloParaffin, mass_frac := 20/100, lhv_mj_kg := 434/10, vol_mj_l := 356/10,
          freeze_c := -60, soot_index := 15/100, is_aromatic := false }
      , { kind := .AlkylAromatic, mass_frac := 5/100,  lhv_mj_kg := 412/10, vol_mj_l := 362/10,
          freeze_c := -55, soot_index := 50/100, is_aromatic := true } ] }

def max_vol_energy_jet : JetFuelBlend :=
  { name := "MaxVolEnergy_JP10_Model"
    components :=
      [ { kind := .ExoTHDCPD,     mass_frac := 85/100, lhv_mj_kg := 421/10, vol_mj_l := 396/10,
          freeze_c := -79, soot_index := 18/100, is_aromatic := false }
      , { kind := .CycloParaffin, mass_frac := 15/100, lhv_mj_kg := 434/10, vol_mj_l := 356/10,
          freeze_c := -60, soot_index := 15/100, is_aromatic := false } ] }

theorem max_mass_total_eq_one : totalFraction max_mass_energy_jet = 1 := by
  norm_num [totalFraction, max_mass_energy_jet]

theorem max_vol_total_eq_one : totalFraction max_vol_energy_jet = 1 := by
  norm_num [totalFraction, max_vol_energy_jet]

theorem max_mass_energy_jet_meets_spec : IsHighMassEnergyJet max_mass_energy_jet := by
  refine ⟨⟨?_, max_mass_total_eq_one⟩, ?_, ?_, ?_⟩
  · intro c hc
    simp only [max_mass_energy_jet, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> norm_num
  · norm_num [weightedLHV, max_mass_energy_jet]
  · norm_num [weightedFreezePoint, max_mass_energy_jet]
  · norm_num [aromaticFraction, max_mass_energy_jet]

theorem max_vol_energy_jet_meets_spec : IsHighVolEnergyJet max_vol_energy_jet := by
  refine ⟨⟨?_, max_vol_total_eq_one⟩, ?_, ?_, ?_⟩
  · intro c hc
    simp only [max_vol_energy_jet, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl <;> norm_num
  · norm_num [weightedVolEnergy, max_vol_energy_jet]
  · norm_num [weightedFreezePoint, max_vol_energy_jet]
  · norm_num [aromaticFraction, max_vol_energy_jet]

theorem jp10_beats_kerosene_in_vol_energy :
    weightedVolEnergy max_mass_energy_jet < weightedVolEnergy max_vol_energy_jet := by
  norm_num [weightedVolEnergy, max_mass_energy_jet, max_vol_energy_jet]

theorem kerosene_beats_jp10_in_mass_energy :
    weightedLHV max_vol_energy_jet < weightedLHV max_mass_energy_jet := by
  norm_num [weightedLHV, max_mass_energy_jet, max_vol_energy_jet]

#eval (max_mass_energy_jet.name, weightedLHV max_mass_energy_jet,
       weightedVolEnergy max_mass_energy_jet, weightedFreezePoint max_mass_energy_jet,
       weightedSoot max_mass_energy_jet, thrustEnergyScore max_mass_energy_jet)

#eval (max_vol_energy_jet.name, weightedLHV max_vol_energy_jet,
       weightedVolEnergy max_vol_energy_jet, weightedFreezePoint max_vol_energy_jet,
       weightedSoot max_vol_energy_jet, thrustEnergyScore max_vol_energy_jet)

end HighEnergyJetFuel
