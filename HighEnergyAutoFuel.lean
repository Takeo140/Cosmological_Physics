/-!
  HighEnergyAutoFuel.lean
  License: Apache 2.0
-/

import Mathlib.Data.List.Basic
import Mathlib.Data.Rat.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace HighEnergyAutoFuel

inductive FuelType : Type
  | Gasoline
  | Diesel
  deriving Repr, DecidableEq, BEq

inductive AutoComponentKind : Type
  | IsoOctane
  | NHeptane
  | Toluene
  | CycloHexane
  | Ethanol
  | NCetane
  | IsoCetane
  | CycloParaffin
  | LowAromatic
  | FAME
  deriving Repr, DecidableEq, BEq

structure AutoComponent where
  kind         : AutoComponentKind
  mass_frac    : ℚ
  lhv_mj_kg    : ℚ
  vol_mj_l     : ℚ
  octane_ron   : ℚ
  cetane_cn    : ℚ
  soot_index   : ℚ
  is_aromatic  : Bool
  deriving Repr, DecidableEq

structure AutoFuelBlend where
  name       : String
  fuel_type  : FuelType
  components : List AutoComponent
  deriving Repr

def totalFraction (b : AutoFuelBlend) : ℚ :=
  (b.components.map (·.mass_frac)).sum

def weightedLHV (b : AutoFuelBlend) : ℚ :=
  (b.components.map (fun c => c.mass_frac * c.lhv_mj_kg)).sum

def weightedVolEnergy (b : AutoFuelBlend) : ℚ :=
  (b.components.map (fun c => c.mass_frac * c.vol_mj_l)).sum

def weightedRON (b : AutoFuelBlend) : ℚ :=
  (b.components.map (fun c => c.mass_frac * c.octane_ron)).sum

def weightedCN (b : AutoFuelBlend) : ℚ :=
  (b.components.map (fun c => c.mass_frac * c.cetane_cn)).sum

def weightedSoot (b : AutoFuelBlend) : ℚ :=
  (b.components.map (fun c => c.mass_frac * c.soot_index)).sum

def aromaticFraction (b : AutoFuelBlend) : ℚ :=
  (b.components.filter (·.is_aromatic) |>.map (·.mass_frac)).sum

def powerEnergyScore (b : AutoFuelBlend) : ℚ :=
  (weightedLHV b + weightedVolEnergy b) * (1 - (3 / 10 : ℚ) * weightedSoot b)

def IsValidBlend (b : AutoFuelBlend) : Prop :=
  (∀ c ∈ b.components, 0 ≤ c.mass_frac) ∧ totalFraction b = 1

def IsHighMassEnergyGasoline (b : AutoFuelBlend) : Prop :=
  IsValidBlend b ∧ b.fuel_type = .Gasoline ∧
  42 ≤ weightedLHV b ∧ 95 ≤ weightedRON b ∧ aromaticFraction b ≤ (15 / 100 : ℚ)

def IsHighVolEnergyGasoline (b : AutoFuelBlend) : Prop :=
  IsValidBlend b ∧ b.fuel_type = .Gasoline ∧
  32 ≤ weightedVolEnergy b ∧ 100 ≤ weightedRON b ∧ aromaticFraction b ≤ (35 / 100 : ℚ)

def IsHighMassEnergyDiesel (b : AutoFuelBlend) : Prop :=
  IsValidBlend b ∧ b.fuel_type = .Diesel ∧
  43 ≤ weightedLHV b ∧ 55 ≤ weightedCN b ∧ aromaticFraction b ≤ (5 / 100 : ℚ)

def IsHighVolEnergyDiesel (b : AutoFuelBlend) : Prop :=
  IsValidBlend b ∧ b.fuel_type = .Diesel ∧
  35 ≤ weightedVolEnergy b ∧ 55 ≤ weightedCN b ∧ aromaticFraction b ≤ (20 / 100 : ℚ)

def max_mass_gasoline : AutoFuelBlend :=
  { name      := "MaxMassEnergy_Gasoline"
    fuel_type := .Gasoline
    components :=
      [ { kind := .IsoOctane, mass_frac := 75/100, lhv_mj_kg := 443/10, vol_mj_l := 306/10,
          octane_ron := 100, cetane_cn := 0, soot_index := 12/100, is_aromatic := false }
      , { kind := .NHeptane,  mass_frac := 5/100,  lhv_mj_kg := 446/10, vol_mj_l := 305/10,
          octane_ron := 0,   cetane_cn := 0, soot_index := 15/100, is_aromatic := false }
      , { kind := .Ethanol,   mass_frac := 10/100, lhv_mj_kg := 268/10, vol_mj_l := 212/10,
          octane_ron := 109, cetane_cn := 0, soot_index := 4/100,  is_aromatic := false }
      , { kind := .Toluene,   mass_frac := 10/100, lhv_mj_kg := 406/10, vol_mj_l := 352/10,
          octane_ron := 120, cetane_cn := 0, soot_index := 65/100, is_aromatic := true } ] }

def max_vol_gasoline : AutoFuelBlend :=
  { name      := "MaxVolEnergy_Gasoline"
    fuel_type := .Gasoline
    components :=
      [ { kind := .IsoOctane,   mass_frac := 45/100, lhv_mj_kg := 443/10, vol_mj_l := 306/10,
          octane_ron := 100, cetane_cn := 0, soot_index := 12/100, is_aromatic := false }
      , { kind := .Toluene,     mass_frac := 35/100, lhv_mj_kg := 406/10, vol_mj_l := 352/10,
          octane_ron := 120, cetane_cn := 0, soot_index := 65/100, is_aromatic := true }
      , { kind := .CycloHexane, mass_frac := 15/100, lhv_mj_kg := 435/10, vol_mj_l := 339/10,
          octane_ron := 83,  cetane_cn := 0, soot_index := 18/100, is_aromatic := false }
      , { kind := .Ethanol,     mass_frac := 5/100,  lhv_mj_kg := 268/10, vol_mj_l := 212/10,
          octane_ron := 109, cetane_cn := 0, soot_index := 4/100,  is_aromatic := false } ] }

def max_mass_diesel : AutoFuelBlend :=
  { name      := "MaxMassEnergy_Diesel"
    fuel_type := .Diesel
    components :=
      [ { kind := .NCetane,   mass_frac := 65/100, lhv_mj_kg := 440/10, vol_mj_l := 340/10,
          octane_ron := 0, cetane_cn := 100, soot_index := 10/100, is_aromatic := false }
      , { kind := .IsoCetane, mass_frac := 25/100, lhv_mj_kg := 438/10, vol_mj_l := 343/10,
          octane_ron := 0, cetane_cn := 15,  soot_index := 14/100, is_aromatic := false }
      , { kind := .FAME,      mass_frac := 10/100, lhv_mj_kg := 372/10, vol_mj_l := 327/10,
          octane_ron := 0, cetane_cn := 55,  soot_index := 6/100,  is_aromatic := false } ] }

def max_vol_diesel : AutoFuelBlend :=
  { name      := "MaxVolEnergy_Diesel"
    fuel_type := .Diesel
    components :=
      [ { kind := .NCetane,       mass_frac := 35/100, lhv_mj_kg := 440/10, vol_mj_l := 340/10,
          octane_ron := 0, cetane_cn := 100, soot_index := 10/100, is_aromatic := false }
      , { kind := .CycloParaffin, mass_frac := 45/100, lhv_mj_kg := 430/10, vol_mj_l := 362/10,
          octane_ron := 0, cetane_cn := 45,  soot_index := 15/100, is_aromatic := false }
      , { kind := .LowAromatic,   mass_frac := 15/100, lhv_mj_kg := 420/10, vol_mj_l := 370/10,
          octane_ron := 0, cetane_cn := 25,  soot_index := 45/100, is_aromatic := true }
      , { kind := .FAME,          mass_frac := 5/100,  lhv_mj_kg := 372/10, vol_mj_l := 327/10,
          octane_ron := 0, cetane_cn := 55,  soot_index := 6/100,  is_aromatic := false } ] }

theorem max_mass_gasoline_meets_spec : IsHighMassEnergyGasoline max_mass_gasoline := by
  refine ⟨⟨?_, by norm_num [totalFraction, max_mass_gasoline]⟩, rfl, ?_, ?_, ?_⟩
  · intro c hc
    simp only [max_mass_gasoline, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> norm_num
  · norm_num [weightedLHV, max_mass_gasoline]
  · norm_num [weightedRON, max_mass_gasoline]
  · norm_num [aromaticFraction, max_mass_gasoline]

theorem max_vol_gasoline_meets_spec : IsHighVolEnergyGasoline max_vol_gasoline := by
  refine ⟨⟨?_, by norm_num [totalFraction, max_vol_gasoline]⟩, rfl, ?_, ?_, ?_⟩
  · intro c hc
    simp only [max_vol_gasoline, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> norm_num
  · norm_num [weightedVolEnergy, max_vol_gasoline]
  · norm_num [weightedRON, max_vol_gasoline]
  · norm_num [aromaticFraction, max_vol_gasoline]

theorem max_mass_diesel_meets_spec : IsHighMassEnergyDiesel max_mass_diesel := by
  refine ⟨⟨?_, by norm_num [totalFraction, max_mass_diesel]⟩, rfl, ?_, ?_, ?_⟩
  · intro c hc
    simp only [max_mass_diesel, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl <;> norm_num
  · norm_num [weightedLHV, max_mass_diesel]
  · norm_num [weightedCN, max_mass_diesel]
  · norm_num [aromaticFraction, max_mass_diesel]

theorem max_vol_diesel_meets_spec : IsHighVolEnergyDiesel max_vol_diesel := by
  refine ⟨⟨?_, by norm_num [totalFraction, max_vol_diesel]⟩, rfl, ?_, ?_, ?_⟩
  · intro c hc
    simp only [max_vol_diesel, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> norm_num
  · norm_num [weightedVolEnergy, max_vol_diesel]
  · norm_num [weightedCN, max_vol_diesel]
  · norm_num [aromaticFraction, max_vol_diesel]

theorem gasoline_vol_beats_mass :
    weightedVolEnergy max_mass_gasoline < weightedVolEnergy max_vol_gasoline := by
  norm_num [weightedVolEnergy, max_mass_gasoline, max_vol_gasoline]

theorem gasoline_mass_beats_vol :
    weightedLHV max_vol_gasoline < weightedLHV max_mass_gasoline := by
  norm_num [weightedLHV, max_mass_gasoline, max_vol_gasoline]

theorem diesel_vol_beats_mass :
    weightedVolEnergy max_mass_diesel < weightedVolEnergy max_vol_diesel := by
  norm_num [weightedVolEnergy, max_mass_diesel, max_vol_diesel]

theorem diesel_mass_beats_vol :
    weightedLHV max_vol_diesel < weightedLHV max_mass_diesel := by
  norm_num [weightedLHV, max_mass_diesel, max_vol_diesel]

#eval [max_mass_gasoline, max_vol_gasoline, max_mass_diesel, max_vol_diesel].map
  (fun b => (b.name, weightedLHV b, weightedVolEnergy b, weightedSoot b, powerEnergyScore b))

end HighEnergyAutoFuel
