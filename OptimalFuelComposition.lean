/-!
  OptimalFuelComposition.lean
  燃焼効率を重視したガソリン・軽油の組成モデルと形式検証
  License: Apache 2.0
-/

import Mathlib.Data.List.Basic
import Mathlib.Data.Rat.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace OptimalFuelComposition

/-! ## 1. 燃料種別・炭化水素/含酸素成分 -/

inductive FuelType : Type
  | Gasoline
  | Diesel
  deriving Repr, DecidableEq, BEq

inductive ComponentKind : Type
  | IsoOctane
  | NHeptane
  | Toluene
  | Ethanol
  | NCetane
  | IsoCetane
  | FAME
  | LowAromatic
  deriving Repr, DecidableEq, BEq

structure FuelComponent where
  kind         : ComponentKind
  mass_frac    : ℚ
  octane_ron   : ℚ
  cetane_cn    : ℚ
  oxygen_frac  : ℚ
  soot_index   : ℚ
  lhv_mj_kg    : ℚ
  is_aromatic  : Bool
  deriving Repr, DecidableEq

structure FuelBlend where
  name       : String
  fuel_type  : FuelType
  components : List FuelComponent
  deriving Repr

def totalFraction (b : FuelBlend) : ℚ :=
  (b.components.map (·.mass_frac)).sum

def weightedRON (b : FuelBlend) : ℚ :=
  (b.components.map (fun c => c.mass_frac * c.octane_ron)).sum

def weightedCN (b : FuelBlend) : ℚ :=
  (b.components.map (fun c => c.mass_frac * c.cetane_cn)).sum

def weightedOxygen (b : FuelBlend) : ℚ :=
  (b.components.map (fun c => c.mass_frac * c.oxygen_frac)).sum

def weightedSoot (b : FuelBlend) : ℚ :=
  (b.components.map (fun c => c.mass_frac * c.soot_index)).sum

def weightedLHV (b : FuelBlend) : ℚ :=
  (b.components.map (fun c => c.mass_frac * c.lhv_mj_kg)).sum

def aromaticFraction (b : FuelBlend) : ℚ :=
  (b.components.filter (·.is_aromatic) |>.map (·.mass_frac)).sum

def combustionScore (b : FuelBlend) : ℚ :=
  weightedLHV b * (1 - (4 / 10 : ℚ) * weightedSoot b)

def IsValidBlend (b : FuelBlend) : Prop :=
  (∀ c ∈ b.components, 0 ≤ c.mass_frac) ∧ totalFraction b = 1

def IsHighEffGasoline (b : FuelBlend) : Prop :=
  IsValidBlend b ∧
  b.fuel_type = .Gasoline ∧
  98 ≤ weightedRON b ∧
  aromaticFraction b ≤ (25 / 100 : ℚ) ∧
  weightedSoot b ≤ (25 / 100 : ℚ)

def IsHighEffDiesel (b : FuelBlend) : Prop :=
  IsValidBlend b ∧
  b.fuel_type = .Diesel ∧
  60 ≤ weightedCN b ∧
  aromaticFraction b ≤ (10 / 100 : ℚ) ∧
  weightedSoot b ≤ (20 / 100 : ℚ)

def optimal_gasoline : FuelBlend :=
  { name      := "HighEff_Gasoline_Model"
    fuel_type := .Gasoline
    components :=
      [ { kind := .IsoOctane, mass_frac := 65/100, octane_ron := 100, cetane_cn := 0,
          oxygen_frac := 0, soot_index := 12/100, lhv_mj_kg := 443/10, is_aromatic := false }
      , { kind := .Ethanol,   mass_frac := 15/100, octane_ron := 109, cetane_cn := 0,
          oxygen_frac := 35/100, soot_index := 4/100, lhv_mj_kg := 268/10, is_aromatic := false }
      , { kind := .Toluene,   mass_frac := 15/100, octane_ron := 120, cetane_cn := 0,
          oxygen_frac := 0, soot_index := 65/100, lhv_mj_kg := 406/10, is_aromatic := true }
      , { kind := .NHeptane,  mass_frac := 5/100,  octane_ron := 0,   cetane_cn := 0,
          oxygen_frac := 0, soot_index := 15/100, lhv_mj_kg := 446/10, is_aromatic := false } ] }

def optimal_diesel : FuelBlend :=
  { name      := "HighEff_Diesel_Model"
    fuel_type := .Diesel
    components :=
      [ { kind := .NCetane,     mass_frac := 60/100, octane_ron := 0, cetane_cn := 100,
          oxygen_frac := 0, soot_index := 10/100, lhv_mj_kg := 440/10, is_aromatic := false }
      , { kind := .IsoCetane,   mass_frac := 25/100, octane_ron := 0, cetane_cn := 15,
          oxygen_frac := 0, soot_index := 14/100, lhv_mj_kg := 438/10, is_aromatic := false }
      , { kind := .FAME,        mass_frac := 10/100, octane_ron := 0, cetane_cn := 55,
          oxygen_frac := 11/100, soot_index := 6/100, lhv_mj_kg := 372/10, is_aromatic := false }
      , { kind := .LowAromatic, mass_frac := 5/100,  octane_ron := 0, cetane_cn := 25,
          oxygen_frac := 0, soot_index := 45/100, lhv_mj_kg := 420/10, is_aromatic := true } ] }

theorem optimal_gasoline_total_eq_one : totalFraction optimal_gasoline = 1 := by
  norm_num [totalFraction, optimal_gasoline]

theorem optimal_diesel_total_eq_one : totalFraction optimal_diesel = 1 := by
  norm_num [totalFraction, optimal_diesel]

theorem optimal_gasoline_meets_spec : IsHighEffGasoline optimal_gasoline := by
  refine ⟨⟨?_, optimal_gasoline_total_eq_one⟩, rfl, ?_, ?_, ?_⟩
  · intro c hc
    simp only [optimal_gasoline, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> norm_num
  · norm_num [weightedRON, optimal_gasoline]
  · norm_num [aromaticFraction, optimal_gasoline]
  · norm_num [weightedSoot, optimal_gasoline]

theorem optimal_diesel_meets_spec : IsHighEffDiesel optimal_diesel := by
  refine ⟨⟨?_, optimal_diesel_total_eq_one⟩, rfl, ?_, ?_, ?_⟩
  · intro c hc
    simp only [optimal_diesel, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> norm_num
  · norm_num [weightedCN, optimal_diesel]
  · norm_num [aromaticFraction, optimal_diesel]
  · norm_num [weightedSoot, optimal_diesel]

#eval (optimal_gasoline.name, weightedRON optimal_gasoline, weightedOxygen optimal_gasoline,
       weightedSoot optimal_gasoline, weightedLHV optimal_gasoline, combustionScore optimal_gasoline)

#eval (optimal_diesel.name, weightedCN optimal_diesel, weightedOxygen optimal_diesel,
       weightedSoot optimal_diesel, weightedLHV optimal_diesel, combustionScore optimal_diesel)

end OptimalFuelComposition
