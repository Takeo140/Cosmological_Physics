License Apache-2.0  Takeo Yamamoto
/-!
# 原料から可能な限り省エネルギーで鉄鋼を作る Lean 4 形式化

外部ライブラリ（Mathlib）に依存しない **純粋な Lean 4** で記述されているため、
そのまま Lean 4 環境（または Lean 4 Playground）で実行・検証できます。

## モデル概要
2 つの代表的な製鋼ルートをモデル化しています:
- **高炉・転炉法 (`bf`: BF-BOF)**: 鉄鉱石とコークスから製鋼（単位エネルギー消費大）
- **電炉法 (`eaf`: EAF)**: 鉄スクラップと電力から製鋼（単位エネルギー消費小）

前提条件 `energyPerEAF ≤ energyPerBF`（電炉法の方が省エネルギー）の下で、以下を証明します:
1. **生産量最大化 (`optimalMaxPlan_optimal`)**:
   原料（鉄鉱石・スクラップ・コークス）とエネルギー上限のすべてを守りつつ、
   電炉（スクラップ）を優先投入して残りを高炉（鉄鉱石）で補う計画が、
   **可能な限り最大の鉄鋼生産量**を達成する。
2. **省エネルギー最小化 (`minEnergyPlan_optimal`)**:
   任意の目標生産量 `target` を達成するすべての実行可能計画の中で、
   電炉（スクラップ）を優先投入して残りを高炉で補う計画が、
   **エネルギー消費量を最小**にする。
-/

namespace Steelmaking

/-- 原料・エネルギーの在庫制約 -/
structure Inventory where
  oreFe     : Nat  -- 鉄鉱石に含まれる鉄分 (t)
  scrapFe   : Nat  -- 鉄スクラップに含まれる鉄分 (t)
  coke      : Nat  -- コークス在庫 (t)
  energyCap : Nat  -- 利用可能な総エネルギー上限 (GJ)
deriving Repr, DecidableEq

/-- プロセスパラメータ（原単位） -/
structure ProcessParams where
  cokePerBF    : Nat  -- 高炉法 1t あたりのコークス消費量 (t/t)
  energyPerBF  : Nat  -- 高炉法 1t あたりのエネルギー消費量 (GJ/t)
  energyPerEAF : Nat  -- 電炉法 1t あたりのエネルギー消費量 (GJ/t)
  hCokePos     : 0 < cokePerBF
  hBFPos       : 0 < energyPerBF
  hEAFPos      : 0 < energyPerEAF
  hEAFEfficient : energyPerEAF ≤ energyPerBF  -- 電炉法の方が省エネルギー

/-- 生産計画（各ルートの製鋼量 [t]） -/
structure Plan where
  bf  : Nat  -- 高炉・転炉法での製鋼量 (t)
  eaf : Nat  -- 電炉法での製鋼量 (t)
deriving Repr, DecidableEq

/-- 総製鋼量 (t) -/
def totalSteel (p : Plan) : Nat :=
  p.bf + p.eaf

/-- 総エネルギー消費量 (GJ) -/
def totalEnergy (params : ProcessParams) (p : Plan) : Nat :=
  params.energyPerBF * p.bf + params.energyPerEAF * p.eaf

/-- 実行可能性条件（物質収支・原料制約・エネルギー上限） -/
def Feasible (inv : Inventory) (params : ProcessParams) (p : Plan) : Prop :=
  p.bf ≤ inv.oreFe ∧
  p.eaf ≤ inv.scrapFe ∧
  params.cokePerBF * p.bf ≤ inv.coke ∧
  totalEnergy params p ≤ inv.energyCap

/-- 原料（鉄鉱石・コークス）のみで決まる高炉の最大生産量 -/
def maxBFByMaterial (inv : Inventory) (params : ProcessParams) : Nat :=
  Nat.min inv.oreFe (inv.coke / params.cokePerBF)

/-! ## 1. 原料・エネルギー制約下での最大生産計画 -/

/--
省エネ優先・最大生産計画:
1. まず単位エネルギーの低い電炉法（スクラップ）を可能な限り使用
2. 残余エネルギーと原料制約の範囲で高炉法（鉄鉱石）を使用
-/
def optimalMaxPlan (inv : Inventory) (params : ProcessParams) : Plan :=
  let eafStar := Nat.min inv.scrapFe (inv.energyCap / params.energyPerEAF)
  let remEnergy := inv.energyCap - params.energyPerEAF * eafStar
  let bfStar := Nat.min (maxBFByMaterial inv params) (remEnergy / params.energyPerBF)
  { bf := bfStar, eaf := eafStar }

/-- `optimalMaxPlan` はすべての制約を満たす（実行可能） -/
theorem optimalMaxPlan_feasible (inv : Inventory) (params : ProcessParams) :
    Feasible inv params (optimalMaxPlan inv params) := by
  dsimp [Feasible, optimalMaxPlan, maxBFByMaterial, totalEnergy]
  set eafStar := Nat.min inv.scrapFe (inv.energyCap / params.energyPerEAF)
  set remEnergy := inv.energyCap - params.energyPerEAF * eafStar
  set bfStar := Nat.min (Nat.min inv.oreFe (inv.coke / params.cokePerBF))
                        (remEnergy / params.energyPerBF)
  have heaf_le_scrap : eafStar ≤ inv.scrapFe := Nat.min_le_left _ _
  have heaf_le_ecap : eafStar ≤ inv.energyCap / params.energyPerEAF := Nat.min_le_right _ _
  have hbf_le_mat : bfStar ≤ Nat.min inv.oreFe (inv.coke / params.cokePerBF) := Nat.min_le_left _ _
  have hbf_le_rem : bfStar ≤ remEnergy / params.energyPerBF := Nat.min_le_right _ _
  have hbf_le_ore : bfStar ≤ inv.oreFe := Nat.le_trans hbf_le_mat (Nat.min_le_left _ _)
  have hbf_le_coke_div : bfStar ≤ inv.coke / params.cokePerBF :=
    Nat.le_trans hbf_le_mat (Nat.min_le_right _ _)
  have hcoke : params.cokePerBF * bfStar ≤ inv.coke := by
    have h1 := Nat.mul_le_mul_left params.cokePerBF hbf_le_coke_div
    have h2 := Nat.mul_div_le inv.coke params.cokePerBF
    exact Nat.le_trans h1 h2
  have heaf_energy : params.energyPerEAF * eafStar ≤ inv.energyCap := by
    have h1 := Nat.mul_le_mul_left params.energyPerEAF heaf_le_ecap
    have h2 := Nat.mul_div_le inv.energyCap params.energyPerEAF
    exact Nat.le_trans h1 h2
  have hbf_energy : params.energyPerBF * bfStar ≤ remEnergy := by
    have h1 := Nat.mul_le_mul_left params.energyPerBF hbf_le_rem
    have h2 := Nat.mul_div_le remEnergy params.energyPerBF
    exact Nat.le_trans h1 h2
  have htot_energy : params.energyPerBF * bfStar + params.energyPerEAF * eafStar ≤ inv.energyCap := by
    omega
  exact ⟨hbf_le_ore, heaf_le_scrap, hcoke, htot_energy⟩

/--
**定理 1（鉄鋼生産量の最大性）**:
いかなる実行可能計画 `p` の総製鋼量も、`optimalMaxPlan` の総製鋼量以下である。
-/
theorem optimalMaxPlan_optimal (inv : Inventory) (params : ProcessParams)
    (p : Plan) (hp : Feasible inv params p) :
    totalSteel p ≤ totalSteel (optimalMaxPlan inv params) := by
  rcases hp with ⟨h_ore, h_scrap, h_coke, h_energy⟩
  dsimp [totalSteel, optimalMaxPlan, maxBFByMaterial]
  dsimp [totalEnergy] at h_energy
  set eafStar := Nat.min inv.scrapFe (inv.energyCap / params.energyPerEAF)
  set remEnergy := inv.energyCap - params.energyPerEAF * eafStar
  set bfStar := Nat.min (Nat.min inv.oreFe (inv.coke / params.cokePerBF))
                        (remEnergy / params.energyPerBF)
  -- コークス制約から p.bf ≤ inv.coke / params.cokePerBF
  have h_bf_coke_div : p.bf ≤ inv.coke / params.cokePerBF :=
    (Nat.le_div_iff_mul_le params.hCokePos).mpr (by rw [Nat.mul_comm]; exact h_coke)
  have h_bf_mat : p.bf ≤ Nat.min inv.oreFe (inv.coke / params.cokePerBF) :=
    Nat.le_min.mpr ⟨h_ore, h_bf_coke_div⟩
  -- eafStar のどちらの項が最小になるかで場合分け
  by_cases hcase : inv.scrapFe ≤ inv.energyCap / params.energyPerEAF
  · -- ケース 1: スクラップ在庫がボトルネック (eafStar = inv.scrapFe)
    have heaf_eq : eafStar = inv.scrapFe := Nat.min_eq_left hcase
    have hp_eaf_le : p.eaf ≤ eafStar := by omega
    by_cases hbf_case : Nat.min inv.oreFe (inv.coke / params.cokePerBF) ≤ remEnergy / params.energyPerBF
    · -- サブケース 1a: 原料（鉄鉱石またはコークス）がボトルネック
      have hbf_eq : bfStar = Nat.min inv.oreFe (inv.coke / params.cokePerBF) := Nat.min_eq_left hbf_case
      omega
    · -- サブケース 1b: エネルギーがボトルネック
      have hbf_eq : bfStar = remEnergy / params.energyPerBF :=
        Nat.min_eq_right (Nat.le_of_not_le hbf_case)
      by_contra hlt
      have hgt : bfStar + eafStar + 1 ≤ p.bf + p.eaf := by omega
      let d := eafStar - p.eaf
      have hd_eq : p.eaf + d = eafStar := by omega
      have hp_bf_ge : bfStar + 1 + d ≤ p.bf := by omega
      have heaf_energy : params.energyPerEAF * eafStar ≤ inv.energyCap := by
        have h1 : eafStar ≤ inv.energyCap / params.energyPerEAF := Nat.min_le_right _ _
        exact Nat.le_trans (Nat.mul_le_mul_left _ h1) (Nat.mul_div_le _ _)
      have hbf_over : remEnergy < params.energyPerBF * (bfStar + 1) := by
        rw [hbf_eq]
        exact (Nat.div_lt_iff_lt_mul params.hBFPos).mp (Nat.lt_succ_self _)
      have hcalc :
          params.energyPerBF * (bfStar + 1) + params.energyPerEAF * eafStar ≤
          params.energyPerBF * p.bf + params.energyPerEAF * p.eaf := by
        have h1 : params.energyPerBF * (bfStar + 1 + d) ≤ params.energyPerBF * p.bf :=
          Nat.mul_le_mul_left _ hp_bf_ge
        have h2 : params.energyPerEAF * d ≤ params.energyPerBF * d :=
          Nat.mul_le_mul_right d params.hEAFEfficient
        have h3 : params.energyPerEAF * eafStar =
                  params.energyPerEAF * p.eaf + params.energyPerEAF * d := by
          rw [← hd_eq, Nat.mul_add]
        have h4 : params.energyPerBF * (bfStar + 1 + d) =
                  params.energyPerBF * (bfStar + 1) + params.energyPerBF * d := by
          rw [Nat.mul_add]
        omega
      omega
  · -- ケース 2: エネルギー上限がスクラップより先にボトルネック (eafStar = energyCap / energyPerEAF)
    have heaf_eq : eafStar = inv.energyCap / params.energyPerEAF :=
      Nat.min_eq_right (Nat.le_of_not_le hcase)
    have h_low : params.energyPerEAF * (p.bf + p.eaf) ≤ inv.energyCap := by
      have h1 : params.energyPerEAF * p.bf ≤ params.energyPerBF * p.bf :=
        Nat.mul_le_mul_right p.bf params.hEAFEfficient
      rw [Nat.mul_add]
      omega
    have h_div : p.bf + p.eaf ≤ inv.energyCap / params.energyPerEAF :=
      (Nat.le_div_iff_mul_le params.hEAFPos).mpr (by rw [Nat.mul_comm]; exact h_low)
    omega

/-! ## 2. 目標生産量を最小エネルギーで達成する計画 -/

/--
目標製鋼量 `target` を最小エネルギーで達成する計画:
単位エネルギーの小さい電炉法（スクラップ）を優先的に割り当て、
不足分のみ高炉法（鉄鉱石）で生産する。
-/
def minEnergyPlan (inv : Inventory) (target : Nat) : Plan :=
  let eafStar := Nat.min target inv.scrapFe
  { bf := target - eafStar, eaf := eafStar }

/-- `minEnergyPlan` は目標製鋼量 `target` を正確に達成する -/
theorem minEnergyPlan_meets_target (inv : Inventory) (target : Nat) :
    totalSteel (minEnergyPlan inv target) = target := by
  dsimp [totalSteel, minEnergyPlan]
  omega

/--
**定理 2（省エネルギー最小性）**:
目標生産量 `target` を達成する任意の計画 `p`（ただし `p.eaf ≤ inv.scrapFe`）に対し、
`minEnergyPlan inv target` の総エネルギー消費量は最小である。
-/
theorem minEnergyPlan_optimal (inv : Inventory) (params : ProcessParams)
    (target : Nat) (p : Plan)
    (h_target : totalSteel p = target)
    (h_scrap : p.eaf ≤ inv.scrapFe) :
    totalEnergy params (minEnergyPlan inv target) ≤ totalEnergy params p := by
  dsimp [totalEnergy, minEnergyPlan]
  dsimp [totalSteel] at h_target
  set eafStar := Nat.min target inv.scrapFe
  have hp_eaf_le : p.eaf ≤ eafStar := Nat.le_min.mpr ⟨by omega, h_scrap⟩
  let d := eafStar - p.eaf
  have h_eaf : p.eaf + d = eafStar := by omega
  have h_bf : (target - eafStar) + d = p.bf := by omega
  have h_eff : params.energyPerEAF * d ≤ params.energyPerBF * d :=
    Nat.mul_le_mul_right d params.hEAFEfficient
  have h1 : params.energyPerEAF * eafStar =
            params.energyPerEAF * p.eaf + params.energyPerEAF * d := by
    rw [← h_eaf, Nat.mul_add]
  have h2 : params.energyPerBF * p.bf =
            params.energyPerBF * (target - eafStar) + params.energyPerBF * d := by
    rw [← h_bf, Nat.mul_add]
  omega

/-! ## 3. 実行例（`#eval`） -/

/-- 例: 鉄鉱石 100t、スクラップ 60t、コークス 80t、エネルギー上限 1500 GJ -/
def exampleInv : Inventory :=
  { oreFe := 100, scrapFe := 60, coke := 80, energyCap := 1500 }

/-- 例: 高炉法 20 GJ/t（コークス 1t/t）、電炉法 7 GJ/t -/
def exampleParams : ProcessParams where
  cokePerBF     := 1
  energyPerBF   := 20
  energyPerEAF  := 7
  hCokePos      := by decide
  hBFPos        := by decide
  hEAFPos       := by decide
  hEAFEfficient := by decide

/-- 生産量最大・省エネ優先の最適計画 -/
def exampleMaxPlan : Plan := optimalMaxPlan exampleInv exampleParams

/-- 目標生産量 100t の最小エネルギー計画 -/
def exampleMinPlan100 : Plan := minEnergyPlan exampleInv 100

#eval exampleMaxPlan                                 -- 最大生産計画 (bf, eaf)
#eval totalSteel exampleMaxPlan                      -- 最大製鋼量 (t)
#eval totalEnergy exampleParams exampleMaxPlan       -- 消費エネルギー (GJ)
#eval exampleMinPlan100                              -- 100t 達成の最小エネルギー計画
#eval totalEnergy exampleParams exampleMinPlan100    -- 100t 達成の最小エネルギー (GJ)

end Steelmaking
