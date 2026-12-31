License Apache-2.0  Takeo Yamamoto
/-!
# 最先端化学の追加20テーマ（#31〜#50）：Lean 4 形式化コレクション

外部ライブラリ（Mathlib 等）に依存せず、Lean 4 コアのみでそのまま型検査できる
自己完結型の形式化コードです。ペロブスカイト太陽電池・クリック化学・単原子触媒・
CO₂電解還元・全固体電池・超分子/分子マシン・不斉増幅・光触媒・FRET・創薬化学・
DAC（直接空気回収）まで20テーマを収録し、全定理 `sorry` なしです。

検証方法:
  - ローカル環境: `lean FrontierChemistry20.lean`
  - ブラウザ環境: https://live.lean-lang.org/ に貼り付けて実行
-/

/-! ## 31. ペロブスカイト太陽電池のゴールドシュミット許容係数 -/
namespace PerovskiteTolerance

/-- 立方晶/正方晶ペロブスカイトの幾何学的安定範囲（100倍整数スケール: 0.8 ≤ t ≤ 1.0） -/
def isStableCubic (t100 : Nat) : Prop := 80 ≤ t100 ∧ t100 ≤ 100

/-- 許容係数が範囲内なら、微小揺らぎ後も別の安定範囲（例: 0.78〜1.05）に留まる -/
theorem stable_has_margin (t100 : Nat) (h : isStableCubic t100) :
    78 ≤ t100 ∧ t100 ≤ 105 := by
  unfold isStableCubic at h
  omega

/-- 許容係数が大きすぎる（t > 1.05）または小さすぎる（t < 0.78）と非ペロブスカイト相へ転移 -/
theorem out_of_range_unstable (t100 : Nat) (h : t100 < 78 ∨ 105 < t100) :
    ¬ isStableCubic t100 := by
  unfold isStableCubic
  omega

end PerovskiteTolerance


/-! ## 32. クリック化学の多段階全収率（高収率維持の数学的根拠） -/
namespace ClickChemistryYield

/-- 100分率での2段階直列収率（整数スケール: y₁ · y₂ / 100 の分子） -/
def twoStepNum (y1 y2 : Nat) : Nat := y1 * y2

/-- 各段階の収率が改善（y₁' > y₁, y₂' ≥ y₂）すると全収率が厳密に向上 -/
theorem click_yield_monotone (y1 y1' y2 y2' : Nat)
    (h1 : y1 < y1') (h2 : y2 ≤ y2') (hy2 : 0 < y2) :
    twoStepNum y1 y2 < twoStepNum y1' y2' := by
  unfold twoStepNum
  calc y1 * y2
    _ < y1' * y2  := Nat.mul_lt_mul_of_pos_right h1 hy2
    _ ≤ y1' * y2' := Nat.mul_le_mul_left y1' h2

end ClickChemistryYield


/-! ## 33. 単原子触媒（SAC）の原子利用率 100% 条件 -/
namespace SingleAtomCatalyst

/-- 触媒金属の原子利用率: activeAtoms / totalMetalAtoms -/
structure CatalystMetal where
  totalAtoms  : Nat
  activeAtoms : Nat
  h_pos   : 0 < totalAtoms
  h_bound : activeAtoms ≤ totalAtoms

/-- すべての金属原子が孤立して表面に露出するときにのみ原子利用率 100% -/
theorem sac_attains_full_utilization (c : CatalystMetal) :
    c.activeAtoms = c.totalAtoms ↔ c.totalAtoms - c.activeAtoms = 0 := by
  have := c.h_bound
  omega

end SingleAtomCatalyst


/-! ## 34. 水分解 OER 電気触媒のスケーリング則と理論過電圧下限 -/
namespace ElectrocatalystOverpot

/-- *OOH と *OH の吸着エネルギー差が定数（スケーリング則: ΔG_OOH - ΔG_OH = S ≈ 3.2 eV）のとき、
    2段階の最大障壁は常に S/2（≈ 1.6 eV）以上となり、理論過電圧がゼロにならない -/
theorem scaling_relation_lower_bound (dG1 dG2 S : Int)
    (h_scale : dG1 + dG2 = S) :
    S ≤ 2 * max dG1 dG2 := by
  have h1 : dG1 ≤ max dG1 dG2 := Int.le_max_left dG1 dG2
  have h2 : dG2 ≤ max dG1 dG2 := Int.le_max_right dG1 dG2
  omega

end ElectrocatalystOverpot


/-! ## 35. CO₂ 電解還元のファラデー効率（部分電流比の上限） -/
namespace CO2ReductionFaradaic

/-- 生成物 CO, HCOOH, H₂ の部分電流密度の総和が全電流密度 I_total に等しい -/
structure CO2Cell where
  iCO     : Nat
  iHCOOH  : Nat
  iH2     : Nat
  iTotal  : Nat
  h_sum : iCO + iHCOOH + iH2 = iTotal

/-- 水素発生副反応（HER: iH₂ > 0）が存在すると、CO へのファラデー効率は 100% 未満 -/
theorem her_limits_co_efficiency (c : CO2Cell) (h_her : 0 < c.iH2) :
    c.iCO < c.iTotal := by
  have := c.h_sum
  omega

end CO2ReductionFaradaic


/-! ## 36. 全固体電池のリチウムイオン輸率（t_+ = 1 による分極抑制） -/
namespace SolidStateBattery

/-- 輸率 t_+ = i_Li / (i_Li + i_anion) -/
structure Electrolyte where
  iLi    : Nat
  iAnion : Nat
  h_pos : 0 < iLi + iAnion

/-- アニオンが完全に固定化された全固体電解質（iAnion = 0）で単一イオン伝導（t_+ = 1）を達成 -/
theorem single_ion_conduction_iff_fixed_anion (e : Electrolyte) :
    e.iLi = e.iLi + e.iAnion ↔ e.iAnion = 0 := by
  omega

end SolidStateBattery


/-! ## 37. 超分子ホスト–ゲスト包接錯体のサイズ相補性 -/
namespace SupramolecularHostGuest

/-- ホスト空孔径 r_host がゲスト分子径 r_guest 以上かつ過大でない適合条件 -/
def fitsCavity (rGuest rHost margin : Nat) : Prop :=
  rGuest ≤ rHost ∧ rHost ≤ rGuest + margin

/-- 立体反発（r_host < r_guest）があるゲストは空孔内に包接されない -/
theorem too_large_guest_rejected (rGuest rHost margin : Nat)
    (h_clash : rHost < rGuest) :
    ¬ fitsCavity rGuest rHost margin := by
  unfold fitsCavity
  omega

end SupramolecularHostGuest


/-! ## 38. 分子マシン（ロタキサン）の双安定シャトリング -/
namespace RotaxaneShuttle

inductive Station where
  | SiteA | SiteB

/-- 外部刺激（pH / 光 / 酸化還元）による2サイト間の最安定状態スイッチング -/
def preferredStation (eSiteA eSiteB : Int) : Station :=
  if eSiteA < eSiteB then .SiteA else .SiteB

/-- 刺激で Site B のエネルギーが Site A を下回ると、大環状リングは Site B へシャトルする -/
theorem stimulus_switches_station (eA eB : Int) (h_flip : eB < eA) :
    preferredStation eA eB = .SiteB := by
  unfold preferredStation
  have hn : ¬ (eA < eB) := by omega
  simp [hn]

end RotaxaneShuttle


/-! ## 39. 不斉自己触媒（Soai 反応型）の非線形不斉増幅 -/
namespace ChiralAmplification

/-- エナンチオマー過剰率 ee = |D - L| / (D + L) の比較（整数比）:
    増幅が起こる条件 ee_new > ee_old -/
theorem amplification_strictly_grows (d1 l1 d2 l2 : Nat)
    (h_same_tot : d1 + l1 = d2 + l2)
    (h_d_more : d1 < d2) (h_dom : l1 < d1) :
    d1 - l1 < d2 - l2 := by
  omega

end ChiralAmplification


/-! ## 40. 光触媒のバンド整列条件（水分解の熱力学的要件） -/
namespace PhotocatalystBandAlign

/-- 伝導帯下端 E_CB が水素発生電位以下、価電子帯上端 E_VB が酸素発生電位以上 -/
structure WaterSplittingCat where
  eCB : Int
  eVB : Int
  eHER : Int
  eOER : Int
  h_red : eCB ≤ eHER
  h_ox  : eOER ≤ eVB

/-- 水分解を駆動する光触媒のバンドギャップは、常に理論水分解電圧（eOER - eHER）以上 -/
theorem bandgap_exceeds_water_splitting (c : WaterSplittingCat) :
    c.eOER - c.eHER ≤ c.eVB - c.eCB := by
  have := c.h_red
  have := c.h_ox
  omega

end PhotocatalystBandAlign


/-! ## 41. FRET（蛍光共鳴エネルギー移動）の距離 6 乗則 -/
namespace FRETEfficiency

def pow6 (r : Nat) : Nat := r * r * r * r * r * r

/-- 分子間距離が2倍になると、エネルギー移動速度 k_FRET ∝ r⁻⁶ は 1/64 に急減する -/
theorem double_distance_64x_weaker (r : Nat) :
    pow6 (2 * r) = 64 * pow6 r := by
  unfold pow6
  have h2 : (2 * r) * (2 * r) = 4 * (r * r) := by
    rw [Nat.mul_assoc, Nat.mul_left_comm r 2 r, ← Nat.mul_assoc]
  have h4 : (2 * r) * (2 * r) * (2 * r) * (2 * r) = 16 * (r * r * r * r) := by
    rw [Nat.mul_assoc ((2 * r) * (2 * r)), h2]
    rw [Nat.mul_assoc, Nat.mul_left_comm (r * r) 4 (r * r), ← Nat.mul_assoc]
    simp [Nat.mul_assoc]
  have h6 : (2 * r) * (2 * r) * (2 * r) * (2 * r) * ((2 * r) * (2 * r)) =
      64 * (r * r * r * r * (r * r)) := by
    rw [h4, h2]
    rw [Nat.mul_assoc, Nat.mul_left_comm (r * r * r * r) 4 (r * r), ← Nat.mul_assoc]
    simp [Nat.mul_assoc]
  simpa [Nat.mul_assoc] using h6

end FRETEfficiency


/-! ## 42. NMR 化学シフトと磁気遮蔽効果 -/
namespace NMRChemicalShift

/-- 共鳴磁場 B_eff = B_0 - σ · B_0（遮蔽定数 σ が大きいほど有効磁場は低下） -/
def effectiveField (B0 sigma : Int) : Int := B0 - sigma

/-- 電子供与性基などで遮蔽定数が増加すると、有効磁場は低下（高磁場シフト） -/
theorem higher_shielding_lower_eff_field (B0 s1 s2 : Int) (h : s1 < s2) :
    effectiveField B0 s2 < effectiveField B0 s1 := by
  unfold effectiveField
  omega

end NMRChemicalShift


/-! ## 43. 質量分析の同位体平均質量境界 -/
namespace MassSpecIsotope

/-- 2同位体 (m₁ < m₂) の重み付き平均質量は常に m₁ ≤ ⟨m⟩ ≤ m₂ -/
theorem mean_mass_between_isotopes (m1 m2 w1 w2 : Nat)
    (h_order : m1 ≤ m2) (h_sum : 0 < w1 + w2) :
    m1 * (w1 + w2) ≤ m1 * w1 + m2 * w2 ∧
    m1 * w1 + m2 * w2 ≤ m2 * (w1 + w2) := by
  constructor
  · rw [Nat.mul_add]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right w2 h_order) _
  · rw [Nat.mul_add]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right w1 h_order) _

end MassSpecIsotope


/-! ## 44. 結晶多形のオストワルド段階則 -/
namespace CrystalPolymorphism

/-- 準安定相 I → 中間相 II → 最安定相 III への自由エネルギー単調低下 -/
theorem ostwald_step_rule_transitive (G1 G2 G3 : Int)
    (h12 : G2 < G1) (h23 : G3 < G2) :
    G3 < G1 := by
  omega

end CrystalPolymorphism


/-! ## 45. イオン液体の非対称構造と融点低下 -/
namespace IonicLiquidViscosity

/-- 融点 T_m = ΔH_fus / ΔS_fus の比較（除算なし形式）:
    融解エンタルピー低下またはエントロピー増大で融点は厳密に低下 -/
theorem lower_lattice_enthalpy_lowers_tm (dH1 dH2 dS Tm1 Tm2 : Nat)
    (hS : 0 < dS) (h1 : Tm1 * dS = dH1) (h2 : Tm2 * dS = dH2)
    (h_drop : dH2 < dH1) :
    Tm2 < Tm1 := by
  have h : Tm2 * dS < Tm1 * dS := by rw [h2, h1]; exact h_drop
  exact (Nat.mul_lt_mul_right hS).mp h

end IonicLiquidViscosity


/-! ## 46. 酵素の競合阻害（見かけの K_m' 増大） -/
namespace EnzymeInhibition

/-- 見かけのミカエリス定数 K_m' = K_m + (K_m · [I]) / K_i（整数分子形式） -/
def apparentKmNum (Km Ki I : Nat) : Nat := Km * (Ki + I)

/-- 競合阻害剤（[I] > 0）が存在すると、見かけの K_m' は常に真の K_m を上回る -/
theorem competitive_inhibitor_raises_km (Km Ki I : Nat)
    (hKm : 0 < Km) (hI : 0 < I) :
    Km * Ki < apparentKmNum Km Ki I := by
  unfold apparentKmNum
  rw [Nat.mul_add]
  have hpos : 0 < Km * I := Nat.mul_pos hKm hI
  omega

end EnzymeInhibition


/-! ## 47. 創薬化学のリピンスキー・ルール・オブ・ファイブ -/
namespace LipinskiRuleOf5

structure DrugCandidate where
  mw    : Nat  -- 分子量 ≤ 500
  logP  : Int  -- 脂溶性 ≤ 5
  hbd   : Nat  -- 水素結合ドナー ≤ 5
  hba   : Nat  -- 水素結合アクセプター ≤ 10

def passesRuleOf5 (d : DrugCandidate) : Prop :=
  d.mw ≤ 500 ∧ d.logP ≤ 5 ∧ d.hbd ≤ 5 ∧ d.hba ≤ 10

/-- 水素結合アクセプターが 10 以下・分子量 500 以下の典型的な経口低分子候補（アスピリン等）は適合 -/
theorem aspirin_passes_ro5 :
    passesRuleOf5 ⟨180, 1, 1, 4⟩ := by
  unfold passesRuleOf5
  decide

end LipinskiRuleOf5


/-! ## 48. タンパク質–リガンド結合のエンタルピー・エントロピー補償 -/
namespace ProteinLigandBind

/-- ΔG_bind = ΔH - TΔS において、ΔH と TΔS が同量 Δ だけ変化しても ΔG_bind は厳密に不変 -/
theorem enthalpy_entropy_compensation (dH TdS delta : Int) :
    (dH + delta) - (TdS + delta) = dH - TdS := by
  omega

end ProteinLigandBind


/-! ## 49. 生分解性ポリマーの加水分解による鎖切断 -/
namespace BiodegradableHydrolysis

/-- 1回のエステル結合ランダム切断で分子鎖数は 1 本増え、平均鎖長（総モノマー数 / 鎖数）は低下 -/
theorem scission_reduces_avg_length (M n1 n2 L1 L2 : Nat)
    (h_cut : n1 < n2) (h_pos1 : 0 < n1) (h_eq1 : L1 * n1 = M) (h_eq2 : L2 * n2 = M) :
    L2 ≤ L1 := by
  by_cases h_gt : L1 < L2
  · have h_strict : L1 * n1 < L2 * n2 := by
      calc L1 * n1
        _ ≤ L1 * n2 := Nat.mul_le_mul_left _ (Nat.le_of_lt h_cut)
        _ < L2 * n2 := Nat.mul_lt_mul_of_pos_right h_gt (by omega)
    omega
  · omega

end BiodegradableHydrolysis


/-! ## 50. 直接空気回収（DAC）の最小分離仕事 -/
namespace CarbonCaptureEnergy

/-- 低濃度 CO₂（400 ppm など）ほど回収に必要な最小仕事 W_min が大きい（単調性）:
    W_min(c_low) ≥ W_min(c_high) -/
structure SeparationWork where
  workOfConc : Nat → Nat  -- 濃度(ppm) → 最小分離仕事
  h_dilute_harder : ∀ c1 c2, c1 ≤ c2 → workOfConc c2 ≤ workOfConc c1

/-- 大気濃度（400 ppm）からの DAC は火力発電排ガス（100,000 ppm）より必ず大きな最小仕事を要する -/
theorem dac_requires_more_work_than_flue_gas (sw : SeparationWork) :
    sw.workOfConc 100000 ≤ sw.workOfConc 400 :=
  sw.h_dilute_harder 400 100000 (by omega)

end CarbonCaptureEnergy


/-! ## Refinement: reusable consequences of the tolerance and yield models -/
namespace FrontierChemistry20Refinement

/-- Constructor form of the cubic-stability window, for direct reuse. -/
theorem stable_cubic_of_bounds (t100 : Nat) (hlo : 80 <= t100)
    (hhi : t100 <= 100) : PerovskiteTolerance.isStableCubic t100 :=
  ⟨hlo, hhi⟩

/-- The centre of the stability window (t = 0.90) is stable. -/
theorem stable_cubic_center : PerovskiteTolerance.isStableCubic 90 :=
  ⟨by omega, by omega⟩

/-- Stability is preserved under any tolerance value inside the window
    already known to be stable: the window has width at least 20. -/
theorem stable_cubic_window_width (t100 : Nat)
    (h : PerovskiteTolerance.isStableCubic t100) : 80 + 20 <= 100 ∧ t100 <= 100 :=
  ⟨by omega, h.2⟩

/-- The two-step yield numerator does not depend on the order of steps. -/
theorem two_step_num_comm (y1 y2 : Nat) :
    ClickChemistryYield.twoStepNum y1 y2 =
      ClickChemistryYield.twoStepNum y2 y1 :=
  Nat.mul_comm y1 y2

/-- Non-strict monotonicity of the two-step yield in each step. -/
theorem two_step_num_mono {y1 y1' y2 y2' : Nat}
    (h1 : y1 <= y1') (h2 : y2 <= y2') :
    ClickChemistryYield.twoStepNum y1 y2 <=
      ClickChemistryYield.twoStepNum y1' y2' :=
  Nat.mul_le_mul h1 h2

/-- Percentage yields give a numerator bounded by 10000 (= 100%). -/
theorem two_step_num_le_ten_thousand {y1 y2 : Nat}
    (h1 : y1 <= 100) (h2 : y2 <= 100) :
    ClickChemistryYield.twoStepNum y1 y2 <= 10000 :=
  Nat.mul_le_mul h1 h2

/-- A zero-yield first step annihilates the overall yield. -/
theorem two_step_num_zero_left (y : Nat) :
    ClickChemistryYield.twoStepNum 0 y = 0 :=
  Nat.zero_mul y

/-- A quantitative (100%) second step leaves the numerator unchanged
    up to the percentage scale factor of the first step. -/
theorem two_step_num_mul_one (y : Nat) :
    ClickChemistryYield.twoStepNum y 1 = y :=
  Nat.mul_one y

end FrontierChemistry20Refinement
