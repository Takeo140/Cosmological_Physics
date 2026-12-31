/-!
# 最先端化学・理論化学の30大テーマ：Lean 4 形式化コレクション

外部ライブラリ（Mathlib 等）に依存せず、Lean 4 コアのみでそのまま型検査できる
自己完結型の形式化コードです。物理化学・量子化学・有機化学・無機錯体・電気化学・
光化学・触媒化学・材料/MOF・高分子化学・生化学・グリーンケミストリーを網羅し、
全30テーマに `sorry` なしの完全証明を収録しています。

検証方法:
  - ローカル環境: `lean FrontierChemistry30.lean`
  - ブラウザ環境: https://live.lean-lang.org/ に貼り付けて実行
-/

/-! ## 1. 化学平衡とギブズ自由エネルギー（ΔG = ΔH - TΔS と自発性） -/
namespace ChemEquilibrium

structure ReactionThermo where
  dH : Int  -- 反応エンタルピー ΔH
  dS : Int  -- 反応エントロピー ΔS

def gibbs (r : ReactionThermo) (T : Int) : Int := r.dH - T * r.dS

/-- 発熱・エントロピー増大反応（ΔH < 0, ΔS > 0）はあらゆる正の温度で自発的に進行 -/
theorem exergonic_all_temperatures (r : ReactionThermo) (T : Int)
    (hH : r.dH < 0) (hS : 0 < r.dS) (hT : 0 < T) :
    gibbs r T < 0 := by
  unfold gibbs
  have hTS : 0 < T * r.dS := Int.mul_pos hT hS
  omega

/-- 吸熱・エントロピー減少反応（ΔH > 0, ΔS < 0）はいかなる正の温度でも非自発 -/
theorem endergonic_never_spontaneous (r : ReactionThermo) (T : Int)
    (hH : 0 < r.dH) (hS : r.dS < 0) (hT : 0 < T) :
    0 < gibbs r T := by
  unfold gibbs
  have hTS : T * r.dS < 0 := by
    have hpos : 0 < T * (-r.dS) := Int.mul_pos hT (by omega)
    rw [Int.mul_neg] at hpos
    omega
  omega

end ChemEquilibrium


/-! ## 2. アレニウス活性化障壁と触媒効果 -/
namespace ArrheniusKinetics

structure BarrierPath where
  E_reactant : Int
  E_ts       : Int
  h_pos : E_reactant ≤ E_ts

def activationEnergy (p : BarrierPath) : Int := p.E_ts - p.E_reactant

/-- 触媒が遷移状態を安定化すると、活性化エネルギー障壁が厳密に低下する -/
theorem catalyst_lowers_barrier (uncat cat : BarrierPath)
    (h_same_r : cat.E_reactant = uncat.E_reactant)
    (h_stab   : cat.E_ts < uncat.E_ts) :
    activationEnergy cat < activationEnergy uncat := by
  unfold activationEnergy
  omega

end ArrheniusKinetics


/-! ## 3. マーカス電子移動理論（正常領域と逆転領域） -/
namespace MarcusTheory

def sq (x : Int) : Int := Int.ofNat (x.natAbs * x.natAbs)

theorem sq_nonneg (x : Int) : 0 ≤ sq x := Int.natCast_nonneg _

theorem sq_pos_of_ne (x : Int) (h : x ≠ 0) : 0 < sq x := by
  unfold sq
  have habs : 0 < x.natAbs := by omega
  have hmul : 0 < x.natAbs * x.natAbs := Nat.mul_pos habs habs
  omega

/-- マーカス活性化エネルギー分子: (ΔG + λ)²（分母 4λ > 0 を除いた整数形式） -/
def barrierNum (lambda dG : Int) : Int := sq (dG + lambda)

/-- 活性化レス電子移動：ΔG = -λ で活性化障壁が厳密に 0（最大速度） -/
theorem barrierless_at_reorganization (lambda : Int) :
    barrierNum lambda (-lambda) = 0 := by
  unfold barrierNum sq
  simp

/-- マーカス逆転領域：駆動力が大きすぎる（ΔG < -λ）と、再び活性化障壁が厳密に上昇する -/
theorem inverted_region_positive_barrier (lambda dG : Int) (h_inv : dG < -lambda) :
    0 < barrierNum lambda dG := by
  unfold barrierNum
  exact sq_pos_of_ne (dG + lambda) (by omega)

end MarcusTheory


/-! ## 4. ベル・エヴァンズ・ポランニー（BEP）関係 -/
namespace BellEvansPolanyi

/-- E_a = E_0 + α · ΔH（α ∈ [0, 1] の整数比スケール α = a / D） -/
structure BEPModel where
  E0 : Int
  a  : Int
  D  : Int
  h_a_pos : 0 < a
  h_a_le  : a ≤ D

def scaledEa (m : BEPModel) (dH : Int) : Int := m.D * m.E0 + m.a * dH

/-- より発熱的な反応（ΔH₁ < ΔH₂）ほど活性化障壁は低くなる -/
theorem more_exothermic_lower_barrier (m : BEPModel) (dH1 dH2 : Int) (h : dH1 < dH2) :
    scaledEa m dH1 < scaledEa m dH2 := by
  unfold scaledEa
  have hm : m.a * dH1 < m.a * dH2 := Int.mul_lt_mul_of_pos_left h m.h_a_pos
  omega

end BellEvansPolanyi


/-! ## 5. ミカエリス・メンテン酵素反応速度論 -/
namespace EnzymeMichaelisMenten

/-- v = V_max · [S] / (K_m + [S]) を除算なし関係で表現 -/
structure MMState where
  Vmax : Nat
  Km   : Nat
  S    : Nat
  v    : Nat
  h_Km_pos   : 0 < Km
  h_Vmax_pos : 0 < Vmax
  h_eq       : v * (Km + S) = Vmax * S

/-- 任意の基質濃度で反応速度は常に最大速度 V_max 未満（酵素飽和の限界） -/
theorem velocity_strictly_below_vmax (st : MMState) :
    st.v < st.Vmax := by
  have h_lt : st.v * (st.Km + st.S) < st.Vmax * (st.Km + st.S) := by
    rw [st.h_eq]
    have h_pos : 0 < st.Vmax * st.Km := Nat.mul_pos st.h_Vmax_pos st.h_Km_pos
    rw [Nat.mul_add]
    omega
  exact (Nat.mul_lt_mul_right (by have := st.h_Km_pos; omega)).mp h_lt

/-- 半飽和点 [S] = K_m において v = V_max / 2（2v = V_max） -/
theorem half_saturation_at_Km (st : MMState) (h_half : st.S = st.Km) :
    2 * st.v = st.Vmax := by
  have h := st.h_eq
  rw [h_half] at h
  have h1 : st.Km * (2 * st.v) = st.Km * st.Vmax := by
    have hl : st.Km * (2 * st.v) = st.v * (st.Km + st.Km) := by
      rw [Nat.mul_add, Nat.two_mul, Nat.mul_add, Nat.mul_comm st.Km st.v]
    rw [hl, h, Nat.mul_comm]
  exact Nat.eq_of_mul_eq_mul_left st.h_Km_pos h1

end EnzymeMichaelisMenten


/-! ## 6. アロステリック協同性とヒル係数のスイッチング -/
namespace AllostericHill

def pow : Nat → Nat → Nat
  | _, 0     => 1
  | x, n + 1 => x * pow x n

/-- 協同性（Hill 係数 n ≥ 2）は高濃度側（x > 1）で非協同的応答（n = 1）を厳密に上回る -/
theorem positive_cooperativity_amplifies (x : Nat) (hx : 2 ≤ x) :
    x < pow x 2 := by
  simp only [pow, Nat.mul_one]
  have h : 1 * x < x * x := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  simpa using h

end AllostericHill


/-! ## 7. 酸塩基平衡と緩衝溶液（ヘンダーソン–ハッセルバルヒ） -/
namespace AcidBaseBuffer

/-- 緩衝容量は塩と酸の比 [A⁻] = [HA]（pH = pKa）で最大となる離散モデル:
    Capacity ∝ [A⁻] · [HA]（総濃度 C = [A⁻] + [HA] 固定） -/
def bufferCap (C ha : Int) : Int := ha * (C - ha)

/-- 総濃度 C = 2m のとき、等モル点 ha = m（pH = pKa）で緩衝能が最大 -/
theorem buffer_max_at_pKa (m ha : Int) :
    bufferCap (2 * m) ha ≤ bufferCap (2 * m) m := by
  unfold bufferCap
  have h_diff : m * (2 * m - m) - ha * (2 * m - ha) =
      Int.ofNat ((m - ha).natAbs * (m - ha).natAbs) := by
    have h_alg : m * (2 * m - m) - ha * (2 * m - ha) = (m - ha) * (m - ha) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
      rw [Int.mul_comm ha m]
      omega
    have h_abs : (m - ha) * (m - ha) = Int.ofNat ((m - ha).natAbs * (m - ha).natAbs) := by
      cases h : m - ha with
      | ofNat k => rfl
      | negSucc k => rfl
    rw [h_alg, h_abs]
  have h_nn : 0 ≤ Int.ofNat ((m - ha).natAbs * (m - ha).natAbs) := Int.natCast_nonneg _
  omega

end AcidBaseBuffer


/-! ## 8. ネルンスト式と電池起電力（ΔG = -nFE） -/
namespace NernstElectrochem

structure Cell where
  n : Int  -- 移動電子数
  F : Int  -- ファラデー定数
  E : Int  -- 起電力（電圧）
  h_n_pos : 0 < n
  h_F_pos : 0 < F

def deltaG (c : Cell) : Int := -(c.n * c.F * c.E)

/-- 正の起電力（E > 0）は自発放電（ΔG < 0）と厳密に同値 -/
theorem positive_emf_iff_spontaneous (c : Cell) :
    0 < c.E ↔ deltaG c < 0 := by
  unfold deltaG
  have hnF : 0 < c.n * c.F := Int.mul_pos c.h_n_pos c.h_F_pos
  constructor
  · intro hE
    have hpos : 0 < c.n * c.F * c.E := Int.mul_pos hnF hE
    omega
  · intro hdG
    have hpos : 0 < c.n * c.F * c.E := by omega
    by_cases hE : 0 < c.E
    · exact hE
    · have hle : c.n * c.F * c.E ≤ 0 :=
        Int.mul_nonpos_of_nonneg_of_nonpos (by omega) (by omega)
      omega

end NernstElectrochem


/-! ## 9. バトラー・ボルマー過電圧とエネルギー損失 -/
namespace ButlerVolmer

/-- 電解プロセスでは印加電圧 V_app = E_eq + η_a + η_c + I·R_ohm -/
structure Electrolyzer where
  E_eq  : Int  -- 熱力学的平衡分解電圧
  eta_a : Int  -- アノード過電圧
  eta_c : Int  -- カソード過電圧
  iR    : Int  -- オーム損
  h_a_nn  : 0 ≤ eta_a
  h_c_nn  : 0 ≤ eta_c
  h_iR_nn : 0 ≤ iR

def appliedVoltage (e : Electrolyzer) : Int :=
  e.E_eq + e.eta_a + e.eta_c + e.iR

/-- 実際の印加電圧は常に平衡分解電圧以上 -/
theorem overpotential_increases_voltage (e : Electrolyzer) :
    e.E_eq ≤ appliedVoltage e := by
  unfold appliedVoltage
  have := e.h_a_nn
  have := e.h_c_nn
  have := e.h_iR_nn
  omega

end ButlerVolmer


/-! ## 10. 光化学シュタルク–アインシュタイン法則と量子収率上限 -/
namespace PhotochemStarkEinstein

structure PrimaryPhotoreaction where
  absorbedPhotons : Nat
  reactedMolecules : Nat
  h_pos : 0 < absorbedPhotons
  /-- 1光子は高々1分子を一次励起（シュタルク–アインシュタイン則） -/
  h_stark_einstein : reactedMolecules ≤ absorbedPhotons

/-- 一次光反応の量子収率 Φ = reacted / absorbed ≤ 1（除算なし形式） -/
theorem primary_quantum_yield_le_one (r : PrimaryPhotoreaction) :
    r.reactedMolecules ≤ 1 * r.absorbedPhotons := by
  simpa using r.h_stark_einstein

/-- 光子エネルギー E_photon ≥ E_gap でないと光励起は起きない -/
theorem threshold_excitation (E_photon E_gap : Nat) (h_below : E_photon < E_gap) :
    ¬ (E_gap ≤ E_photon) := by
  omega

end PhotochemStarkEinstein


/-! ## 11. ヤブロンスキー図と TADF（熱活性化遅延蛍光）条件 -/
namespace JablonskiISC

/-- 一重項–三重項エネルギー差 ΔE_ST = E_S1 - E_T1 が熱エネルギー閾値以下なら rISC が活性化 -/
def enablesTADF (E_S1 E_T1 thermalCap : Nat) : Prop :=
  E_T1 ≤ E_S1 ∧ E_S1 - E_T1 ≤ thermalCap

/-- 小さい ΔE_ST を持つ分子設計は TADF 発光の必要条件を満たす -/
theorem tadf_monotonic_in_gap (E_S1 E_T1 E_T1' cap : Nat)
    (h_orig : enablesTADF E_S1 E_T1 cap)
    (h_raise : E_T1 ≤ E_T1')
    (h_order : E_T1' ≤ E_S1) :
    enablesTADF E_S1 E_T1' cap := by
  unfold enablesTADF at *
  omega

end JablonskiISC


/-! ## 12. キラリティとラセミ混合物の光学活性相殺 -/
namespace ChiralityEnantiomer

/-- 鏡像異性体の比旋光度：α(L) = -α(D) -/
def netRotation (alphaD concD concL : Int) : Int :=
  alphaD * concD + (-alphaD) * concL

/-- ラセミ混合物（concD = concL）では正味旋光度が厳密にゼロ -/
theorem racemate_zero_rotation (alphaD c : Int) :
    netRotation alphaD c c = 0 := by
  unfold netRotation
  rw [Int.neg_mul]
  omega

/-- エナンチオマー過剰（concD > concL, α_D > 0）なら正味の正の旋光性を示す -/
theorem excess_enantiomer_active (alphaD concD concL : Int)
    (ha : 0 < alphaD) (hex : concL < concD) :
    0 < netRotation alphaD concD concL := by
  unfold netRotation
  rw [Int.neg_mul]
  have : alphaD * concL < alphaD * concD := Int.mul_lt_mul_of_pos_left hex ha
  omega

end ChiralityEnantiomer


/-! ## 13. ウッドワード・ホフマン則（電子環状反応の立体選択性） -/
namespace WoodwardHoffmann

inductive Mode where
  | Conrotatory   -- 同旋的
  | Disrotatory   -- 逆旋的

/-- 熱条件での π 電子数 e に対する立体選択性（4n+2 → 逆旋的, 4n → 同旋的） -/
def thermalMode (e : Nat) : Mode :=
  if e % 4 = 2 then .Disrotatory else .Conrotatory

/-- 4n+2 π電子系（例：6π ヘキサトリエン閉環）は熱的に逆旋的 -/
theorem huckel_4n_plus_2_disrotatory (n : Nat) :
    thermalMode (4 * n + 2) = .Disrotatory := by
  unfold thermalMode
  have h : (4 * n + 2) % 4 = 2 := by omega
  simp [h]

/-- 4n π電子系（例：4π ブタジエン閉環）は熱的に同旋的 -/
theorem anti_4n_conrotatory (n : Nat) :
    thermalMode (4 * n) = .Conrotatory := by
  unfold thermalMode
  have h : (4 * n) % 4 = 0 := by omega
  simp [h]

end WoodwardHoffmann


/-! ## 14. ヒュッケル則（芳香族性と反芳香族性の排反分類） -/
namespace HuckelAromaticity

def isAromatic (piElectrons : Nat) : Prop := ∃ n, piElectrons = 4 * n + 2
def isAntiAromatic (piElectrons : Nat) : Prop := ∃ n, piElectrons = 4 * n

/-- 芳香族（4n+2）と反芳香族（4n）は決して同時には成り立たない -/
theorem aromatic_disjoint_antiaromatic (e : Nat) :
    ¬ (isAromatic e ∧ isAntiAromatic e) := by
  intro ⟨⟨n1, h1⟩, ⟨n2, h2⟩⟩
  omega

/-- ベンゼン（6π電子）は芳香族 -/
theorem benzene_is_aromatic : isAromatic 6 := ⟨1, rfl⟩

end HuckelAromaticity


/-! ## 15. ハモンドの仮説（遷移状態構造の近接性） -/
namespace HammondPostulate

inductive TSCharacter where
  | ReactantLike  -- 早い遷移状態
  | ProductLike   -- 遅い遷移状態

def classifyTS (E_r E_p : Int) : TSCharacter :=
  if E_p < E_r then .ReactantLike else .ProductLike

/-- 発熱反応（E_p < E_r）は反応物類似の早い遷移状態を持つ -/
theorem exothermic_early_ts (E_r E_p : Int) (h : E_p < E_r) :
    classifyTS E_r E_p = .ReactantLike := by
  unfold classifyTS
  simp [h]

/-- 吸熱反応（E_r ≤ E_p）は生成物類似の遅い遷移状態を持つ -/
theorem endothermic_late_ts (E_r E_p : Int) (h : E_r ≤ E_p) :
    classifyTS E_r E_p = .ProductLike := by
  unfold classifyTS
  have hn : ¬ (E_p < E_r) := by omega
  simp [hn]

end HammondPostulate


/-! ## 16. カーティン–ハメット原理 -/
namespace CurtinHammett

/-- 急速平衡にある2配座 A ⇄ B から生成物 P_A, P_B を与える系 -/
structure RapidEquilibrium where
  G_A   : Int
  G_B   : Int
  G_TSA : Int
  G_TSB : Int

/-- 有効活性化障壁差 ΔΔG‡ は基底状態エネルギー G_A, G_B に依らず遷移状態差のみで決まる -/
theorem product_ratio_depends_only_on_ts (r : RapidEquilibrium) (G_A' G_B' : Int) :
    ({ r with G_A := G_A', G_B := G_B' }.G_TSB - { r with G_A := G_A', G_B := G_B' }.G_TSA) =
    r.G_TSB - r.G_TSA := rfl

end CurtinHammett


/-! ## 17. 反応選択性と ΔΔG‡ の符号判定 -/
namespace Selectivity

/-- 遷移状態エネルギーが低い経路が常に速度論的主生成物となる -/
def favorsPathA (G_TSA G_TSB : Int) : Prop := G_TSA < G_TSB

theorem lower_ts_prevails_irreflexive (G : Int) : ¬ favorsPathA G G := by
  unfold favorsPathA; omega

theorem lower_ts_asymmetric (G1 G2 : Int) (h : favorsPathA G1 G2) :
    ¬ favorsPathA G2 G1 := by
  unfold favorsPathA at *; omega

end Selectivity


/-! ## 18. 結晶場安定化エネルギー（高スピン vs 低スピン転移） -/
namespace CrystalFieldCFSE

/-- 配位子場分裂エネルギー Δ_o と電子対生成エネルギー P によるスピン状態判定 -/
inductive SpinState where
  | HighSpin
  | LowSpin

def chooseSpin (deltaO pairingP : Int) : SpinState :=
  if pairingP < deltaO then .LowSpin else .HighSpin

/-- 強配位子場（Δ_o > P）は低スピン錯体を与える -/
theorem strong_field_low_spin (dO P : Int) (h : P < dO) :
    chooseSpin dO P = .LowSpin := by
  unfold chooseSpin; simp [h]

/-- 弱配位子場（Δ_o ≤ P）は高スピン錯体を与える -/
theorem weak_field_high_spin (dO P : Int) (h : dO ≤ P) :
    chooseSpin dO P = .HighSpin := by
  unfold chooseSpin
  have hn : ¬ (P < dO) := by omega
  simp [hn]

end CrystalFieldCFSE


/-! ## 19. フントの規則とスピン多重度最大化 -/
namespace HundRuleSpin

/-- 未対電子数 u に対するスピン多重度 2S + 1 = u + 1 -/
def multiplicity (unpaired : Nat) : Nat := unpaired + 1

/-- 未対電子を増やす配置ほどスピン多重度が厳密に大きい -/
theorem more_unpaired_higher_multiplicity (u1 u2 : Nat) (h : u1 < u2) :
    multiplicity u1 < multiplicity u2 := by
  unfold multiplicity; omega

end HundRuleSpin


/-! ## 20. 多孔性材料（MOF）のラングミュア吸着飽和則 -/
namespace MOFAdsorptionLangmuir

/-- 被覆率 θ = K·P / (1 + K·P) を除算なし関係で表現 -/
structure LangmuirState where
  KP : Nat
  thetaNum : Nat
  thetaDen : Nat
  h_den : thetaDen = 1 + KP
  h_num : thetaNum = KP

/-- いかなる圧力でも単分子層吸着の被覆率は常に 100% 未満 -/
theorem coverage_strictly_below_one (s : LangmuirState) :
    s.thetaNum < s.thetaDen := by
  rw [s.h_num, s.h_den]; omega

end MOFAdsorptionLangmuir


/-! ## 21. 高分子溶液のフローリー・ハギンズ相分離（χ パラメータ） -/
namespace FloryHugginsPolymer

/-- 混合エンタルピー項 ΔH_mix ∝ χ · φ₁ · φ₂ -/
def mixingEnthalpy (chi phi1 phi2 : Int) : Int := chi * phi1 * phi2

/-- 貧溶媒（χ > 0）では混合が吸熱的となり相分離傾向が強まる -/
theorem poor_solvent_endothermic (chi phi1 phi2 : Int)
    (hchi : 0 < chi) (hp1 : 0 < phi1) (hp2 : 0 < phi2) :
    0 < mixingEnthalpy chi phi1 phi2 := by
  unfold mixingEnthalpy
  exact Int.mul_pos (Int.mul_pos hchi hp1) hp2

end FloryHugginsPolymer


/-! ## 22. カロザースの逐次重合度（転換率と分子量） -/
namespace PolymerDegreeCarothers

/-- 数平均重合度 DP_n = 1 / (1 - p) を整数関係 DP * (q - p) = q で表現 -/
structure Carothers where
  p  : Nat  -- 反応転換率の分子
  q  : Nat  -- 分母（100% に対応）
  dp : Nat  -- 平均重合度
  h_lt : p < q
  h_eq : dp * (q - p) = q

/-- 転換率が上昇するほど重合度は単調に増加する -/
theorem higher_conversion_higher_dp (c1 c2 : Carothers)
    (h_same_q : c1.q = c2.q) (h_conv : c1.p < c2.p) :
    c1.dp < c2.dp := by
  have h1 : c1.dp * (c1.q - c1.p) = c2.dp * (c1.q - c2.p) := by
    rw [c1.h_eq, h_same_q, ← c2.h_eq]
  have h_gap : c1.q - c2.p < c1.q - c1.p := by
    have := c2.h_lt; omega
  by_cases h_le : c2.dp ≤ c1.dp
  · have h_dp1_pos : 0 < c1.dp := by
      by_cases h0 : c1.dp = 0
      · have heq1 := c1.h_eq; rw [h0, Nat.zero_mul] at heq1; have := c1.h_lt; omega
      · omega
    have h_strict : c2.dp * (c1.q - c2.p) < c1.dp * (c1.q - c1.p) := by
      calc c2.dp * (c1.q - c2.p)
        _ ≤ c1.dp * (c1.q - c2.p) := Nat.mul_le_mul_right _ h_le
        _ < c1.dp * (c1.q - c1.p) := Nat.mul_lt_mul_of_pos_left h_gap h_dp1_pos
    omega
  · omega

end PolymerDegreeCarothers


/-! ## 23. X線回折のブラッグの法則 -/
namespace BraggDiffraction

/-- 2 d sinθ = n λ（整数スケール: twoD * sinT = n * lambda） -/
theorem higher_order_needs_larger_spacing (twoD sinT n1 n2 lam : Nat)
    (h_lam : 0 < lam) (h_sin : 0 < sinT)
    (h1 : twoD * sinT = n1 * lam) (h2 : n1 < n2) :
    twoD * sinT < n2 * lam := by
  rw [h1]
  exact Nat.mul_lt_mul_of_pos_right h2 h_lam

end BraggDiffraction


/-! ## 24. ベール–ランベルトの吸光法則 -/
namespace BeerLambert

def absorbance (eps pathLen conc : Int) : Int := eps * pathLen * conc

/-- 2成分系の吸光度加法性：A(c₁ + c₂) = A(c₁) + A(c₂) -/
theorem absorbance_additive (eps l c1 c2 : Int) :
    absorbance eps l (c1 + c2) = absorbance eps l c1 + absorbance eps l c2 := by
  unfold absorbance
  exact Int.mul_add (eps * l) c1 c2

end BeerLambert


/-! ## 25. ヘスの法則（反応エンタルピーの経路非依存性） -/
namespace HessLawEnthalpy

/-- 状態関数 H に対する 2段階経路 A → B → C のエンタルピー変化の和は直接経路 A → C に等しい -/
theorem hess_law (H_A H_B H_C : Int) :
    (H_B - H_A) + (H_C - H_B) = H_C - H_A := by
  omega

end HessLawEnthalpy


/-! ## 26. 化学量論と原子数保存則 -/
namespace StoichiometryConservation

structure AtomCount where
  C : Nat
  H : Nat
  O : Nat

def addAtoms (a b : AtomCount) : AtomCount :=
  ⟨a.C + b.C, a.H + b.H, a.O + b.O⟩

def scaleAtoms (k : Nat) (a : AtomCount) : AtomCount :=
  ⟨k * a.C, k * a.H, k * a.O⟩

/-- メタン燃焼 CH₄ + 2 O₂ → CO₂ + 2 H₂O における C, H, O の厳密な原子数保存 -/
theorem methane_combustion_balanced :
    addAtoms ⟨1, 4, 0⟩ (scaleAtoms 2 ⟨0, 0, 2⟩) =
    addAtoms ⟨1, 0, 2⟩ (scaleAtoms 2 ⟨0, 2, 1⟩) := by
  rfl

end StoichiometryConservation


/-! ## 27. オストワルド熟成とギブズ–トムソン効果 -/
namespace OstwaldRipening

/-- 粒子径 r が小さいほど表面化学ポテンシャル（溶解度）が高い: μ(r) = μ₀ + γ / r -/
def higherChemicalPotential (r1 r2 : Nat) : Prop := r1 < r2

/-- 物質拡散は化学ポテンシャルの高い小粒子から大粒子へと不可逆的に進む -/
theorem ripening_direction_strict (rSmall rLarge : Nat) (h : rSmall < rLarge) :
    higherChemicalPotential rSmall rLarge ∧ ¬ higherChemicalPotential rLarge rSmall := by
  unfold higherChemicalPotential
  omega

end OstwaldRipening


/-! ## 28. DNA 塩基対のワトソン–クリック相補性と Tm 上昇 -/
namespace DNABasePairing

/-- GC 対は水素結合 3 本、AT 対は水素結合 2 本 -/
def hydrogenBonds (atPairs gcPairs : Nat) : Nat :=
  2 * atPairs + 3 * gcPairs

/-- 塩基対総数 N 固定のとき、AT を GC に置換すると水素結合数（熱安定性）が厳密に増加 -/
theorem gc_substitution_increases_bonds (atPairs gcPairs : Nat) (h_at : 1 ≤ atPairs) :
    hydrogenBonds atPairs gcPairs < hydrogenBonds (atPairs - 1) (gcPairs + 1) := by
  unfold hydrogenBonds
  omega

end DNABasePairing


/-! ## 29. タンパク質の二状態熱変性と融解温度 Tm -/
namespace ProteinDenaturation

/-- 二状態モデルにおける ΔG(T) = ΔH - TΔS と融解温度 Tm -/
structure TwoStateProtein where
  dH : Int
  dS : Int
  Tm : Int
  h_dS_pos : 0 < dS
  h_Tm_def : dH = Tm * dS

def deltaG (p : TwoStateProtein) (T : Int) : Int := p.dH - T * p.dS

/-- 融解温度 T = Tm で折畳み状態と変性状態が厳密に平衡（ΔG = 0） -/
theorem equilibrium_at_Tm (p : TwoStateProtein) :
    deltaG p p.Tm = 0 := by
  unfold deltaG
  rw [p.h_Tm_def]
  omega

/-- Tm より高温では変性が自発的（ΔG < 0） -/
theorem unfolds_above_Tm (p : TwoStateProtein) (T : Int) (h : p.Tm < T) :
    deltaG p T < 0 := by
  unfold deltaG
  rw [p.h_Tm_def]
  have hm : p.Tm * p.dS < T * p.dS := Int.mul_lt_mul_of_pos_right h p.h_dS_pos
  omega

end ProteinDenaturation


/-! ## 30. グリーンケミストリーの原子経済（Atom Economy） -/
namespace GreenAtomEconomy

/-- 原子経済（% 分子）= 目的生成物質量 / 全反応物質量 -/
structure Synthesis where
  massProduct   : Nat
  massByproduct : Nat
  h_total_pos   : 0 < massProduct + massByproduct

/-- 付加反応など副生成物ゼロの合成でのみ原子経済が 100%（生成物 = 全反応物）を達成する -/
theorem ideal_atom_economy_iff_no_byproduct (s : Synthesis) :
    s.massProduct = s.massProduct + s.massByproduct ↔ s.massByproduct = 0 := by
  omega

end GreenAtomEconomy


/-! ## Refinement: reusable consequences of the Gibbs, barrier and Huckel models -/
namespace FrontierChemistry30Refinement

/-- At zero temperature the Gibbs energy reduces to the enthalpy. -/
theorem gibbs_zero_temp (r : ChemEquilibrium.ReactionThermo) :
    ChemEquilibrium.gibbs r 0 = r.dH := by
  simp [ChemEquilibrium.gibbs]

/-- Raising the temperature by one unit lowers the Gibbs energy by
    exactly the reaction entropy: the discrete form of dG/dT = -dS. -/
theorem gibbs_succ_temp (r : ChemEquilibrium.ReactionThermo) (T : Int) :
    ChemEquilibrium.gibbs r (T + 1) = ChemEquilibrium.gibbs r T - r.dS := by
  unfold ChemEquilibrium.gibbs
  rw [Int.add_mul, Int.one_mul]
  omega

/-- An entropy-increasing reaction becomes no less spontaneous when
    heated by one unit. -/
theorem gibbs_antitone_step (r : ChemEquilibrium.ReactionThermo) (T : Int)
    (hS : 0 <= r.dS) :
    ChemEquilibrium.gibbs r (T + 1) <= ChemEquilibrium.gibbs r T := by
  rw [gibbs_succ_temp]
  omega

/-- Activation energies are always nonnegative. -/
theorem activation_energy_nonneg (p : ArrheniusKinetics.BarrierPath) :
    0 <= ArrheniusKinetics.activationEnergy p := by
  unfold ArrheniusKinetics.activationEnergy
  have h := p.h_pos
  omega

/-- Naphthalene (10 pi electrons) satisfies the Huckel 4n+2 rule. -/
theorem naphthalene_aromatic : HuckelAromaticity.isAromatic 10 :=
  ⟨2, rfl⟩

/-- Adding four pi electrons preserves Huckel aromaticity. -/
theorem aromatic_add_four {e : Nat} (h : HuckelAromaticity.isAromatic e) :
    HuckelAromaticity.isAromatic (e + 4) := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n + 1, by omega⟩

/-- Every Huckel-aromatic pi-electron count is even. -/
theorem aromatic_even {e : Nat} (h : HuckelAromaticity.isAromatic e) :
    ∃ k : Nat, e = 2 * k := by
  obtain ⟨n, hn⟩ := h
  exact ⟨2 * n + 1, by omega⟩

end FrontierChemistry30Refinement
