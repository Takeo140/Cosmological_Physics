License Apache-2.0 Takeo Yamamoto
/-!
# 現代科学・理論物理学の10大ビッグアイデア：Lean 4 形式化コレクション

外部ライブラリ（Mathlib 等）に依存せず、Lean 4 コアのみでそのまま型検査できる
自己完結型の形式化コードです。各テーマについて：
  1. 基本構造（公理・前提条件）
  2. 主要定理（`sorry` なしの完全証明）
を定義しています。

検証方法:
  - ローカル環境: `lean BigIdeasPhysics.lean`
  - ブラウザ環境: https://live.lean-lang.org/ に貼り付けて実行
-/

/-!
## 1. 情報熱力学とランダウアーの原理（情報とエネルギーの等価性）
-/
namespace Landauer

/-- 1ビットを定数状態（false）にリセットする不可逆操作 -/
def eraseBit (_ : Bool) : Bool := false

/-- 単射性の定義 -/
def Injective {α β : Type} (f : α → β) : Prop :=
  ∀ x y, f x = f y → x = y

/-- リセット操作は不可逆（単射ではない）：異なる2入力が同一出力に潰れる -/
theorem eraseBit_not_injective : ¬ Injective eraseBit := by
  intro h_inj
  have h : eraseBit true = eraseBit false := rfl
  have h_eq : true = false := h_inj true false h
  cases h_eq

/-- 情報消去プロセスと散逸熱のモデル（エネルギー単位は整数スケール） -/
structure ErasureProcess where
  kT_ln2 : Int
  bitsErased : Nat
  heatDissipated : Int
  h_temp_pos : 0 < kT_ln2
  /-- ランダウアーの原理（公理）：消去ビット数に比例した最小散逸熱 -/
  h_landauer : kT_ln2 * Int.ofNat bitsErased ≤ heatDissipated

/-- 1ビット以上の情報を消去すると、必ず正の熱が発生する -/
theorem erasure_dissipates_positive_heat (p : ErasureProcess) (h : 1 ≤ p.bitsErased) :
    0 < p.heatDissipated := by
  have h1 : 1 ≤ Int.ofNat p.bitsErased := by omega
  have h2 : p.kT_ln2 * 1 ≤ p.kT_ln2 * Int.ofNat p.bitsErased :=
    Int.mul_le_mul_of_nonneg_left h1 (by omega)
  have h3 : p.kT_ln2 ≤ p.heatDissipated := by
    rw [Int.mul_one] at h2
    exact Int.le_trans h2 p.h_landauer
  omega

/-- 可逆計算（消去ビット数 = 0）の下限は 0 -/
theorem reversible_bound_zero (kT_ln2 : Int) :
    kT_ln2 * Int.ofNat 0 = 0 := by
  simp

/-- 消去熱の下限の加法性：m ビット消去と n ビット消去の和は m + n ビット消去に等しい -/
theorem landauer_bound_additive (kT_ln2 : Int) (m n : Nat) :
    kT_ln2 * Int.ofNat m + kT_ln2 * Int.ofNat n = kT_ln2 * Int.ofNat (m + n) := by
  rw [← Int.mul_add]
  congr 1

end Landauer


/-!
## 2. 相転移と臨界現象・くりこみ群（ミクロからマクロへの普遍性）
-/
namespace Renormalization

/-- くりこみ群変換 R の n 回反復 -/
def iterateRG {Space : Type} (R : Space → Space) : Nat → Space → Space
  | 0,     K => K
  | n + 1, K => R (iterateRG R n K)

/-- RG不動点の定義 -/
def IsFixedPoint {Space : Type} (R : Space → Space) (K : Space) : Prop :=
  R K = K

/-- 不動点は何度くりこみ群変換をかけても不変 -/
theorem fixed_point_invariant {Space : Type} (R : Space → Space) (K : Space)
    (hfp : IsFixedPoint R K) : ∀ n : Nat, iterateRG R n K = K
  | 0     => rfl
  | n + 1 => by
      simp [iterateRG, fixed_point_invariant R K hfp n, hfp]

/-- RG不変なマクロ観測量は、変換回数 n に依存しない -/
theorem rg_observable_invariant {Space Obs : Type}
    (R : Space → Space) (obs : Space → Obs)
    (h_inv : ∀ K, obs (R K) = obs K) :
    ∀ n K, obs (iterateRG R n K) = obs K
  | 0,     _ => rfl
  | n + 1, K => by
      simp [iterateRG, h_inv, rg_observable_invariant R obs h_inv n K]

/-- 普遍性定理：異なる2つのミクロ系 K₁, K₂ が同じ固定点 K* へ流れるなら、
    あらゆるRG不変なマクロ観測量（臨界指数など）が完全に一致する -/
theorem universality_class {Space Obs : Type}
    (R : Space → Space) (obs : Space → Obs)
    (h_inv : ∀ K, obs (R K) = obs K)
    (K1 K2 K_star : Space) (n1 n2 : Nat)
    (h1 : iterateRG R n1 K1 = K_star)
    (h2 : iterateRG R n2 K2 = K_star) :
    obs K1 = obs K2 := by
  have eq1 : obs K1 = obs K_star := by
    rw [← h1]
    exact (rg_observable_invariant R obs h_inv n1 K1).symm
  have eq2 : obs K2 = obs K_star := by
    rw [← h2]
    exact (rg_observable_invariant R obs h_inv n2 K2).symm
  rw [eq1, eq2]

end Renormalization


/-!
## 3. 非平衡統計力学と散逸構造（生命の自己組織化）
-/
namespace DissipativeStructure

/-- 熱力学開放系（プリゴジンのエントロピー収支 dS = dS_i + dS_e） -/
structure OpenSystem where
  /-- 系内部の不可逆過程によるエントロピー生成 d_i S -/
  dS_i : Int
  /-- 外部環境とのエントロピー流 d_e S -/
  dS_e : Int
  /-- 熱力学第二法則：内部エントロピー生成は常に非負 -/
  h_second_law : 0 ≤ dS_i

/-- 全エントロピー変化 dS = d_i S + d_e S -/
def dS_total (sys : OpenSystem) : Int :=
  sys.dS_i + sys.dS_e

/-- 孤立系ではエントロピーが減少できない（自発的な秩序形成は不可能） -/
theorem isolated_cannot_self_organize (sys : OpenSystem) (h_iso : sys.dS_e = 0) :
    0 ≤ dS_total sys := by
  unfold dS_total
  have := sys.h_second_law
  omega

/-- 自己組織化（dS < 0）が起きるためには、必ず外部へ負のエントロピー流（エントロピー排出）が必要 -/
theorem order_requires_entropy_export (sys : OpenSystem) (h_ord : dS_total sys < 0) :
    sys.dS_e < 0 := by
  unfold dS_total at h_ord
  have := sys.h_second_law
  omega

/-- 非平衡定常状態（dS = 0）では、内部生成と外部排出が厳密に釣り合う -/
theorem steady_state_balance (sys : OpenSystem) (h_ss : dS_total sys = 0) :
    sys.dS_e = -sys.dS_i := by
  unfold dS_total at h_ss
  omega

/-- 散逸を伴う定常状態（d_i S > 0, dS = 0）は常に正のエネルギー・エントロピー排出を伴う -/
theorem dissipative_steady_state_exports (sys : OpenSystem)
    (h_ss : dS_total sys = 0) (h_active : 0 < sys.dS_i) :
    sys.dS_e < 0 := by
  have := steady_state_balance sys h_ss
  omega

end DissipativeStructure


/-!
## 4. 量子誤り訂正とトポロジカル秩序（ノイズに強い構造の幾何学）
-/
namespace QuantumErrorCorrection

/-- 3量子ビット反復符号（ビット反転誤り訂正コード） -/
abbrev Codeword := Bool × Bool × Bool

/-- 論理ビットの符号化 |b⟩ ↦ |bbb⟩ -/
def encode (b : Bool) : Codeword := (b, b, b)

/-- 多数決による復号（シンドローム測定と回復操作に対応） -/
def decode : Codeword → Bool
  | (true,  true,  _)     => true
  | (true,  _,     true)  => true
  | (_,     true,  true)  => true
  | _                     => false

/-- 任意の1ビット反転ノイズ演算子 -/
def flip0 : Codeword → Codeword | (a, b, c) => (!a, b, c)
def flip1 : Codeword → Codeword | (a, b, c) => (a, !b, c)
def flip2 : Codeword → Codeword | (a, b, c) => (a, b, !c)

/-- 無ノイズ時に正しく復号できる -/
theorem correct_no_error (b : Bool) : decode (encode b) = b := by
  cases b <;> rfl

/-- 第0量子ビット反転誤りの完全訂正 -/
theorem correct_flip0 (b : Bool) : decode (flip0 (encode b)) = b := by
  cases b <;> rfl

/-- 第1量子ビット反転誤りの完全訂正 -/
theorem correct_flip1 (b : Bool) : decode (flip1 (encode b)) = b := by
  cases b <;> rfl

/-- 第2量子ビット反転誤りの完全訂正 -/
theorem correct_flip2 (b : Bool) : decode (flip2 (encode b)) = b := by
  cases b <;> rfl

/-- Z₂ トポロジカル不変量（全体パリティ）：局所的な対反転（ゲージ変換）に対して不変 -/
theorem local_pair_flip_preserves_parity (a b : Bool) :
    xor (!a) (!b) = xor a b := by
  cases a <;> cases b <;> rfl

/-- 閉ループ上の鎖全体のパリティ（大域チャージ） -/
def totalParity : List Bool → Bool
  | []      => false
  | x :: xs => xor x (totalParity xs)

/-- 先頭の隣接ペアを同時に反転する局所ゆらぎは、大域トポロジカルチャージを変えない -/
theorem adjacent_flip_preserves_total_parity (a b : Bool) (rest : List Bool) :
    totalParity ((!a) :: (!b) :: rest) = totalParity (a :: b :: rest) := by
  cases a <;> cases b <;> cases totalParity rest <;> rfl

end QuantumErrorCorrection


/-!
## 5. タンパク質フォールディングのエネルギー地形理論
-/
namespace ProteinFolding

/-- 漏斗（ファネル）状の自由エネルギー地形 -/
structure FunnelLandscape (Conf : Type) where
  /-- 各立体配座の自由エネルギー -/
  energy : Conf → Int
  /-- 天然構造（Native state） -/
  native : Conf
  /-- ファネル公理：天然構造は唯一の大域的エネルギー最小点 -/
  h_funnel : ∀ c : Conf, c ≠ native → energy native < energy c

/-- 天然構造に対するエネルギーギャップ ΔE(c) = E(c) - E(native) -/
def energyGap {Conf : Type} (L : FunnelLandscape Conf) (c : Conf) : Int :=
  L.energy c - L.energy L.native

/-- 天然構造はすべての配座の中で大域的最小エネルギーを持つ -/
theorem native_is_global_min {Conf : Type} (L : FunnelLandscape Conf) (c : Conf) :
    L.energy L.native ≤ L.energy c := by
  by_cases h : c = L.native
  · rw [h]
    exact Int.le_refl _
  · have hlt := L.h_funnel c h
    omega

/-- 最小エネルギーを達成する構造は天然構造ただ1つ（一意性） -/
theorem native_is_unique_min {Conf : Type} (L : FunnelLandscape Conf) (c : Conf)
    (h_min : L.energy c ≤ L.energy L.native) : c = L.native := by
  by_cases h : c = L.native
  · exact h
  · have hlt := L.h_funnel c h
    omega

/-- 天然構造以外のすべての配座は正のエネルギーギャップを持つ -/
theorem gap_positive_off_native {Conf : Type} (L : FunnelLandscape Conf) (c : Conf)
    (h : c ≠ L.native) : 0 < energyGap L c := by
  unfold energyGap
  have hlt := L.h_funnel c h
  omega

/-- エネルギーを真に下げるフォールディング遷移は、天然構造までのギャップを厳密に縮める -/
theorem downhill_step_shrinks_gap {Conf : Type} (L : FunnelLandscape Conf) (c c' : Conf)
    (h_step : L.energy c' < L.energy c) : energyGap L c' < energyGap L c := by
  unfold energyGap
  omega

end ProteinFolding


/-!
## 6. ホログラフィック原理と量子もつれ（時空の創発）
-/
namespace Holography

/-- Ryu–Takayanagi（RT）面積則に従う離散ホログラフィック領域 -/
structure HolographicRegion where
  /-- 境界領域の極小曲面面積 -/
  boundaryArea : Nat
  /-- バルク内部の体積 -/
  bulkVolume : Nat
  /-- プランク定数・重力定数から決まる係数 1/(4G_N)（整数スケール） -/
  coeff : Nat
  /-- エンタングルメントエントロピー -/
  entropy : Nat
  /-- RT公式（離散版）: S = coeff * Area -/
  h_rt : entropy = coeff * boundaryArea

/-- バルク体積がどれほど異なっても、境界の極小面積が等しければエントロピーは完全に一致する -/
theorem entropy_depends_only_on_boundary (r1 r2 : HolographicRegion)
    (h_coeff : r1.coeff = r2.coeff)
    (h_area : r1.boundaryArea = r2.boundaryArea) :
    r1.entropy = r2.entropy := by
  rw [r1.h_rt, r2.h_rt, h_coeff, h_area]

/-- 面積の劣加法性からエンタングルメントエントロピーの劣加法性 S(AB) ≤ S(A) + S(B) が従う -/
theorem holographic_subadditivity (coeff areaA areaB areaAB : Nat)
    (h_geo : areaAB ≤ areaA + areaB) :
    coeff * areaAB ≤ coeff * areaA + coeff * areaB := by
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul_left coeff h_geo

/-- Araki–Lieb 不等式の幾何学的導出: Area(A) ≤ Area(AB) + Area(B) ⇒ S(A) ≤ S(AB) + S(B) -/
theorem holographic_araki_lieb (coeff areaA areaB areaAB : Nat)
    (h_geo : areaA ≤ areaAB + areaB) :
    coeff * areaA ≤ coeff * areaAB + coeff * areaB := by
  rw [← Nat.mul_add]
  exact Nat.mul_le_mul_left coeff h_geo

end Holography


/-!
## 7. 触媒反応のサバティエの原理とエネルギー障壁の最適化
-/
namespace Sabatier

/-- 整数差の2乗（非負性を構成的に保証） -/
def diffSq (x y : Int) : Int :=
  Int.ofNat ((x - y).natAbs * (x - y).natAbs)

/-- 差の2乗は常に非負 -/
theorem diffSq_nonneg (x y : Int) : 0 ≤ diffSq x y := by
  unfold diffSq
  exact Int.natCast_nonneg _

/-- 異なる2点の差の2乗は厳密に正 -/
theorem diffSq_pos_of_ne (x y : Int) (h : x ≠ y) : 0 < diffSq x y := by
  unfold diffSq
  have hsub : x - y ≠ 0 := by omega
  have habs : 0 < (x - y).natAbs := by omega
  have hmul : 0 < (x - y).natAbs * (x - y).natAbs := Nat.mul_pos habs habs
  omega

/-- サバティエのボルケーノ曲線モデル：
    結合エネルギー E が最適値 E_opt から強すぎても弱すぎても反応速度が低下する -/
structure VolcanoModel where
  E_opt : Int
  R_max : Int
  curvature : Int
  h_curv_pos : 0 < curvature

/-- 触媒活性（反応速度）関数 -/
def activity (m : VolcanoModel) (E : Int) : Int :=
  m.R_max - m.curvature * diffSq E m.E_opt

/-- 最適結合エネルギー E_opt で最大活性 R_max を達成する -/
theorem activity_at_opt (m : VolcanoModel) :
    activity m m.E_opt = m.R_max := by
  unfold activity diffSq
  simp

/-- 任意の結合エネルギー E に対し、活性は R_max 以下（大域的最大性） -/
theorem sabatier_global_maximum (m : VolcanoModel) (E : Int) :
    activity m E ≤ m.R_max := by
  unfold activity
  have hsq : 0 ≤ diffSq E m.E_opt := diffSq_nonneg E m.E_opt
  have hpen : 0 ≤ m.curvature * diffSq E m.E_opt :=
    Int.mul_nonneg (by omega) hsq
  omega

/-- 結合が強すぎる・弱すぎる（E ≠ E_opt）場合、反応速度は真に最大値を下回る -/
theorem sabatier_strictly_suboptimal (m : VolcanoModel) (E : Int) (h : E ≠ m.E_opt) :
    activity m E < m.R_max := by
  unfold activity
  have hsq : 0 < diffSq E m.E_opt := diffSq_pos_of_ne E m.E_opt h
  have hpen : 0 < m.curvature * diffSq E m.E_opt :=
    Int.mul_pos m.h_curv_pos hsq
  omega

end Sabatier


/-!
## 8. セルオートマトンと計算可能性の限界（単純なルールからの複雑性）
-/
namespace CellularAutomaton

/-- 1次元無限テープ上の2状態セル配置 -/
abbrev Tape := Int → Bool

/-- 初等セルオートマトンの局所ルール (左, 中央, 右) → 次状態 -/
abbrev Rule := Bool → Bool → Bool → Bool

/-- 局所ルールの1ステップ同期適用 -/
def step (rule : Rule) (t : Tape) : Tape :=
  fun i => rule (t (i - 1)) (t i) (t (i + 1))

/-- n ステップ時間発展 -/
def evolve (rule : Rule) : Nat → Tape → Tape
  | 0,     t => t
  | n + 1, t => step rule (evolve rule n t)

/-- 真空（全false）状態 -/
def vacuum : Tape := fun _ => false

/-- Rule 110（チューリング完全性が知られている局所ルール） -/
def rule110 : Rule
  | true,  true,  true  => false
  | true,  true,  false => true
  | true,  false, true  => true
  | true,  false, false => false
  | false, true,  true  => true
  | false, true,  false => true
  | false, false, true  => true
  | false, false, false => false

/-- Rule 90（シェルピンスキー三角形を生成する線形ルール） -/
def rule90 : Rule := fun l _ r => xor l r

/-- 静止状態保存則：rule false false false = false なら真空は何ステップ経っても真空 -/
theorem vacuum_invariant (rule : Rule) (h_q : rule false false false = false) :
    ∀ n i, evolve rule n vacuum i = false
  | 0,     _ => rfl
  | n + 1, i => by
      simp [evolve, step, vacuum_invariant rule h_q n, h_q]

/-- Rule 110 の真空は永久に不変 -/
theorem rule110_vacuum_invariant (n : Nat) (i : Int) :
    evolve rule110 n vacuum i = false :=
  vacuum_invariant rule110 rfl n i

/-- Rule 90 の線形性（重ね合わせの原理） -/
theorem rule90_additive (a1 b1 c1 a2 b2 c2 : Bool) :
    rule90 (xor a1 a2) (xor b1 b2) (xor c1 c2) =
      xor (rule90 a1 b1 c1) (rule90 a2 b2 c2) := by
  cases a1 <;> cases c1 <;> cases a2 <;> cases c2 <;> rfl

/-- 決定論性：同一初期配置からは全時刻・全セルで一意な未来が定まる -/
theorem deterministic_evolution (rule : Rule) (t1 t2 : Tape) (h : ∀ i, t1 i = t2 i) :
    ∀ n i, evolve rule n t1 i = evolve rule n t2 i
  | 0,     i => h i
  | n + 1, i => by
      simp [evolve, step, deterministic_evolution rule t1 t2 h n]

/-- 計算可能性の限界（対角線論法）：
    いかなる全関数 f : Nat → (Nat → Bool) もすべての2値関数を枚挙できない -/
theorem cantor_diagonal (f : Nat → Nat → Bool) :
    ∃ g : Nat → Bool, ∀ n : Nat, g ≠ f n := by
  refine ⟨fun n => !(f n n), ?_⟩
  intro n h_eq
  have h_self : !(f n n) = f n n := congrFun h_eq n
  cases h : f n n <;> simp [h] at h_self

end CellularAutomaton


/-!
## 9. 自由エネルギー原理（FEP）と能動的推論（脳と生命の統一理論）
-/
namespace FreeEnergyPrinciple

/-- 変分自由エネルギーの分解: F = Surprise + D_KL(q || p) -/
structure VariationalState where
  /-- 変分自由エネルギー F -/
  freeEnergy : Int
  /-- サプライズ（負の対数モデルエビデンス -ln p(o)） -/
  surprise : Int
  /-- 認識密度と真の事後分布の KL ダイバージェンス D_KL(q || p) -/
  klDiv : Int
  /-- Gibbs の不等式：KL ダイバージェンスは常に非負 -/
  h_kl_nonneg : 0 ≤ klDiv
  /-- 分解等式: F = -ln p(o) + D_KL(q || p) -/
  h_decomp : freeEnergy = surprise + klDiv

/-- 自由エネルギー原理の基本定理：変分自由エネルギーはサプライズの上界 -/
theorem free_energy_bounds_surprise (s : VariationalState) :
    s.surprise ≤ s.freeEnergy := by
  have h1 := s.h_decomp
  have h2 := s.h_kl_nonneg
  omega

/-- 厳密推論（D_KL = 0）のとき、変分自由エネルギーはサプライズに一致する -/
theorem exact_inference_tight (s : VariationalState) (h_exact : s.klDiv = 0) :
    s.freeEnergy = s.surprise := by
  have := s.h_decomp
  omega

/-- 知覚更新（観測固定・surprise 不変）による自由エネルギー減少は KL ダイバージェンス減少と等価 -/
theorem perception_update_iff (s1 s2 : VariationalState)
    (h_obs : s1.surprise = s2.surprise) :
    s2.freeEnergy < s1.freeEnergy ↔ s2.klDiv < s1.klDiv := by
  have d1 := s1.h_decomp
  have d2 := s2.h_decomp
  omega

/-- 能動的推論（内部モデルが厳密 D_KL = 0）において、自由エネルギー最小化はサプライズ最小化と等価 -/
theorem active_inference_reduces_surprise (s1 s2 : VariationalState)
    (h1 : s1.klDiv = 0) (h2 : s2.klDiv = 0) :
    s2.freeEnergy < s1.freeEnergy ↔ s2.surprise < s1.surprise := by
  have d1 := s1.h_decomp
  have d2 := s2.h_decomp
  omega

end FreeEnergyPrinciple


/-!
## 10. ネットワーク科学におけるパーコレーション（浸透理論）と頑健性
-/
namespace Percolation

/-- ランダムネットワークの次数分布モーメント（⟨k⟩ と ⟨k²⟩） -/
structure DegreeMoments where
  k1 : Nat
  k2 : Nat
  h_k1_pos : 0 < k1

/-- Molloy–Reed 臨界条件（巨大連結成分の存在）: ⟨k²⟩ > 2⟨k⟩ -/
def hasGiantComponent (m : DegreeMoments) : Prop :=
  2 * m.k1 < m.k2

/-- ランダム故障後に生存率 p/q (0 < q) で巨大連結成分が残る Cohen–Havlin 浸透条件:
    p * (⟨k²⟩ - ⟨k⟩) > q * ⟨k⟩ -/
def survivesRemoval (m : DegreeMoments) (p q : Nat) : Prop :=
  q * m.k1 < p * (m.k2 - m.k1)

/-- 故障なし（p = q > 0）の浸透条件は Molloy–Reed 条件と同値 -/
theorem no_removal_iff_giant_component (m : DegreeMoments) (q : Nat) (hq : 0 < q) :
    survivesRemoval m q q ↔ hasGiantComponent m := by
  unfold survivesRemoval hasGiantComponent
  constructor
  · intro h
    have hlt : m.k1 < m.k2 - m.k1 := (Nat.mul_lt_mul_left hq).mp h
    omega
  · intro h
    have hlt : m.k1 < m.k2 - m.k1 := by omega
    exact (Nat.mul_lt_mul_left hq).mpr hlt

/-- 全ノード喪失（p = 0）では決して浸透しない（必ず崩壊する） -/
theorem total_removal_collapses (m : DegreeMoments) (q : Nat) :
    ¬ survivesRemoval m 0 q := by
  unfold survivesRemoval
  simp

/-- 頑健性の単調性：平均次数が同じなら、次数分散（⟨k²⟩）が大きいネットワークほど
    ランダムノード故障に対して頑健である（スケールフリー網の故障耐性） -/
theorem higher_heterogeneity_more_robust (m1 m2 : DegreeMoments)
    (h_same_mean : m1.k1 = m2.k1)
    (h_more_het : m1.k2 ≤ m2.k2)
    (p q : Nat)
    (h_surv : survivesRemoval m1 p q) :
    survivesRemoval m2 p q := by
  unfold survivesRemoval at *
  rw [← h_same_mean]
  have hsub : m1.k2 - m1.k1 ≤ m2.k2 - m1.k1 := Nat.sub_le_sub_right h_more_het m1.k1
  have hmul : p * (m1.k2 - m1.k1) ≤ p * (m2.k2 - m1.k1) := Nat.mul_le_mul_left p hsub
  exact Nat.lt_of_lt_of_le h_surv hmul

end Percolation
