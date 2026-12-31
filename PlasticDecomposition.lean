License Apache-2.0  Takeo Yamamoto
/-!
# プラスチックの分解を形式化する Lean 4 コード

外部ライブラリ（Mathlib）に依存しない **純粋な Lean 4** で記述されています。

## 主な内容
1. **分子式と原子数保存 (`Formula`)**: 炭素 (C)・水素 (H)・酸素 (O)・塩素 (Cl) の原子数ベクトル
2. **代表的なプラスチック分解反応の化学量論バランス証明**:
   - **PET 加水分解**: $\mathrm{C_{10}H_8O_4} + 2\,\mathrm{H_2O} \to \mathrm{C_8H_6O_4}\text{ (TPA)} + \mathrm{C_2H_6O_2}\text{ (EG)}$
   - **PE 解重合（モノマー化）**: $(\mathrm{C_2H_4})_n \to n\,\mathrm{C_2H_4}$
   - **PP 解重合（モノマー化）**: $(\mathrm{C_3H_6})_n \to n\,\mathrm{C_3H_6}$
   - **PVC 脱塩化水素**: $\mathrm{C_2H_3Cl} \to \mathrm{C_2H_2} + \mathrm{HCl}$
   - **PE 酸化分解（完全燃焼）**: $\mathrm{C_2H_4} + 3\,\mathrm{O_2} \to 2\,\mathrm{CO_2} + 2\,\mathrm{H_2O}$
3. **任意重合度 `n` に対する質量保存の証明**
4. **「簡単に（最も低温・低エネルギーで）」分解する手法の選択と最適性の証明 (`chooseEasyMethod_min_temp`)**
5. **実行例 (`#eval`)**

> 注意: 処理温度は代表的な目安値（°C の整数概算）です。
-/

namespace PlasticDecomposition

/-- 分子または反応系全体の原子数ベクトル (C, H, O, Cl) -/
structure Formula where
  c  : Nat
  h  : Nat
  o  : Nat
  cl : Nat
deriving Repr, DecidableEq

instance : Add Formula where
  add a b := { c := a.c + b.c, h := a.h + b.h, o := a.o + b.o, cl := a.cl + b.cl }

instance : HMul Nat Formula Formula where
  hMul n a := { c := n * a.c, h := n * a.h, o := n * a.o, cl := n * a.cl }

@[ext]
theorem Formula.ext {a b : Formula}
    (hc : a.c = b.c) (hh : a.h = b.h) (ho : a.o = b.o) (hcl : a.cl = b.cl) : a = b := by
  cases a; cases b
  simp_all

/-! ## 1. プラスチック繰り返し単位と生成物の定義 -/

-- プラスチックの繰り返し単位 (1 ユニットあたり)
def PET_unit : Formula := { c := 10, h := 8, o := 4, cl := 0 } -- ポリエチレンテレフタレート
def PE_unit  : Formula := { c := 2,  h := 4, o := 0, cl := 0 } -- ポリエチレン
def PP_unit  : Formula := { c := 3,  h := 6, o := 0, cl := 0 } -- ポリプロピレン
def PVC_unit : Formula := { c := 2,  h := 3, o := 0, cl := 1 } -- ポリ塩化ビニル

-- 補助物質・分解生成物・モノマー
def H2O  : Formula := { c := 0, h := 2, o := 1, cl := 0 } -- 水
def O2   : Formula := { c := 0, h := 0, o := 2, cl := 0 } -- 酸素
def CO2  : Formula := { c := 1, h := 0, o := 2, cl := 0 } -- 二酸化炭素
def HCl  : Formula := { c := 0, h := 1, o := 0, cl := 1 } -- 塩化水素
def C2H2 : Formula := { c := 2, h := 2, o := 0, cl := 0 } -- アセチレン
def C2H4 : Formula := { c := 2, h := 4, o := 0, cl := 0 } -- エチレン
def C3H6 : Formula := { c := 3, h := 6, o := 0, cl := 0 } -- プロピレン
def TPA  : Formula := { c := 8, h := 6, o := 4, cl := 0 } -- テレフタル酸
def EG   : Formula := { c := 2, h := 6, o := 2, cl := 0 } -- エチレングリコール

/-! ## 2. 化学反応の原子数保存（バランス）の証明 -/

/-- 反応が原子数を保存していること -/
def Balanced (lhs rhs : Formula) : Prop := lhs = rhs

/-- 1. PET の加水分解（1 ユニット）: PET + 2 H₂O → TPA + EG -/
theorem petHydrolysis_balanced :
    Balanced (PET_unit + 2 * H2O) (TPA + EG) := by
  rfl

/-- 2. PVC の脱塩化水素（塩素の分離）: C₂H₃Cl → C₂H₂ + HCl -/
theorem pvcDehydrochlorination_balanced :
    Balanced PVC_unit (C2H2 + HCl) := by
  rfl

/-- 3. PE の完全酸化分解（燃焼）: C₂H₄ + 3 O₂ → 2 CO₂ + 2 H₂O -/
theorem peCombustion_balanced :
    Balanced (PE_unit + 3 * O2) (2 * CO2 + 2 * H2O) := by
  rfl

/-- 任意重合度 `n` の PET 加水分解の原子数保存 -/
theorem n_petHydrolysis_balanced (n : Nat) :
    Balanced (n * PET_unit + (2 * n) * H2O) (n * TPA + n * EG) := by
  apply Formula.ext <;> dsimp [HAdd.hAdd, Add.add, HMul.hMul, PET_unit, H2O, TPA, EG] <;> omega

/-- 任意重合度 `n` の PE 解重合（モノマー回収）の原子数保存 -/
theorem n_peDepolymerization_balanced (n : Nat) :
    Balanced (n * PE_unit) (n * C2H4) := by
  rfl

/-- 任意重合度 `n` の PP 解重合（モノマー回収）の原子数保存 -/
theorem n_ppDepolymerization_balanced (n : Nat) :
    Balanced (n * PP_unit) (n * C3H6) := by
  rfl

/-- 任意重合度 `n` の PVC 脱塩化水素の原子数保存 -/
theorem n_pvcDehydrochlorination_balanced (n : Nat) :
    Balanced (n * PVC_unit) (n * C2H2 + n * HCl) := by
  apply Formula.ext <;> dsimp [HAdd.hAdd, Add.add, HMul.hMul, PVC_unit, C2H2, HCl] <;> omega

/-! ## 3. プラスチック種別ごとの「簡単（低温）」分解手法の選択 -/

/-- プラスチックの種類 -/
inductive PlasticType where
  | pet
  | pe
  | pp
  | pvc
deriving Repr, DecidableEq

/-- 分解手法 -/
inductive Method where
  | enzymaticHydrolysis -- 酵素分解 (PET, 約 65 °C)
  | chemicalHydrolysis  -- 化学加水分解 (PET, 約 200 °C)
  | dehydrochlorination -- 低温脱塩化水素 (PVC, 約 250 °C)
  | catalyticPyrolysis  -- 触媒熱分解 (PE/PP, 約 350 °C)
  | thermalPyrolysis    -- 無触媒熱分解 (PE/PP/PVC, 約 500 °C)
deriving Repr, DecidableEq

/-- 各分解手法の目安処理温度 (°C) -/
def processTempC : Method → Nat
  | .enzymaticHydrolysis => 65
  | .chemicalHydrolysis  => 200
  | .dehydrochlorination => 250
  | .catalyticPyrolysis  => 350
  | .thermalPyrolysis    => 500

/-- 手法を適用するための現場条件 -/
structure Conditions where
  hasEnzyme   : Bool  -- PET 分解酵素（PETase 等）が利用可能か
  hasCatalyst : Bool  -- 固体酸・ゼオライト等の分解触媒が利用可能か
deriving Repr

/-- 手法がそのプラスチック種別と条件のもとで実行可能か -/
def Compatible (c : Conditions) (p : PlasticType) (m : Method) : Prop :=
  match p, m with
  | .pet, .enzymaticHydrolysis => c.hasEnzyme = true
  | .pet, .chemicalHydrolysis  => True
  | .pe,  .catalyticPyrolysis  => c.hasCatalyst = true
  | .pe,  .thermalPyrolysis    => True
  | .pp,  .catalyticPyrolysis  => c.hasCatalyst = true
  | .pp,  .thermalPyrolysis    => True
  | .pvc, .dehydrochlorination => True
  | .pvc, .thermalPyrolysis    => True
  | _,    _                    => False

/--
最も低温（省エネルギー・簡単）に実行できる分解手法を選択する関数
-/
def chooseEasyMethod (c : Conditions) (p : PlasticType) : Method :=
  match p with
  | .pet => if c.hasEnzyme then .enzymaticHydrolysis else .chemicalHydrolysis
  | .pe  => if c.hasCatalyst then .catalyticPyrolysis else .thermalPyrolysis
  | .pp  => if c.hasCatalyst then .catalyticPyrolysis else .thermalPyrolysis
  | .pvc => .dehydrochlorination

/-- `chooseEasyMethod` の結果は常に実行可能（互換性がある） -/
theorem chooseEasyMethod_compatible (c : Conditions) (p : PlasticType) :
    Compatible c p (chooseEasyMethod c p) := by
  cases p <;> dsimp [chooseEasyMethod]
  · cases h : c.hasEnzyme <;> simp [Compatible, h]
  · cases h : c.hasCatalyst <;> simp [Compatible, h]
  · cases h : c.hasCatalyst <;> simp [Compatible, h]
  · simp [Compatible]

/--
**定理（最低温度・省エネルギー最適性）**:
`chooseEasyMethod` が選んだ手法は、そのプラスチックと条件のもとで実行可能な
すべての手法の中で処理温度 `processTempC` が最小である。
-/
theorem chooseEasyMethod_min_temp (c : Conditions) (p : PlasticType) (m : Method)
    (hm : Compatible c p m) :
    processTempC (chooseEasyMethod c p) ≤ processTempC m := by
  cases p <;> cases m <;> dsimp [Compatible] at hm
  all_goals dsimp [chooseEasyMethod, processTempC]
  all_goals
    try (rw [hm]; decide)
    try (cases c.hasEnzyme <;> decide)
    try (cases c.hasCatalyst <;> decide)
    try decide

/-! ## 4. 実行例（`#eval`） -/

/-- プラスチック種別と条件から、推奨手法と目安温度 (°C) を返す -/
def decomposePlastic (c : Conditions) (p : PlasticType) : Method × Nat :=
  let m := chooseEasyMethod c p
  (m, processTempC m)

#eval decomposePlastic { hasEnzyme := true,  hasCatalyst := true  } .pet -- 酵素分解 (65 °C)
#eval decomposePlastic { hasEnzyme := false, hasCatalyst := true  } .pet -- 化学加水分解 (200 °C)
#eval decomposePlastic { hasEnzyme := false, hasCatalyst := true  } .pe  -- 触媒熱分解 (350 °C)
#eval decomposePlastic { hasEnzyme := false, hasCatalyst := false } .pp  -- 無触媒熱分解 (500 °C)
#eval decomposePlastic { hasEnzyme := false, hasCatalyst := false } .pvc -- 低温脱塩化水素 (250 °C)

end PlasticDecomposition
