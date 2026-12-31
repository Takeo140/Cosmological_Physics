License Apache-2.0  Takeo Yamamoto
/-!
# 二酸化炭素 (CO₂) の分解を形式化する Lean 4 コード

外部ライブラリ（Mathlib）に依存しない **純粋な Lean 4** で記述されています。

## 主な内容
1. **分子式と原子数保存 (`Formula`)**: 炭素 (C)・酸素 (O)・水素 (H) の原子数ベクトルと線形結合
2. **代表的な CO₂ 分解・還元反応の化学量論バランス証明**:
   - 直接分解: $\mathrm{CO_2} \to \mathrm{C} + \mathrm{O_2}$
   - 部分分解: $2\,\mathrm{CO_2} \to 2\,\mathrm{CO} + \mathrm{O_2}$
   - 逆ブードゥアール反応: $\mathrm{CO_2} + \mathrm{C} \to 2\,\mathrm{CO}$
   - 逆水性ガスシフト (RWGS): $\mathrm{CO_2} + \mathrm{H_2} \to \mathrm{CO} + \mathrm{H_2O}$
   - サバティエ反応（メタネーション）: $\mathrm{CO_2} + 4\,\mathrm{H_2} \to \mathrm{CH_4} + 2\,\mathrm{H_2O}$
3. **任意モル数 `n` に対する質量保存の証明**
4. **「簡単に（低エネルギーで）」分解する経路選択関数 `chooseEasyPath` と実行例 (`#eval`)**

> 注意: 反応エンタルピーの値は代表的な標準反応熱（整数 kJ/mol の概算）を用いています。
> 水素を用いる経路が低エネルギー（または発熱）になるのは **H₂ が既に供給されている前提**であり、
> 水の電気分解などで H₂ を生成するエネルギーは別途必要です。
-/

namespace CO2Decomposition

/-- 分子または反応系全体の原子数ベクトル (C, O, H) -/
structure Formula where
  c : Nat
  o : Nat
  h : Nat
deriving Repr, DecidableEq

instance : Add Formula where
  add a b := { c := a.c + b.c, o := a.o + b.o, h := a.h + b.h }

instance : HMul Nat Formula Formula where
  hMul n a := { c := n * a.c, o := n * a.o, h := n * a.h }

/-- 化学式が等しいことを成分ごとに判定する補題 -/
@[ext]
theorem Formula.ext {a b : Formula} (hc : a.c = b.c) (ho : a.o = b.o) (hh : a.h = b.h) :
    a = b := by
  cases a; cases b
  simp_all

/-! ## 1. 化学種の定義 -/

def CO2 : Formula := { c := 1, o := 2, h := 0 }
def CO  : Formula := { c := 1, o := 1, h := 0 }
def C   : Formula := { c := 1, o := 0, h := 0 }
def O2  : Formula := { c := 0, o := 2, h := 0 }
def H2  : Formula := { c := 0, o := 0, h := 2 }
def H2O : Formula := { c := 0, o := 1, h := 2 }
def CH4 : Formula := { c := 1, o := 0, h := 4 }

/-! ## 2. 化学反応の原子数保存（バランス）の証明 -/

/-- 反応が原子数を保存している（化学反応式がつり合っている）こと -/
def Balanced (lhs rhs : Formula) : Prop := lhs = rhs

/-- 1. 直接熱分解: CO₂ → C + O₂ -/
theorem directDecomp_balanced :
    Balanced CO2 (C + O2) := by
  rfl

/-- 2. 部分分解（一酸化炭素化）: 2 CO₂ → 2 CO + O₂ -/
theorem partialDecomp_balanced :
    Balanced (2 * CO2) (2 * CO + O2) := by
  rfl

/-- 3. 逆ブードゥアール反応（炭素還元）: CO₂ + C → 2 CO -/
theorem reverseBoudouard_balanced :
    Balanced (CO2 + C) (2 * CO) := by
  rfl

/-- 4. 逆水性ガスシフト反応 (RWGS): CO₂ + H₂ → CO + H₂O -/
theorem rwgs_balanced :
    Balanced (CO2 + H2) (CO + H2O) := by
  rfl

/-- 5. サバティエ反応（メタネーション）: CO₂ + 4 H₂ → CH₄ + 2 H₂O -/
theorem sabatier_balanced :
    Balanced (CO2 + 4 * H2) (CH4 + 2 * H2O) := by
  rfl

/-- 任意のモル数 `n` に対する直接分解の原子数保存: n CO₂ → n C + n O₂ -/
theorem n_directDecomp_balanced (n : Nat) :
    Balanced (n * CO2) (n * C + n * O2) := by
  apply Formula.ext <;> dsimp [HAdd.hAdd, Add.add, HMul.hMul, CO2, C, O2] <;> omega

/-- 任意のモル数 `n` に対するサバティエ反応の原子数保存 -/
theorem n_sabatier_balanced (n : Nat) :
    Balanced (n * CO2 + (4 * n) * H2) (n * CH4 + (2 * n) * H2O) := by
  apply Formula.ext <;> dsimp [HAdd.hAdd, Add.add, HMul.hMul, CO2, H2, CH4, H2O] <;> omega

/-! ## 3. 反応経路のエネルギー比較（省エネルギー選択） -/

/-- CO₂ 1 mol あたりの分解・変換経路 -/
inductive Pathway where
  | sabatier         -- CO₂ + 4 H₂ → CH₄ + 2 H₂O (約 -165 kJ/mol, 発熱)
  | rwgs             -- CO₂ + H₂ → CO + H₂O      (約  +41 kJ/mol)
  | reverseBoudouard -- CO₂ + C → 2 CO           (約 +172 kJ/mol)
  | partialThermal   -- CO₂ → CO + 1/2 O₂        (約 +283 kJ/mol)
  | directThermal    -- CO₂ → C + O₂             (約 +394 kJ/mol)
deriving Repr, DecidableEq

/-- CO₂ 1 mol あたりの概算反応エンタルピー ΔH° (kJ/mol, 負は発熱) -/
def deltaH : Pathway → Int
  | .sabatier         => -165
  | .rwgs             => 41
  | .reverseBoudouard => 172
  | .partialThermal   => 283
  | .directThermal    => 394

/-- 反応に必要な追加の物質入力（CO₂ 1 mol あたり） -/
def requiredH2 : Pathway → Nat
  | .sabatier => 4
  | .rwgs     => 1
  | _         => 0

def requiredC : Pathway → Nat
  | .reverseBoudouard => 1
  | _                 => 0

/-- 供給可能な H₂・C 在庫 -/
structure Reactants where
  h2Available : Nat  -- CO₂ 1 mol あたり利用可能な H₂ (mol)
  cAvailable  : Nat  -- CO₂ 1 mol あたり利用可能な C (mol)
deriving Repr

/-- 利用可能な補助原料のもとで実行できるか -/
def CanRun (r : Reactants) (p : Pathway) : Prop :=
  requiredH2 p ≤ r.h2Available ∧ requiredC p ≤ r.cAvailable

/--
補助原料の在庫から、最も低エネルギー（ΔH° が最小）で CO₂ を分解・変換する経路を選ぶ。
- H₂ が 4 mol 以上あればサバティエ反応（発熱）
- H₂ が 1 mol 以上あれば逆水性ガスシフト
- C が 1 mol 以上あれば逆ブードゥアール反応
- 何もなければ熱による部分分解（直接完全分解より低エネルギー）
-/
def chooseEasyPath (r : Reactants) : Pathway :=
  if 4 ≤ r.h2Available then .sabatier
  else if 1 ≤ r.h2Available then .rwgs
  else if 1 ≤ r.cAvailable then .reverseBoudouard
  else .partialThermal

/-- `chooseEasyPath` が選んだ経路は常に実行可能 -/
theorem chooseEasyPath_canRun (r : Reactants) :
    CanRun r (chooseEasyPath r) := by
  unfold chooseEasyPath CanRun requiredH2 requiredC
  split
  · omega
  · split
    · omega
    · split <;> omega

/--
**定理（省エネルギー最適性）**:
`chooseEasyPath` が返す経路は、実行可能なすべての経路の中で反応エンタルピー `deltaH` が最小である。
-/
theorem chooseEasyPath_min_deltaH (r : Reactants) (p : Pathway) (hp : CanRun r p) :
    deltaH (chooseEasyPath r) ≤ deltaH p := by
  rcases hp with ⟨hH2, hC⟩
  unfold chooseEasyPath
  cases p <;> dsimp [requiredH2, requiredC, deltaH] at hH2 hC ⊢
  all_goals
    repeat (split)
    all_goals dsimp [deltaH]; omega

/-! ## 4. 実行例（`#eval`） -/

/-- 1 mol の CO₂ を最も簡単な経路で分解し、結果と必要エネルギーを返す -/
def decomposeCO2 (r : Reactants) : Pathway × Int :=
  let path := chooseEasyPath r
  (path, deltaH path)

#eval decomposeCO2 { h2Available := 4, cAvailable := 0 }  -- サバティエ反応 (-165 kJ/mol)
#eval decomposeCO2 { h2Available := 1, cAvailable := 0 }  -- RWGS (+41 kJ/mol)
#eval decomposeCO2 { h2Available := 0, cAvailable := 1 }  -- 逆ブードゥアール (+172 kJ/mol)
#eval decomposeCO2 { h2Available := 0, cAvailable := 0 }  -- 部分熱分解 (+283 kJ/mol)

end CO2Decomposition
