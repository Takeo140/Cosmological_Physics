License Apache 2.0  Takeo Yamamoto
/-
  地球温暖化対策の Lean 4 モデル
  対象アプローチ：
    1. shiftToClean      : 再生可能エネルギー・ゼロエミッション電源への転換
    2. improveEfficiency : 省エネルギー・電化等による排出量削減
    3. reforest          : 植林・森林保全による自然吸収源（シンク）の強化
    4. captureCarbon     : DAC / CCS 等による大気中 CO₂ の直接回収・貯留
    5. advanceYear       : 1年経過（排出量と吸収量の収支を反映）
-/

/-- 地球システムとエネルギー政策の状態（単位は任意の相対値、例：GtCO₂） -/
structure ClimateState where
  atmosphericCO2 : Nat  -- 大気中の CO₂ 量
  storedCarbon   : Nat  -- 森林・土壌・地中に隔離された炭素量
  emissionRate   : Nat  -- 年間の人為的 CO₂ 排出量
  naturalSink    : Nat  -- 年間の自然吸収量（森林・海洋など）
  cleanCapacity  : Nat  -- 累積のクリーンエネルギー転換による削減量
  deriving Repr, DecidableEq

/-- ネットゼロ（排出量 ≤ 吸収量）を達成しているかどうかの述語 -/
def isNetZero (s : ClimateState) : Prop :=
  s.emissionRate ≤ s.naturalSink

/-- 温暖化対策アクション -/
inductive ClimateAction where
  | shiftToClean      (cut  : Nat)  -- 再エネ転換で排出を削減
  | improveEfficiency (cut  : Nat)  -- 省エネで排出を削減
  | reforest          (gain : Nat)  -- 植林・保全で吸収能力を向上
  | captureCarbon     (req  : Nat)  -- 大気中 CO₂ を回収・貯留
  | advanceYear                     -- 1年経過させる
  deriving Repr

/-- 1年経過時の CO₂ 収支更新 -/
def advanceOneYear (s : ClimateState) : ClimateState :=
  if s.emissionRate ≥ s.naturalSink then
    { s with atmosphericCO2 := s.atmosphericCO2 + (s.emissionRate - s.naturalSink) }
  else
    let drawdown := min (s.naturalSink - s.emissionRate) s.atmosphericCO2
    { s with
        atmosphericCO2 := s.atmosphericCO2 - drawdown
        storedCarbon   := s.storedCarbon + drawdown }

/-- 1ステップの状態遷移関数 -/
def step (s : ClimateState) (a : ClimateAction) : ClimateState :=
  match a with
  | .shiftToClean cut =>
      let actual := min cut s.emissionRate
      { s with
          emissionRate  := s.emissionRate - actual
          cleanCapacity := s.cleanCapacity + actual }
  | .improveEfficiency cut =>
      let actual := min cut s.emissionRate
      { s with emissionRate := s.emissionRate - actual }
  | .reforest gain =>
      { s with naturalSink := s.naturalSink + gain }
  | .captureCarbon req =>
      let moved := min req s.atmosphericCO2
      { s with
          atmosphericCO2 := s.atmosphericCO2 - moved
          storedCarbon   := s.storedCarbon + moved }
  | .advanceYear =>
      advanceOneYear s

/-- 複数の対策を順番に実行する -/
def applyActions (s : ClimateState) (actions : List ClimateAction) : ClimateState :=
  actions.foldl step s

/-! ### 形式証明 -/

/-- 定理1: ネットゼロ状態なら、1年経過しても大気中 CO₂ は増加しない -/
theorem netZero_stops_co2_growth (s : ClimateState) (h : isNetZero s) :
    (step s .advanceYear).atmosphericCO2 ≤ s.atmosphericCO2 := by
  unfold isNetZero at h
  simp [step, advanceOneYear]
  split <;> omega

/-- 定理2: どの技術・政策アクションも排出量を増やさない（単調非増加） -/
theorem step_emissionRate_nonincreasing (s : ClimateState) (a : ClimateAction) :
    (step s a).emissionRate ≤ s.emissionRate := by
  cases a <;> simp [step, advanceOneYear] <;> (try split) <;> omega

/-- 定理3: 炭素回収・貯留 (captureCarbon) は大気と貯留層の炭素総量を保存する -/
theorem capture_conserves_carbon (s : ClimateState) (req : Nat) :
    (step s (.captureCarbon req)).atmosphericCO2 +
      (step s (.captureCarbon req)).storedCarbon =
    s.atmosphericCO2 + s.storedCarbon := by
  simp [step]
  omega

/-- 定理4: ネットゼロを達成した後、何年経過しても大気中 CO₂ は増えない -/
theorem netZero_sustained_nonincreasing (s : ClimateState) (n : Nat) (h : isNetZero s) :
    (applyActions s (List.replicate n .advanceYear)).atmosphericCO2 ≤ s.atmosphericCO2 := by
  induction n generalizing s with
  | zero => simp [applyActions]
  | succ k ih =>
      simp only [List.replicate_succ, applyActions, List.foldl_cons]
      have h_next : isNetZero (step s .advanceYear) := by
        unfold isNetZero at h ⊢
        simp [step, advanceOneYear]
        split <;> omega
      have h_step : (step s .advanceYear).atmosphericCO2 ≤ s.atmosphericCO2 :=
        netZero_stops_co2_growth s h
      exact Nat.le_trans (ih (step s .advanceYear) h_next) h_step

/-! ### 実行例 -/

-- 初期状態：排出量 (40) が自然吸収量 (15) を上回っている状態
def initialClimate : ClimateState :=
  { atmosphericCO2 := 420
    storedCarbon   := 0
    emissionRate   := 40
    naturalSink    := 15
    cleanCapacity  := 0 }

-- 対策プラン：
--   1. 再エネ転換で排出を 15 削減
--   2. 省エネで排出を 10 削減
--   3. 植林で吸収源を +5 強化（排出 15 ≤ 吸収 20 でネットゼロ超過達成）
--   4. DAC/CCS で 10 回収し、2年経過させる
def mitigationPlan : List ClimateAction :=
  [ .shiftToClean 15
  , .improveEfficiency 10
  , .reforest 5
  , .captureCarbon 10
  , .advanceYear
  , .advanceYear
  ]

#eval applyActions initialClimate mitigationPlan
-- 期待される出力:
-- { atmosphericCO2 := 400, storedCarbon := 20, emissionRate := 15, naturalSink := 20, cleanCapacity := 15 }

-- 対策後にネットゼロを達成していることの証明
theorem plan_achieves_netZero :
    isNetZero (applyActions initialClimate mitigationPlan) := by
  decide

-- 対策後の大気中 CO₂ が初期値 (420) を下回っていることの証明
theorem plan_reduces_co2 :
    (applyActions initialClimate mitigationPlan).atmosphericCO2 < initialClimate.atmosphericCO2 := by
  decide
