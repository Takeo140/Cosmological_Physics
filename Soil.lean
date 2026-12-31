License Apache 2.0  Takeo Yamamoto
/-
  化学肥料の窒素過多を軽減・分解するプロセスの Lean 4 モデル
  対象プロセス：
    1. 有機化 (immobilize)  : もみ殻や稲わら等の高C/N比資材で微生物に窒素を取り込ませる
    2. 脱窒   (denitrify)   : 嫌気条件で脱窒菌により硝酸態窒素をガス (N2 等) に還元・気散させる
    3. 吸収   (plantUptake) : クリーニングクロップ（ソルゴー等）に吸収させる
    4. 溶脱   (leach)       : 灌水等で洗い流す（地下水汚染リスクがあるため通常は非推奨）
-/

/-- 土壌と周辺の窒素・炭素の状態（単位は任意の非負整数、例：kg/10a） -/
structure SoilState where
  inorganicN : Nat  -- 土壌中の無機態窒素（アンモニウム態・硝酸態）※過多の対象
  organicN   : Nat  -- 微生物体・有機態に取り込まれた窒素
  plantN     : Nat  -- クリーニングクロップ等に吸収された窒素
  gasN       : Nat  -- 脱窒により大気へ気散した窒素
  leachedN   : Nat  -- 溶脱により流出した窒素
  carbon     : Nat  -- 土壌中の利用可能な炭素（C/N比の調整用）
  deriving Repr, DecidableEq

/-- 系全体の窒素総量 -/
def SoilState.totalN (s : SoilState) : Nat :=
  s.inorganicN + s.organicN + s.plantN + s.gasN + s.leachedN

/-- 窒素過多への対処アクション -/
inductive MitigationAction where
  | addCarbon   (amount : Nat)  -- 高C/N比の有機物（稲わら・もみ殻等）を投入
  | immobilize  (req    : Nat)  -- 微生物による有機化（炭素10に対して窒素1を消費する近似）
  | denitrify   (req    : Nat)  -- 嫌気条件下での脱窒
  | plantUptake (req    : Nat)  -- 吸肥力の強い作物による吸収除去
  | leach       (req    : Nat)  -- 灌水による溶脱
  deriving Repr

/-- 1ステップの状態遷移関数 -/
def step (s : SoilState) (a : MitigationAction) : SoilState :=
  match a with
  | .addCarbon amount =>
      { s with carbon := s.carbon + amount }
  | .immobilize req =>
      let maxByCarbon := s.carbon / 10
      let moved := min req (min s.inorganicN maxByCarbon)
      { s with
          inorganicN := s.inorganicN - moved
          organicN   := s.organicN + moved
          carbon     := s.carbon - moved * 10 }
  | .denitrify req =>
      let moved := min req s.inorganicN
      { s with
          inorganicN := s.inorganicN - moved
          gasN       := s.gasN + moved }
  | .plantUptake req =>
      let moved := min req s.inorganicN
      { s with
          inorganicN := s.inorganicN - moved
          plantN     := s.plantN + moved }
  | .leach req =>
      let moved := min req s.inorganicN
      { s with
          inorganicN := s.inorganicN - moved
          leachedN   := s.leachedN + moved }

/-- 複数の対処を順番に適用する -/
def applyActions (s : SoilState) (actions : List MitigationAction) : SoilState :=
  actions.foldl step s

/-! ### 形式証明 -/

/-- 定理1: どの対処を1回行っても、系全体の窒素総量は保存される -/
theorem step_preserves_totalN (s : SoilState) (a : MitigationAction) :
    (step s a).totalN = s.totalN := by
  cases a <;> simp [step, SoilState.totalN] <;> omega

/-- 定理2: 複数ステップの対処を続けても、系全体の窒素総量は保存される -/
theorem applyActions_preserves_totalN (s : SoilState) (actions : List MitigationAction) :
    (applyActions s actions).totalN = s.totalN := by
  induction actions generalizing s with
  | nil => rfl
  | cons a rest ih =>
      simp only [applyActions, List.foldl_cons]
      rw [ih (step s a), step_preserves_totalN]

/-- 定理3: いずれの対処も無機態窒素を増やさない（単調非増加） -/
theorem step_inorganicN_nonincreasing (s : SoilState) (a : MitigationAction) :
    (step s a).inorganicN ≤ s.inorganicN := by
  cases a <;> simp [step] <;> omega

/-- 対処後の無機態窒素が目標上限 `limit` 以下かどうかの述語 -/
def isResolved (s : SoilState) (limit : Nat) : Prop :=
  s.inorganicN ≤ limit

/-! ### 実行例 -/

-- 初期状態：無機態窒素が 100（過多）ある土壌
def initialSoil : SoilState :=
  { inorganicN := 100, organicN := 0, plantN := 0, gasN := 0, leachedN := 0, carbon := 50 }

-- 対処プラン：
--   1. もみ殻等で炭素 400 を投入
--   2. 微生物に有機化させる（炭素 450 に対し最大 45 まで有機化）
--   3. クリーニングクロップで 35 を吸収除去
--   4. 残りの一部（10）を脱窒させる
def remediationPlan : List MitigationAction :=
  [ .addCarbon 400
  , .immobilize 50
  , .plantUptake 35
  , .denitrify 10
  ]

#eval applyActions initialSoil remediationPlan
-- 期待される出力:
-- { inorganicN := 10, organicN := 45, plantN := 35, gasN := 10, leachedN := 0, carbon := 0 }

-- 対処後に無機態窒素が目標値 (20) 以下になっていることの証明
theorem plan_resolves_excess :
    isResolved (applyActions initialSoil remediationPlan) 20 := by
  decide
