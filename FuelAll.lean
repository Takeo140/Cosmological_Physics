/-
  燃料消費を最小にする速度計画(Lean 4、Mathlib 不要)
  条件: 到着期限内に、区間ごとの速度を選んで燃料の合計を最小にする
  ※ 燃料モデルの係数は説明用の仮の値
-/
namespace Fuel

structure Choice where
  setting : Nat  -- 速度や出力
  time    : Nat  -- 制約となる量(移動時間、または発電の余力)
  fuel    : Nat  -- 燃料
  deriving Repr

abbrev Segment := List Choice   -- その区間で選べる走り方

def time : List Choice → Nat
  | [] => 0
  | c :: cs => c.time + time cs

def fuel : List Choice → Nat
  | [] => 0
  | c :: cs => c.fuel + fuel cs

/-- 各区間から1つずつ選んだ計画 -/
inductive Plan : List Segment → List Choice → Prop
  | nil : Plan [] []
  | cons {c seg rest cs} : c ∈ seg → Plan rest cs → Plan (seg :: rest) (c :: cs)

def minOpt {β} : List (Nat × β) → Option (Nat × β)
  | [] => none
  | a :: l =>
    match minOpt l with
    | none => some a
    | some b => some (if b.1 < a.1 then b else a)

def options (next : Nat → Option (Nat × List Choice)) (T : Nat)
    (seg : Segment) : List (Nat × List Choice) :=
  seg.filterMap fun c =>
    if c.time ≤ T then
      (next (T - c.time)).map fun r => (c.fuel + r.1, c :: r.2)
    else none

/-- 残り時間 T 以内で燃料が最小の (燃料, 計画) -/
def best : List Segment → Nat → Option (Nat × List Choice)
  | [], _ => some (0, [])
  | seg :: rest, T => minOpt (options (best rest) T seg)

theorem minOpt_none {β} (l : List (Nat × β)) (h : minOpt l = none) : l = [] := by
  cases l with
  | nil => rfl
  | cons a l =>
    simp only [minOpt] at h
    split at h <;> contradiction

theorem minOpt_spec {β} : ∀ (l : List (Nat × β)) r, minOpt l = some r →
    r ∈ l ∧ ∀ x ∈ l, r.1 ≤ x.1
  | [], _, h => by simp [minOpt] at h
  | a :: l, r, h => by
    unfold minOpt at h
    split at h
    · rename_i hn
      cases h
      have e := minOpt_none l hn
      subst e
      refine ⟨List.Mem.head _, fun x hx => ?_⟩
      have e : x = a := List.mem_singleton.mp hx
      subst e
      exact Nat.le_refl _
    · rename_i b hb
      cases h
      have ih := minOpt_spec l b hb
      constructor
      · split
        · exact List.Mem.tail _ ih.1
        · exact List.Mem.head _
      · intro x hx
        rcases List.mem_cons.mp hx with e | hx'
        · subst e
          split <;> omega
        · have := ih.2 x hx'
          split <;> omega

/-- 健全性: 返る計画は実行可能で、期限を守り、燃料の値も正しい -/
theorem best_sound (segs : List Segment) : ∀ T r, best segs T = some r →
    Plan segs r.2 ∧ time r.2 ≤ T ∧ fuel r.2 = r.1 := by
  induction segs with
  | nil =>
    intro T r h
    simp [best] at h
    subst h
    exact ⟨.nil, Nat.zero_le _, rfl⟩
  | cons seg rest ih =>
    intro T r h
    simp only [best] at h
    have hm := (minOpt_spec _ _ h).1
    unfold options at hm
    obtain ⟨c, hc, he⟩ := List.mem_filterMap.mp hm
    split at he
    · rename_i ht
      cases hb : best rest (T - c.time) with
      | none => rw [hb] at he; simp at he
      | some s =>
        rw [hb] at he
        simp at he
        subst he
        have ⟨hp, htime, hfuel⟩ := ih _ _ hb
        refine ⟨.cons hc hp, ?_, ?_⟩
        · show c.time + time s.2 ≤ T
          omega
        · show c.fuel + fuel s.2 = c.fuel + s.1
          omega
    · contradiction

/-- 最適性: 期限内のどの計画よりも燃料が少ないか同じ -/
theorem best_optimal {segs cs} (hp : Plan segs cs) : ∀ T, time cs ≤ T →
    ∃ r, best segs T = some r ∧ r.1 ≤ fuel cs := by
  induction hp with
  | nil =>
    intro T _
    exact ⟨(0, []), rfl, Nat.zero_le _⟩
  | @cons c seg rest cs hc _ ih =>
    intro T hT
    simp only [time] at hT
    have ht : c.time ≤ T := by omega
    obtain ⟨r, hr, hle⟩ := ih (T - c.time) (by omega)
    have mem : (c.fuel + r.1, c :: r.2) ∈ options (best rest) T seg :=
      List.mem_filterMap.mpr ⟨c, hc, by simp [ht, hr]⟩
    simp only [best]
    cases hm : minOpt (options (best rest) T seg) with
    | none =>
      rw [minOpt_none _ hm] at mem
      cases mem
    | some m =>
      have h2 : m.1 ≤ c.fuel + r.1 := (minOpt_spec _ _ hm).2 _ mem
      refine ⟨m, rfl, ?_⟩
      simp only [fuel]
      omega

/-! ## 輸送: 車・船・航空機(係数はすべて仮の値) -/

def travel (dist v ratePerHour : Nat) : Choice :=
  { setting := v
    time    := (dist * 3600 + v - 1) / v        -- 秒(切り上げ)
    fuel    := dist * ratePerHour / v }

/-- 車: 距離 km、燃料 mL、速度 km/h -/
def car (km hill : Nat) : Segment :=
  [30, 40, 50, 60, 80, 100].map fun v =>
    travel km v (900 + (30 + hill) * v + v * v * v / 200)

/-- 船: 距離 海里、燃料 kg、速度 ノット。抵抗は速度の3乗で増える -/
def ship (nm : Nat) : Segment :=
  [10, 12, 14, 16, 18, 20].map fun v => travel nm v (200 + v * v * v / 4)

/-- 航空機: 距離 km、燃料 kg。780km/h 付近が高効率 -/
def plane (km : Nat) : Segment :=
  [700, 740, 780, 820, 860, 900].map fun v =>
    let d := (v - 780) + (780 - v)
    travel km v (2400 + d * d / 20)

/-- 期限(秒)内で燃料最小の (燃料, 区間ごとの速度) -/
def plan (trip : List Segment) (deadline : Nat) : Option (Nat × List Nat) :=
  (best trip deadline).map fun r => (r.1, r.2.map (·.setting))

/-! ## 火力発電: 需要を満たす出力配分 -/

structure Gen where
  cap   : Nat    -- 最大出力 MW
  base  : Nat    -- 運転するだけで必要な燃料
  slope : Nat    -- 出力に比例する燃料

def genChoice (g : Gen) (k : Nat) : Choice :=
  let p := g.cap * k / 4
  { setting := p
    time    := g.cap - p       -- 使わない余力
    fuel    := if p = 0 then 0 else g.base + g.slope * p / 10 + p * p / 1000 }

/-- 停止、50%、75%、100% -/
def genSegment (g : Gen) : Segment := [0, 2, 3, 4].map (genChoice g)

def totalCap : List Gen → Nat
  | [] => 0
  | g :: gs => g.cap + totalCap gs

def output : List Choice → Nat
  | [] => 0
  | c :: cs => c.setting + output cs

def dispatch (gens : List Gen) (demand : Nat) : Option (Nat × List Choice) :=
  if demand ≤ totalCap gens then
    best (gens.map genSegment) (totalCap gens - demand)
  else none

theorem gen_sum (g : Gen) (c : Choice) (h : c ∈ genSegment g) :
    c.setting + c.time = g.cap := by
  obtain ⟨k, hk, e⟩ := List.mem_map.mp h
  subst e
  show g.cap * k / 4 + (g.cap - g.cap * k / 4) = g.cap
  have : g.cap * k / 4 ≤ g.cap := by
    simp at hk
    rcases hk with rfl | rfl | rfl | rfl <;> omega
  omega

theorem supply (gens : List Gen) : ∀ cs, Plan (gens.map genSegment) cs →
    output cs + time cs = totalCap gens := by
  induction gens with
  | nil =>
    intro cs h
    cases h
    rfl
  | cons g gs ih =>
    intro cs h
    cases h with
    | cons hc hp =>
      have := gen_sum g _ hc
      have := ih _ hp
      simp only [output, time, totalCap]
      omega

/-- 返る配分は必ず需要を満たす -/
theorem dispatch_meets_demand (gens : List Gen) (demand : Nat)
    (r : Nat × List Choice) (h : dispatch gens demand = some r) :
    demand ≤ output r.2 := by
  unfold dispatch at h
  split at h
  · have hs := (best_sound _ _ _ h).1
    have := supply _ _ hs
    have := (best_sound _ _ _ h).2.1
    omega
  · contradiction

/-! ## 例 -/

#eval plan [car 10 0, car 20 0, car 5 20] 2400            -- 車: 40分以内
#eval plan [ship 100, ship 150] (18 * 3600)               -- 船: 18時間以内
#eval plan [plane 500, plane 800] 6000                    -- 航空機: 100分以内

def gens : List Gen := [⟨600, 40, 2⟩, ⟨400, 20, 3⟩, ⟨200, 8, 4⟩]
#eval (dispatch gens 800).map fun r => (r.1, r.2.map (·.setting))  -- 発電: 需要800MW

end Fuel
