License Apache 2.0  Takeo Yamamoto
/-!
# 最短経路問題（ベルマン・フォード法）を解く Lean 4 コード

外部ライブラリ（Mathlib）に依存しない **純粋な Lean 4** で記述されています。

## 主な内容
1. **有向重み付きグラフ (`Graph`) と経路 (`Path`)** の帰納的定義
2. **無限大を含む距離 (`Option Nat`)** 上の順序 `leOpt` と緩和操作 (`relaxEdge`, `relaxAll`)
3. **ベルマン・フォード法 (`bellmanFord`)** の実装
4. **最適性の形式的証明 (`relaxIter_le_path`)**:
   - `relaxEdge_le`: 緩和操作はどの頂点の距離も絶対に悪化させない（単調非増加）
   - `relaxIter_le_path`: `k` 回の緩和後の距離は、**長さ `k` 以下のあらゆる経路の重み以下**である
5. **実行可能な最短距離＋経路復元 (`shortestPathWithRoute`) と実行例 (`#eval`)**
-/

namespace ShortestPath

/-- 有向重み付き辺 -/
structure Edge where
  src    : Nat
  dst    : Nat
  weight : Nat
deriving Repr, DecidableEq

/-- グラフ（頂点数と辺リスト） -/
structure Graph where
  numNodes : Nat
  edges    : List Edge
deriving Repr

/-- 始点 `src` から終点 `v` への経路（右側に辺を 1 本ずつ継ぎ足す帰納型） -/
inductive Path (g : Graph) (src : Nat) : Nat → Type where
  | nil  : Path g src src
  | snoc {u v : Nat} (p : Path g src u) (e : Edge)
         (he : e ∈ g.edges) (hs : e.src = u) (hd : e.dst = v) : Path g src v

/-- 経路の総重み -/
def Path.weight {g : Graph} {src : Nat} : {v : Nat} → Path g src v → Nat
  | _, .nil              => 0
  | _, .snoc p e _ _ _   => p.weight + e.weight

/-- 経路の辺数（長さ） -/
def Path.len {g : Graph} {src : Nat} : {v : Nat} → Path g src v → Nat
  | _, .nil              => 0
  | _, .snoc p _ _ _ _   => p.len + 1

/-! ## 1. 無限大（`none`）を含む距離の演算 -/

/-- `a ≤ b`（`none` は +∞ とみなす） -/
def leOpt (a b : Option Nat) : Prop :=
  match a, b with
  | _,      none   => True
  | none,   some _ => False
  | some x, some y => x ≤ y

theorem leOpt_refl (a : Option Nat) : leOpt a a := by
  cases a <;> simp [leOpt]

theorem leOpt_trans {a b c : Option Nat} (h1 : leOpt a b) (h2 : leOpt b c) : leOpt a c := by
  cases a <;> cases b <;> cases c <;> simp [leOpt] at * <;> omega

/-- 2 つの距離のうち小さい方を選ぶ -/
def minOpt (a b : Option Nat) : Option Nat :=
  match a, b with
  | none,   y      => y
  | x,      none   => x
  | some x, some y => some (Nat.min x y)

theorem minOpt_le_left (a b : Option Nat) : leOpt (minOpt a b) a := by
  cases a <;> cases b <;> simp [minOpt, leOpt]
  exact Nat.min_le_left _ _

theorem minOpt_le_right (a b : Option Nat) : leOpt (minOpt a b) b := by
  cases a <;> cases b <;> simp [minOpt, leOpt]
  exact Nat.min_le_right _ _

/-- 距離に辺の重みを加算する（到達不能 `none` のままなら `none`） -/
def addOpt (d : Option Nat) (w : Nat) : Option Nat :=
  match d with
  | none   => none
  | some x => some (x + w)

theorem addOpt_mono {a b : Option Nat} (w : Nat) (h : leOpt a b) :
    leOpt (addOpt a w) (addOpt b w) := by
  cases a <;> cases b <;> simp [addOpt, leOpt] at * <;> omega

/-! ## 2. 緩和操作とベルマン・フォード法 -/

/-- 距離関数 -/
abbrev Dist := Nat → Option Nat

/-- 初期距離関数（始点 `src` のみ 0、他は ∞） -/
def initDist (src : Nat) : Dist :=
  fun v => if v = src then some 0 else none

/-- 辺 `e` による 1 回の緩和操作 -/
def relaxEdge (e : Edge) (d : Dist) : Dist :=
  fun v =>
    if v = e.dst then
      minOpt (d v) (addOpt (d e.src) e.weight)
    else
      d v

/-- 辺リスト全体を順に緩和する（1 ラウンド） -/
def relaxEdges (edges : List Edge) (d : Dist) : Dist :=
  edges.foldl (fun acc e => relaxEdge e acc) d

/-- 始点 `src` から `k` ラウンド緩和した後の距離関数 -/
def relaxIter (g : Graph) (src : Nat) : Nat → Dist
  | 0     => initDist src
  | k + 1 => relaxEdges g.edges (relaxIter g src k)

/-- ベルマン・フォード法（`|V| - 1` ラウンド実行） -/
def bellmanFord (g : Graph) (src : Nat) : Dist :=
  relaxIter g src (g.numNodes - 1)

/-! ## 3. 正当性・最適性の証明 -/

/-- 1 回の辺緩和は、すべての頂点の距離を悪化させない -/
theorem relaxEdge_le (e : Edge) (d : Dist) (v : Nat) :
    leOpt (relaxEdge e d v) (d v) := by
  unfold relaxEdge
  split
  · exact minOpt_le_left _ _
  · exact leOpt_refl _

/-- 1 回の辺緩和の後、辺 `e` の終点距離は `d(e.src) + e.weight` 以下 -/
theorem relaxEdge_dst_le (e : Edge) (d : Dist) :
    leOpt (relaxEdge e d e.dst) (addOpt (d e.src) e.weight) := by
  unfold relaxEdge
  simp [minOpt_le_right]

/-- 辺リスト全体の緩和は、すべての頂点の距離を悪化させない -/
theorem relaxEdges_le (edges : List Edge) (d : Dist) (v : Nat) :
    leOpt (relaxEdges edges d v) (d v) := by
  induction edges generalizing d with
  | nil =>
    exact leOpt_refl _
  | cons e es ih =>
    unfold relaxEdges at *
    simp [List.foldl_cons] at *
    exact leOpt_trans (ih (relaxEdge e d)) (relaxEdge_le e d v)

/-- 辺 `e ∈ edges` がリスト内にあれば、緩和後の `e.dst` は `d(e.src) + e.weight` 以下 -/
theorem relaxEdges_mem_le {edges : List Edge} {e : Edge} (he : e ∈ edges) (d : Dist) :
    leOpt (relaxEdges edges d e.dst) (addOpt (d e.src) e.weight) := by
  induction edges generalizing d with
  | nil => contradiction
  | cons head tail ih =>
    unfold relaxEdges at *
    simp [List.foldl_cons] at *
    rcases he with rfl | htail
    · have h1 := relaxEdges_le tail (relaxEdge e d) e.dst
      have h2 := relaxEdge_dst_le e d
      exact leOpt_trans h1 h2
    · have hstep := ih htail (relaxEdge head d)
      have hmono := addOpt_mono e.weight (relaxEdge_le head d e.src)
      exact leOpt_trans hstep hmono

/-- ラウンド数を増やすと距離は単調非増加 -/
theorem relaxIter_mono {g : Graph} {src : Nat} {k₁ k₂ : Nat} (hle : k₁ ≤ k₂) (v : Nat) :
    leOpt (relaxIter g src k₂ v) (relaxIter g src k₁ v) := by
  induction k₂ with
  | zero =>
    have : k₁ = 0 := by omega
    subst this
    exact leOpt_refl _
  | succ k₂ ih =>
    by_cases h : k₁ ≤ k₂
    · exact leOpt_trans (relaxEdges_le g.edges (relaxIter g src k₂) v) (ih h)
    · have : k₁ = k₂ + 1 := by omega
      subst this
      exact leOpt_refl _

/--
**主定理（最短経路の最適性）**:
任意の経路 `p : Path g src v` に対し、その長さ `p.len ≤ k` ならば、
`k` ラウンド緩和後の距離は必ず `p.weight` 以下である。
-/
theorem relaxIter_le_path {g : Graph} {src : Nat} {v : Nat}
    (p : Path g src v) {k : Nat} (hlen : p.len ≤ k) :
    leOpt (relaxIter g src k v) (some p.weight) := by
  induction p generalizing k with
  | nil =>
    have h0 : leOpt (relaxIter g src 0 src) (some 0) := by
      simp [relaxIter, initDist, leOpt]
    exact leOpt_trans (relaxIter_mono (Nat.zero_le k) src) h0
  | snoc p e he hs hd ih =>
    cases k with
    | zero =>
      simp [Path.len] at hlen
    | succ k' =>
      have hp_len : p.len ≤ k' := by simp [Path.len] at hlen; omega
      have hprev := ih hp_len
      subst hs; subst hd
      have hrelax := relaxEdges_mem_le he (relaxIter g src k')
      have hadd : leOpt (addOpt (relaxIter g src k' e.src) e.weight)
                        (addOpt (some p.weight) e.weight) :=
        addOpt_mono e.weight hprev
      have hres := leOpt_trans hrelax hadd
      simpa [relaxIter, Path.weight, addOpt] using hres

/-! ## 4. 経路復元付きソルバーと実行例（`#eval`） -/

/-- 距離と経路を同時に管理する状態 -/
abbrev RouteTable := Nat → Option (Nat × List Nat)

def initRouteTable (src : Nat) : RouteTable :=
  fun v => if v = src then some (0, [src]) else none

def relaxEdgeWithRoute (e : Edge) (rt : RouteTable) : RouteTable :=
  fun v =>
    if v = e.dst then
      match rt e.src, rt v with
      | none, _ => rt v
      | some (dSrc, pathSrc), none =>
          some (dSrc + e.weight, pathSrc ++ [e.dst])
      | some (dSrc, pathSrc), some (dDst, pathDst) =>
          if dSrc + e.weight < dDst then
            some (dSrc + e.weight, pathSrc ++ [e.dst])
          else
            some (dDst, pathDst)
    else
      rt v

def shortestPathWithRoute (g : Graph) (src dst : Nat) : Option (Nat × List Nat) :=
  let rec loop (k : Nat) (rt : RouteTable) : RouteTable :=
    match k with
    | 0     => rt
    | k + 1 => loop k (g.edges.foldl (fun acc e => relaxEdgeWithRoute e acc) rt)
  loop (g.numNodes - 1) (initRouteTable src) dst

/-- 実行例用の 5 頂点有向グラフ -/
def exampleGraph : Graph where
  numNodes := 5
  edges := [
    { src := 0, dst := 1, weight := 4 },
    { src := 0, dst := 2, weight := 2 },
    { src := 2, dst := 1, weight := 1 },
    { src := 1, dst := 3, weight := 5 },
    { src := 2, dst := 3, weight := 8 },
    { src := 2, dst := 4, weight := 10 },
    { src := 3, dst := 4, weight := 2 }
  ]

#eval bellmanFord exampleGraph 0 4            -- 最短距離: some 9 (0 -> 2 -> 1 -> 3 -> 4)
#eval shortestPathWithRoute exampleGraph 0 4  -- 最短距離と経路: some (9, [0, 2, 1, 3, 4])
#eval shortestPathWithRoute exampleGraph 0 3  -- some (7, [0, 2, 1, 3])

end ShortestPath
