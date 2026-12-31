License Apache-2.0  Takeo Yamamoto
/-
  複雑ネットワーク (Lean 4、Mathlib 不要)
  グラフ・次数・優先的選択 (BA型)・スモールワールド (NW型)
-/
namespace ComplexNetwork

/-- 頂点 0..n-1 と辺のリストからなる無向グラフ (多重辺を許す) -/
structure Graph where
  n     : Nat
  edges : List (Nat × Nat)

/-- すべての辺の端点が頂点の範囲内 -/
def Valid (G : Graph) : Prop := ∀ e ∈ G.edges, e.1 < G.n ∧ e.2 < G.n

def degree (E : List (Nat × Nat)) (v : Nat) : Nat :=
  E.countP (fun e => e.1 == v) + E.countP (fun e => e.2 == v)

def sumTo (f : Nat → Nat) : Nat → Nat
  | 0     => 0
  | k + 1 => sumTo f k + f k

/-! ## 握手補題: 次数の総和 = 辺数 × 2 -/

theorem sumTo_add (f g : Nat → Nat) (n : Nat) :
    sumTo (fun v => f v + g v) n = sumTo f n + sumTo g n := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [sumTo, ih]; omega

theorem sumTo_indicator (a n : Nat) :
    sumTo (fun v => if a = v then 1 else 0) n = if a < n then 1 else 0 := by
  induction n with
  | zero => simp [sumTo]
  | succ k ih =>
    simp only [sumTo, ih]
    by_cases h1 : a < k
    · have h2 : a ≠ k := by omega
      have h3 : a < k + 1 := by omega
      simp [h1, h2, h3]
    · by_cases h2 : a = k
      · subst h2; simp
      · have h3 : ¬ a < k + 1 := by omega
        simp [h1, h2, h3]

theorem handshake (n : Nat) (E : List (Nat × Nat))
    (h : ∀ e ∈ E, e.1 < n ∧ e.2 < n) :
    sumTo (degree E) n = 2 * E.length := by
  induction E with
  | nil =>
    have z : ∀ k, sumTo (degree []) k = 0 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih => simp [sumTo, ih, degree]
    simp [z]
  | cons e E ih =>
    have he := h e (List.mem_cons_self _ _)
    have hE := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have split : degree (e :: E) = fun v =>
        degree E v + ((if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0)) := by
      funext v
      simp only [degree, List.countP_cons, beq_iff_eq]
      omega
    rw [split, sumTo_add, sumTo_add, sumTo_indicator, sumTo_indicator, hE]
    simp [he.1, he.2]
    omega

/-! ## 成長するネットワーク (優先的選択) -/

/-- 新しい頂点を追加し、targets の各頂点と結ぶ -/
def attach (G : Graph) (targets : List Nat) : Graph :=
  { n := G.n + 1, edges := targets.map (fun t => (G.n, t)) ++ G.edges }

/-- 端点リスト。頂点は次数の回数だけ現れる -/
def endpoints (G : Graph) : List Nat :=
  G.edges.flatMap (fun e => [e.1, e.2])

/-- 端点リストから一様に選ぶ = 次数に比例して頂点を選ぶ -/
def pick (G : Graph) (r : Nat) : Nat :=
  (endpoints G).getD (r % (endpoints G).length) 0

/-- 線形合同法による擬似乱数 -/
def rand (s : Nat) : Nat := (1103515245 * s + 12345) % 2147483648

/-- m 本の接続先を選ぶ -/
def choose (G : Graph) : Nat → Nat → List Nat × Nat
  | 0,     s => ([], s)
  | m + 1, s =>
    let s' := rand s
    let rest := choose G m s'
    (pick G (s' / 65536) :: rest.1, rest.2)

def seedGraph : Graph := { n := 2, edges := [(0, 1)] }

/-- t 頂点を追加する。各頂点は m + 1 本の辺を持つ -/
def grow (m seed : Nat) : Nat → Graph × Nat
  | 0     => (seedGraph, seed)
  | t + 1 =>
    let prev := grow m seed t
    let c := choose prev.1 (m + 1) prev.2
    (attach prev.1 c.1, c.2)

def ba (m seed t : Nat) : Graph := (grow m seed t).1

/-! ### 不変量 -/

theorem pick_lt (G : Graph) (hG : Valid G) (hn : 0 < G.n) (r : Nat) :
    pick G r < G.n := by
  unfold pick
  rw [List.getD_eq_getElem?_getD]
  cases h : (endpoints G)[r % (endpoints G).length]? with
  | none => simpa using hn
  | some v =>
    have hv : v ∈ endpoints G := List.mem_of_getElem? h
    simp only [endpoints, List.mem_flatMap] at hv
    obtain ⟨e, he, hv⟩ := hv
    have := hG e he
    simp at hv ⊢
    rcases hv with rfl | rfl
    · exact this.1
    · exact this.2

theorem choose_lt (G : Graph) (hG : Valid G) (hn : 0 < G.n) (m s : Nat) :
    ∀ t ∈ (choose G m s).1, t < G.n := by
  induction m generalizing s with
  | zero => simp [choose]
  | succ m ih =>
    intro t ht
    simp only [choose, List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact pick_lt G hG hn _
    · exact ih _ t ht

theorem choose_length (G : Graph) (m s : Nat) : (choose G m s).1.length = m := by
  induction m generalizing s with
  | zero => rfl
  | succ m ih => simp [choose, ih]

theorem ba_n (m seed t : Nat) : (ba m seed t).n = t + 2 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have : (ba m seed (t + 1)).n = (ba m seed t).n + 1 := rfl
    omega

theorem attach_valid (G : Graph) (hG : Valid G) (ts : List Nat)
    (h : ∀ t ∈ ts, t < G.n) : Valid (attach G ts) := by
  intro e he
  simp only [attach, List.mem_append, List.mem_map] at he ⊢
  rcases he with ⟨t, ht, rfl⟩ | he
  · have := h t ht
    exact ⟨by simp, by simp; omega⟩
  · have := hG e he
    omega

theorem ba_valid (m seed t : Nat) : Valid (ba m seed t) := by
  induction t with
  | zero =>
    intro e he
    simp [ba, grow, seedGraph] at he ⊢
    simp [he]
  | succ t ih =>
    have hn : 0 < (ba m seed t).n := by rw [ba_n]; omega
    exact attach_valid _ ih _ (choose_lt _ ih hn _ _)

theorem ba_edges (m seed t : Nat) :
    (ba m seed t).edges.length = (m + 1) * t + 1 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have : (ba m seed (t + 1)).edges.length
        = (m + 1) + (ba m seed t).edges.length := by
      show (attach (ba m seed t) _).edges.length = _
      simp [attach, choose_length]
    rw [this, ih, Nat.mul_succ]
    omega

/-- どの時点でも次数の総和は 2((m+1)t + 1) -/
theorem ba_degree_sum (m seed t : Nat) :
    sumTo (degree (ba m seed t).edges) (ba m seed t).n
      = 2 * ((m + 1) * t + 1) := by
  rw [handshake _ _ (ba_valid m seed t), ba_edges]

/-! ### 連結性 -/

inductive Reach (E : List (Nat × Nat)) : Nat → Prop
  | root : Reach E 0
  | fwd {u v} : Reach E u → (u, v) ∈ E → Reach E v
  | bwd {u v} : Reach E u → (v, u) ∈ E → Reach E v

theorem Reach.mono {E F : List (Nat × Nat)} (h : ∀ e ∈ E, e ∈ F) {v : Nat}
    (r : Reach E v) : Reach F v := by
  induction r with
  | root => exact .root
  | fwd _ e ih => exact .fwd ih (h _ e)
  | bwd _ e ih => exact .bwd ih (h _ e)

/-- 成長したネットワークは常に連結 -/
theorem ba_connected (m seed t : Nat) :
    ∀ v < (ba m seed t).n, Reach (ba m seed t).edges v := by
  induction t with
  | zero =>
    intro v hv
    have : v = 0 ∨ v = 1 := by rw [ba_n] at hv; omega
    rcases this with rfl | rfl
    · exact .root
    · exact .fwd .root (by simp [ba, grow, seedGraph])
  | succ t ih =>
    intro v hv
    have hn : 0 < (ba m seed t).n := by rw [ba_n]; omega
    have sub : ∀ e ∈ (ba m seed t).edges, e ∈ (ba m seed (t + 1)).edges := by
      intro e he
      show e ∈ (attach (ba m seed t) _).edges
      simp only [attach, List.mem_append]
      exact Or.inr he
    by_cases h : v < (ba m seed t).n
    · exact (ih v h).mono sub
    · have hv' : v = (ba m seed t).n := by
        rw [ba_n] at hv h ⊢; omega
      let w := pick (ba m seed t) (rand (grow m seed t).2 / 65536)
      have hw : Reach (ba m seed t).edges w :=
        ih w (pick_lt _ (ba_valid m seed t) hn _)
      have edge : (v, w) ∈ (ba m seed (t + 1)).edges := by
        rw [hv']
        show _ ∈ (attach (ba m seed t) (choose (ba m seed t) (m + 1) _).1).edges
        simp only [attach, choose, List.mem_append, List.mem_map]
        exact Or.inl ⟨w, List.mem_cons_self _ _, rfl⟩
      exact .bwd (hw.mono sub) edge

/-! ## 指標の計算とスモールワールド -/

def neighbors (G : Graph) (v : Nat) : List Nat :=
  (G.edges.filterMap (fun e =>
    if e.1 == v then some e.2 else if e.2 == v then some e.1 else none)).eraseDups

/-- 幅優先探索。各距離で新たに到達した頂点数の距離和を返す -/
def bfs (G : Graph) : Nat → List Nat → List Nat → Nat → Nat
  | 0,        _,       _,        _ => 0
  | fuel + 1, visited, frontier, d =>
    let next := ((frontier.flatMap (neighbors G)).eraseDups).filter
      (fun v => !visited.contains v)
    if next.isEmpty then 0
    else (d + 1) * next.length + bfs G fuel (visited ++ next) next (d + 1)

/-- 平均最短経路長 × 100 (連結グラフを仮定) -/
def avgPath100 (G : Graph) : Nat :=
  100 * sumTo (fun v => bfs G G.n [v] [v] 0) G.n / (G.n * (G.n - 1))

/-- 平均クラスタ係数 × 100 -/
def clustering100 (G : Graph) : Nat :=
  sumTo (fun v =>
    let ns := (neighbors G v).filter (· != v)
    let k := ns.length
    let links := (ns.map (fun a =>
      (neighbors G a).countP (fun b => ns.contains b && b != a))).foldl (· + ·) 0
    if k < 2 then 0 else 100 * links / (k * (k - 1))) G.n / G.n

/-- 各頂点が両側 2 個ずつと結ばれた環状格子 -/
def lattice (n : Nat) : Graph :=
  { n := n, edges := (List.range n).flatMap (fun i =>
      [(i, (i + 1) % n), (i, (i + 2) % n)]) }

/-- ランダムな近道を追加する (Newman–Watts 型) -/
def shortcuts (G : Graph) : Nat → Nat → Graph
  | 0,     _ => G
  | k + 1, s =>
    let a := rand s
    let b := rand a
    shortcuts { G with edges := (a / 65536 % G.n, b / 65536 % G.n) :: G.edges } k b

def maxDegree (G : Graph) : Nat :=
  (List.range G.n).foldl (fun acc v => max acc (degree G.edges v)) 0

-- (平均経路長×100, クラスタ係数×100, 最大次数)
def report (G : Graph) : Nat × Nat × Nat :=
  (avgPath100 G, clustering100 G, maxDegree G)

#eval report (lattice 100)
#eval report (shortcuts (lattice 100) 10 42)
#eval report (ba 1 42 98)

end ComplexNetwork
