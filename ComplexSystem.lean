License Apache-2.0 Takeo Yamamoto
/-
  複雑系の最小形式化 (Lean 4、Mathlib 不要)
  要素 + 相互作用ネットワーク + 局所規則 → 大域的なふるまい
-/
namespace ComplexSystem

/-- 要素数 n、要素の状態 S の系 -/
structure System (n : Nat) (S : Type) where
  nbrs  : Fin n → List (Fin n)        -- 相互作用ネットワーク
  rule  : Fin n → S → List S → S      -- 局所規則: 自分の状態と近傍の状態

abbrev Config (n : Nat) (S : Type) := Fin n → S

variable {n : Nat} {S : Type}

/-- 全要素の同期更新 -/
def step (M : System n S) (c : Config n S) : Config n S :=
  fun i => M.rule i (c i) ((M.nbrs i).map c)

/-- t ステップ後の状態 -/
def run (M : System n S) : Nat → Config n S → Config n S
  | 0,     c => c
  | t + 1, c => step M (run M t c)

/-- 平衡状態 -/
def Equilibrium (M : System n S) (c : Config n S) : Prop := step M c = c

/-- i の結果に t ステップ以内で影響しうる要素 (因果円錐) -/
def cone (M : System n S) : Nat → Fin n → List (Fin n)
  | 0,     i => [i]
  | t + 1, i => cone M t i ++ (M.nbrs i).flatMap (cone M t)

/-! ## 一般定理 -/

theorem run_add (M : System n S) (a b : Nat) (c : Config n S) :
    run M (a + b) c = run M a (run M b c) := by
  induction a with
  | zero => simp [run]
  | succ a ih => rw [Nat.succ_add]; simp [run, ih]

/-- 平衡状態は時間が経っても変わらない -/
theorem equilibrium_stays (M : System n S) (c : Config n S)
    (h : Equilibrium M c) (t : Nat) : run M t c = c := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [run, ih]; exact h

/-- 一度同じ状態に戻れば、以後は周期的 (アトラクタ) -/
theorem periodic_after_return (M : System n S) (c : Config n S) (m p : Nat)
    (h : run M (p + m) c = run M m c) (t : Nat) :
    run M (t + (p + m)) c = run M (t + m) c := by
  rw [run_add M t (p + m), run_add M t m, h]

/-- 局所性: 因果円錐の中で初期状態が一致すれば、t ステップ後の i も一致する -/
theorem locality (M : System n S) (t : Nat) (i : Fin n) (c d : Config n S)
    (h : ∀ j ∈ cone M t i, c j = d j) : run M t c i = run M t d i := by
  induction t generalizing i with
  | zero => exact h i (by simp [cone])
  | succ t ih =>
    have self : run M t c i = run M t d i :=
      ih i (fun j hj => h j (by
        simp only [cone, List.mem_append]; exact Or.inl hj))
    have near : (M.nbrs i).map (run M t c) = (M.nbrs i).map (run M t d) := by
      apply List.map_congr_left
      intro k hk
      exact ih k (fun j hj => h j (by
        simp only [cone, List.mem_append, List.mem_flatMap]
        exact Or.inr ⟨k, hk, hj⟩))
    simp only [run, step, self, near]

/-! ## 具体例: 8 要素のリング -/

def left  (i : Fin 8) : Fin 8 := i + 7
def right (i : Fin 8) : Fin 8 := i + 1

def ring (f : Bool → Bool → Bool → Bool) : System 8 Bool where
  nbrs i := [left i, right i]
  rule _ x ns :=
    match ns with
    | [l, r] => f l x r
    | _      => x

/-- 線形な規則 (Rule 90) -/
def xorRing : System 8 Bool := ring (fun l _ r => xor l r)
/-- 非線形な規則 (多数決) -/
def majority : System 8 Bool := ring (fun l x r => (l && x) || (x && r) || (l && r))
/-- 交通流モデル (Rule 184) -/
def traffic : System 8 Bool := ring (fun l x r => (l && !x) || (x && r))

def ofList (l : List Bool) : Config 8 Bool := fun i => l.getD i.val false
def toList (c : Config 8 Bool) : List Bool := List.ofFn c
def add (c d : Config 8 Bool) : Config 8 Bool := fun i => xor (c i) (d i)
def count (c : Config 8 Bool) : Nat := (toList c).countP id

/-- 線形系では重ね合わせが成り立つ: 全体 = 部分の和 -/
theorem xor_superposition (c d : Config 8 Bool) :
    step xorRing (add c d) = add (step xorRing c) (step xorRing d) := by
  funext i
  simp only [step, xorRing, ring, add, List.map]
  cases c (left i) <;> cases c (right i) <;>
    cases d (left i) <;> cases d (right i) <;> rfl

def a : Config 8 Bool := ofList [true, false, false, false, false, false, false, false]
def b : Config 8 Bool := ofList [false, false, true, false, false, false, false, false]

/-- 非線形系では重ね合わせが破れる: 全体 ≠ 部分の和 -/
theorem majority_not_superposable :
    toList (step majority (add a b)) ≠
    toList (add (step majority a) (step majority b)) := by decide

/-- 8 ビット値から状態を作る -/
def ofNat (k : Nat) : Config 8 Bool := fun i => k.testBit i.val

/-- 保存則: 交通流では車の台数が変わらない (全 256 状態を検査) -/
theorem traffic_conserves :
    ∀ k : Fin 256, count (step traffic (ofNat k.val)) = count (ofNat k.val) := by
  set_option maxRecDepth 100000 in decide

/-! ## シミュレーション -/

def show' (c : Config 8 Bool) : String :=
  String.mk ((toList c).map (fun x => if x then '#' else '.'))

def simulate (M : System 8 Bool) (T : Nat) (c : Config 8 Bool) : List String :=
  (List.range (T + 1)).map (fun t => show' (run M t c))

def init : Config 8 Bool := ofList [true, true, true, false, true, false, false, false]

#eval simulate traffic 6 init
#eval simulate majority 4 init
#eval simulate xorRing 4 a

end ComplexSystem
