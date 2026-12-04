/-
Definitions 14–16 of the paper: directed graphs, DAGs, rooted trees, and
unfolding, with the three facts the paper states about unfolding.  The
unfolding of a rooted tree repeats no node and contains every node.  A shared
node appears more than once.  The unfolding may be exponentially larger than
the graph.

The edges form a list, so an edge listed twice is two edges.  Definition 14
has a set; `CitationGraph.lean` shows that the citation graph needs the
multiplicity.
-/

namespace LF

/-! ## Finite trees with ordered children -/

/-- A finite tree with labelled nodes, each node's children in order. -/
inductive RTree (α : Type) where
  | node : α → List (RTree α) → RTree α

namespace RTree

variable {α β : Type}

mutual
/-- The labels, the root first and then each subtree in turn. -/
def labels : RTree α → List α
  | .node a ts => a :: labelsList ts
def labelsList : List (RTree α) → List α
  | [] => []
  | t :: ts => labels t ++ labelsList ts
end

theorem labelsList_eq : ∀ ts : List (RTree α), labelsList ts = ts.flatMap labels
  | [] => rfl
  | t :: ts => by simp [labelsList, labelsList_eq ts]

@[simp] theorem labels_node (a : α) (ts : List (RTree α)) :
    (RTree.node a ts).labels = a :: ts.flatMap labels := by
  simp [labels, labelsList_eq]

/-- The number of nodes. -/
def size (t : RTree α) : Nat := t.labels.length

mutual
def map (f : α → β) : RTree α → RTree β
  | .node a ts => .node (f a) (mapList f ts)
def mapList (f : α → β) : List (RTree α) → List (RTree β)
  | [] => []
  | t :: ts => map f t :: mapList f ts
end

theorem mapList_eq (f : α → β) : ∀ ts : List (RTree α), mapList f ts = ts.map (map f)
  | [] => rfl
  | t :: ts => by simp [mapList, mapList_eq f ts]

@[simp] theorem map_node (f : α → β) (a : α) (ts : List (RTree α)) :
    (RTree.node a ts).map f = .node (f a) (ts.map (map f)) := by
  simp [map, mapList_eq]

end RTree

/-! ## Some arithmetic on lists of numbers -/

theorem sum_map_add {β : Type} (L : List β) (f g : β → Nat) :
    (L.map (fun x => f x + g x)).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons x L ih => simp [ih]; omega

theorem sum_map_zero {β : Type} (L : List β) : (L.map (fun _ => 0)).sum = 0 := by
  induction L <;> simp_all

theorem sum_comm {β γ : Type} (L1 : List β) (L2 : List γ) (f : β → γ → Nat) :
    (L1.map (fun a => (L2.map (f a)).sum)).sum = (L2.map (fun b => (L1.map (fun a => f a b)).sum)).sum := by
  induction L1 with
  | nil => simp [sum_map_zero]
  | cons a L1 ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      rw [← sum_map_add]

theorem sum_map_ite {β : Type} (L : List β) (p : β → Bool) :
    (L.map (fun x => if p x then 1 else 0)).sum = L.countP p := by
  induction L with
  | nil => simp
  | cons x L ih => simp only [List.map_cons, List.sum_cons, ih, List.countP_cons]; split <;> omega

theorem le_sum_map {β : Type} {L : List β} {x : β} (f : β → Nat) (h : x ∈ L) : f x ≤ (L.map f).sum := by
  induction L with
  | nil => simp at h
  | cons y L ih =>
      simp only [List.mem_cons] at h
      simp only [List.map_cons, List.sum_cons]
      rcases h with rfl | h
      · omega
      · have := ih h; omega

theorem length_le_sum_map {β : Type} {L : List β} (f : β → Nat) (h : ∀ x ∈ L, 1 ≤ f x) :
    L.length ≤ (L.map f).sum := by
  induction L with
  | nil => simp
  | cons y L ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      have := h y (by simp)
      have := ih (fun x hx => h x (by simp [hx])); omega

theorem nodup_of_count_le_one {β : Type} [DecidableEq β] :
    ∀ {L : List β}, (∀ a, L.count a ≤ 1) → L.Nodup
  | [], _ => List.nodup_nil
  | x :: L, h => by
      rw [List.nodup_cons]
      constructor
      · intro hx
        have := h x
        rw [List.count_cons_self] at this
        have := List.count_pos_iff.2 hx; omega
      · exact nodup_of_count_le_one (fun a => Nat.le_trans List.count_le_count_cons (h a))

/-! ## Definitions 14 and 15 -/

/-- **Definition 14**, finite: nodes, and edges as ordered pairs; the pair `(m, n)` is
an edge `m → n`, and `m` is a parent of `n`.  An edge listed twice is two edges. -/
structure Graph (α : Type) where
  nodes : List α
  edges : List (α × α)

namespace Graph

variable {α : Type} [DecidableEq α] (G : Graph α)

/-- The nodes `n` points to, in order, once per edge. -/
def succ (n : α) : List α := (G.edges.filter (fun e => e.1 == n)).map Prod.snd

/-- The edges into `n`. -/
def inEdges (n : α) : List (α × α) := G.edges.filter (fun e => e.2 == n)

/-- The number of parents of `n`, an edge listed twice counting twice. -/
def parentCount (n : α) : Nat := (G.inEdges n).length

/-- A node is shared when it has more than one parent. -/
def Shared (n : α) : Prop := 2 ≤ G.parentCount n

/-- Every edge joins two nodes. -/
def Closed : Prop := ∀ e ∈ G.edges, e.1 ∈ G.nodes ∧ e.2 ∈ G.nodes

/-- A path: a nonempty sequence of nodes, each joined to the next by an edge. -/
def IsPath : List α → Prop
  | [] => False
  | [n] => n ∈ G.nodes
  | m :: n :: rest => m ∈ G.nodes ∧ (m, n) ∈ G.edges ∧ IsPath (n :: rest)

/-- A path from `r` to `n`. -/
def PathFromTo (r n : α) (p : List α) : Prop :=
  G.IsPath p ∧ p.head? = some r ∧ p.getLast? = some n

/-- A cycle: a path with at least one edge that returns to its first node. -/
def IsCycle (p : List α) : Prop := G.IsPath p ∧ 2 ≤ p.length ∧ p.head? = p.getLast?

/-- **Definition 15.** A directed acyclic graph has no cycle. -/
def IsDAG : Prop := ∀ p, ¬ G.IsCycle p

def Reaches (r n : α) : Prop := ∃ p, G.PathFromTo r n p

/-- **Definition 15.** A rooted tree: a DAG with a root from which every node is
reachable, every node other than the root having exactly one parent. -/
structure IsRootedTree (r : α) : Prop where
  dag : G.IsDAG
  root_mem : r ∈ G.nodes
  one_parent : ∀ n ∈ G.nodes, n ≠ r → G.parentCount n = 1
  reach : ∀ n ∈ G.nodes, G.Reaches r n

/-- **Definition 16.** The unfolding from `r`, cut at depth `k`.  Its nodes are the
paths from `r`: a node listed twice among the successors of `m` gives two subtrees. -/
def unfold : Nat → α → RTree α
  | 0, r => .node r []
  | k + 1, r => .node r ((G.succ r).map (unfold k))

/-- The copies of `n` in the unfolding from `r`. -/
def copies (k : Nat) (r n : α) : Nat := (G.unfold k r).labels.count n

/-- The graph on `nodes` in which each `n` points to the entries of `f n`, in order. -/
def ofSucc (nodes : List α) (f : α → List α) : Graph α :=
  ⟨nodes, nodes.flatMap (fun n => (f n).map (fun m => (n, m)))⟩

/-- The graph with every edge turned round. -/
def reverse : Graph α := ⟨G.nodes, G.edges.map Prod.swap⟩

/-- Definition 14 as written: the edges as a set, each listed once. -/
def simple : Graph α := ⟨G.nodes, G.edges.eraseDups⟩

/-! ## Paths -/

variable {G}

omit [DecidableEq α] in
theorem isPath_cons_cons {m n : α} {rest : List α} :
    G.IsPath (m :: n :: rest) ↔ m ∈ G.nodes ∧ (m, n) ∈ G.edges ∧ G.IsPath (n :: rest) := by
  simp [IsPath]

omit [DecidableEq α] in
theorem isPath_single {n : α} : G.IsPath [n] ↔ n ∈ G.nodes := by simp [IsPath]

theorem mem_succ {m n : α} : n ∈ G.succ m ↔ (m, n) ∈ G.edges := by
  simp only [succ, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨h, rfl⟩, rfl⟩; exact h
  · intro h; exact ⟨(m, n), ⟨h, rfl⟩, rfl⟩

theorem mem_inEdges {n : α} {e : α × α} : e ∈ G.inEdges n ↔ e ∈ G.edges ∧ e.2 = n := by
  simp [inEdges]

omit [DecidableEq α] in
theorem isPath_append_edge : ∀ {p : List α} {m n : α}, G.IsPath p → p.getLast? = some m →
    (m, n) ∈ G.edges → n ∈ G.nodes → G.IsPath (p ++ [n])
  | [], _, _, h, _, _, _ => by simp [IsPath] at h
  | [a], m, n, h, hl, he, hn => by
      simp only [List.getLast?_singleton, Option.some.injEq] at hl; subst hl
      exact isPath_cons_cons.2 ⟨isPath_single.1 h, he, isPath_single.2 hn⟩
  | a :: b :: rest, m, n, h, hl, he, hn => by
      obtain ⟨ha, hab, h'⟩ := isPath_cons_cons.1 h
      have : (a :: b :: rest) ++ [n] = a :: b :: (rest ++ [n]) := rfl
      rw [this]
      exact isPath_cons_cons.2 ⟨ha, hab,
        isPath_append_edge h' (by simpa using hl) he hn⟩

omit [DecidableEq α] in
theorem reaches_edge {r m n : α} (h : G.Reaches r m) (he : (m, n) ∈ G.edges) (hn : n ∈ G.nodes) :
    G.Reaches r n := by
  obtain ⟨p, hp, hh, hl⟩ := h
  refine ⟨p ++ [n], isPath_append_edge hp hl he hn, ?_, by simp⟩
  cases p with
  | nil => simp at hh
  | cons a p => simpa using hh

/-! ## A rank that rises along every edge rules out cycles -/

omit [DecidableEq α] in
theorem rank_lt_of_path (rank : α → Nat) (h : ∀ e ∈ G.edges, rank e.1 < rank e.2) :
    ∀ (p : List α) (m l : α), G.IsPath p → p.head? = some m → p.getLast? = some l →
      2 ≤ p.length → rank m < rank l
  | [], _, _, hp, _, _, _ => by simp [IsPath] at hp
  | [_], _, _, _, _, _, hl => by simp at hl
  | [a, b], m, l, hp, hm, hl, _ => by
      simp only [List.head?_cons, Option.some.injEq] at hm
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hl
      subst hm hl
      exact h _ (isPath_cons_cons.1 hp).2.1
  | a :: b :: c :: rest, m, l, hp, hm, hl, _ => by
      simp only [List.head?_cons, Option.some.injEq] at hm
      subst hm
      obtain ⟨-, hab, hp'⟩ := isPath_cons_cons.1 hp
      have := rank_lt_of_path rank h (b :: c :: rest) b l hp' rfl (by simpa using hl) (by simp)
      exact Nat.lt_trans (h _ hab) this

omit [DecidableEq α] in
theorem rank_gt_of_path (rank : α → Nat) (h : ∀ e ∈ G.edges, rank e.2 < rank e.1) :
    ∀ (p : List α) (m l : α), G.IsPath p → p.head? = some m → p.getLast? = some l →
      2 ≤ p.length → rank l < rank m
  | [], _, _, hp, _, _, _ => by simp [IsPath] at hp
  | [_], _, _, _, _, _, hl => by simp at hl
  | [a, b], m, l, hp, hm, hl, _ => by
      simp only [List.head?_cons, Option.some.injEq] at hm
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hl
      subst hm hl
      exact h _ (isPath_cons_cons.1 hp).2.1
  | a :: b :: c :: rest, m, l, hp, hm, hl, _ => by
      simp only [List.head?_cons, Option.some.injEq] at hm
      subst hm
      obtain ⟨-, hab, hp'⟩ := isPath_cons_cons.1 hp
      have := rank_gt_of_path rank h (b :: c :: rest) b l hp' rfl (by simpa using hl) (by simp)
      exact Nat.lt_trans this (h _ hab)

omit [DecidableEq α] in
theorem dag_of_rank_lt (rank : α → Nat) (h : ∀ e ∈ G.edges, rank e.1 < rank e.2) : G.IsDAG := by
  rintro p ⟨hp, hlen, hhl⟩
  cases p with
  | nil => simp at hlen
  | cons a p =>
      have hl : (a :: p).getLast? = some a := by rw [← hhl]; rfl
      exact Nat.lt_irrefl _ (rank_lt_of_path rank h (a :: p) a a hp rfl hl hlen)

omit [DecidableEq α] in
theorem dag_of_rank_gt (rank : α → Nat) (h : ∀ e ∈ G.edges, rank e.2 < rank e.1) : G.IsDAG := by
  rintro p ⟨hp, hlen, hhl⟩
  cases p with
  | nil => simp at hlen
  | cons a p =>
      have hl : (a :: p).getLast? = some a := by rw [← hhl]; rfl
      exact Nat.lt_irrefl _ (rank_gt_of_path rank h (a :: p) a a hp rfl hl hlen)

/-! ## Counting the copies of a node in the unfolding -/

variable (G)

theorem labels_unfold_succ (k : Nat) (r : α) :
    (G.unfold (k + 1) r).labels = r :: (G.succ r).flatMap (fun m => (G.unfold k m).labels) := by
  simp [unfold, RTree.labels_node, List.flatMap_map]

theorem copies_zero (r n : α) : G.copies 0 r n = if r = n then 1 else 0 := by
  simp [copies, unfold, RTree.labels_node, List.count_cons]

/-- Counting by the first edge of a path. -/
theorem copies_succ (k : Nat) (r n : α) :
    G.copies (k + 1) r n = (if r = n then 1 else 0) + ((G.succ r).map (fun m => G.copies k m n)).sum := by
  simp only [copies, labels_unfold_succ, List.count_cons, List.count_flatMap, beq_iff_eq]
  simp only [Function.comp_def]
  split <;> omega

omit [DecidableEq α] in
theorem filter_count_swap [DecidableEq α] (E : List (α × α)) (r n : α) :
    ((E.filter (fun e => e.1 == r)).map (fun e => if e.2 = n then 1 else 0)).sum =
      ((E.filter (fun e => e.2 == n)).map (fun e => if r = e.1 then 1 else 0)).sum := by
  induction E with
  | nil => simp
  | cons e E ih =>
      have sw : (r = e.1) ↔ (e.1 = r) := eq_comm
      by_cases h1 : e.1 = r <;> by_cases h2 : e.2 = n <;>
        simp [h1, h2, sw, ih] <;> omega

theorem succ_count (r n : α) :
    ((G.succ r).map (fun m => if m = n then 1 else 0)).sum =
      ((G.inEdges n).map (fun e => if r = e.1 then 1 else 0)).sum := by
  simp only [succ, inEdges, List.map_map, Function.comp_def]
  exact filter_count_swap G.edges r n

/-- Counting by the last edge of a path: a copy of `n` is the root, or a copy of a
parent of `n` one level up. -/
theorem copies_last (k : Nat) (r n : α) :
    G.copies (k + 1) r n =
      (if r = n then 1 else 0) + ((G.inEdges n).map (fun e => G.copies k r e.1)).sum := by
  induction k generalizing r with
  | zero =>
      rw [copies_succ]
      simp only [copies_zero]
      rw [succ_count]
  | succ k ih =>
      rw [copies_succ]
      simp only [ih]
      rw [sum_map_add, succ_count]
      simp only [copies_succ]
      rw [sum_map_add, sum_comm]

theorem copies_pos_of_path : ∀ (p : List α) (k : Nat) (r n : α), G.PathFromTo r n p →
    p.length ≤ k + 1 → 1 ≤ G.copies k r n
  | [], _, _, _, ⟨hp, _, _⟩, _ => by simp [IsPath] at hp
  | [a], k, r, n, ⟨_, hh, hl⟩, _ => by
      simp only [List.head?_cons, Option.some.injEq] at hh
      simp only [List.getLast?_singleton, Option.some.injEq] at hl
      subst hh hl
      cases k with
      | zero => simp [copies_zero]
      | succ k => rw [copies_succ]; simp
  | a :: b :: rest, k, r, n, ⟨hp, hh, hl⟩, hlen => by
      simp only [List.head?_cons, Option.some.injEq] at hh
      subst hh
      obtain ⟨-, hab, hp'⟩ := isPath_cons_cons.1 hp
      cases k with
      | zero => simp at hlen
      | succ k =>
          rw [copies_succ]
          have ih := copies_pos_of_path (b :: rest) k b n ⟨hp', rfl, by simpa using hl⟩
            (by simp at hlen ⊢; omega)
          have := le_sum_map (fun m => G.copies k m n) (mem_succ.2 hab)
          omega

theorem labels_unfold_mem (hc : G.Closed) {r : α} (hr : r ∈ G.nodes) :
    ∀ k, ∀ x ∈ (G.unfold k r).labels, x ∈ G.nodes := by
  intro k
  induction k generalizing r with
  | zero => intro x hx; simp [unfold, RTree.labels_node] at hx; rw [hx]; exact hr
  | succ k ih =>
      intro x hx
      rw [labels_unfold_succ] at hx
      simp only [List.mem_cons, List.mem_flatMap] at hx
      rcases hx with rfl | ⟨m, hm, hx⟩
      · exact hr
      · exact ih (hc _ (mem_succ.1 hm)).2 x hx

/-! ## The unfolding of a rooted tree is the tree itself -/

variable {G}

theorem root_no_parent {r : α} (T : G.IsRootedTree r) (hc : G.Closed) : G.inEdges r = [] := by
  rw [List.eq_nil_iff_forall_not_mem]
  rintro ⟨p, q⟩ he
  rw [mem_inEdges] at he
  obtain ⟨he, rfl⟩ := he
  obtain ⟨path, hpath, hh, hl⟩ := T.reach p (hc _ he).1
  apply T.dag (path ++ [q])
  refine ⟨isPath_append_edge hpath hl he T.root_mem, by simp; cases path <;> simp_all, ?_⟩
  cases path with
  | nil => simp at hh
  | cons a path =>
      simp only [List.head?_cons, Option.some.injEq] at hh
      rw [List.getLast?_concat, hh]; rfl

/-- In a rooted tree no node is repeated in the unfolding. -/
theorem tree_copies_le_one {r : α} (T : G.IsRootedTree r) (hc : G.Closed) :
    ∀ k n, G.copies k r n ≤ 1 := by
  intro k
  induction k with
  | zero => intro n; rw [copies_zero]; split <;> omega
  | succ k ih =>
      intro n
      rw [copies_last]
      by_cases hn : r = n
      · subst hn; simp [root_no_parent T hc]
      · rw [ite_eq_right hn]
        by_cases hm : n ∈ G.nodes
        · have h1 := T.one_parent n hm (Ne.symm hn)
          unfold parentCount at h1
          obtain ⟨e, he⟩ := List.length_eq_one_iff.1 h1
          rw [he]; simpa using ih e.1
        · have : G.inEdges n = [] := by
            rw [List.eq_nil_iff_forall_not_mem]
            intro e he
            rw [mem_inEdges] at he
            exact hm (he.2 ▸ (hc _ he.1).2)
          simp [this]

theorem tree_unfold_nodup {r : α} (T : G.IsRootedTree r) (hc : G.Closed) (k : Nat) :
    (G.unfold k r).labels.Nodup :=
  nodup_of_count_le_one (fun n => tree_copies_le_one T hc k n)

/-- **The unfolding of a tree is itself**: deep enough, the unfolding of a rooted tree
lists each node exactly once. -/
theorem tree_unfold_perm {r : α} (T : G.IsRootedTree r) (hc : G.Closed) (hd : G.nodes.Nodup) :
    ∃ k₀, ∀ k, k₀ ≤ k → (G.unfold k r).labels.Perm G.nodes := by
  have deep : ∀ ns : List α, (∀ n ∈ ns, n ∈ G.nodes) →
      ∃ k₀, ∀ k, k₀ ≤ k → ∀ n ∈ ns, 1 ≤ G.copies k r n := by
    intro ns
    induction ns with
    | nil => intro _; exact ⟨0, fun _ _ n hn => by simp at hn⟩
    | cons n ns ih =>
        intro hns
        obtain ⟨k₁, h₁⟩ := ih (fun x hx => hns x (by simp [hx]))
        obtain ⟨p, hp⟩ := T.reach n (hns n (by simp))
        refine ⟨max k₁ p.length, fun k hk x hx => ?_⟩
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact copies_pos_of_path G p k r x hp (by omega)
        · exact h₁ k (by omega) x hx
  obtain ⟨k₀, hk₀⟩ := deep G.nodes (fun _ h => h)
  refine ⟨k₀, fun k hk => List.perm_iff_count.2 fun a => ?_⟩
  rw [hd.count]
  by_cases ha : a ∈ G.nodes
  · rw [ite_eq_left ha]
    have := hk₀ k hk a ha
    have := tree_copies_le_one T hc k a
    simp only [copies] at *; omega
  · rw [ite_eq_right ha, List.count_eq_zero]
    exact fun h => ha (labels_unfold_mem G hc T.root_mem k a h)

/-- **Sharing repeats a node**: a node with two parents reachable from the root
appears twice in the unfolding. -/
theorem shared_copies {r n : α} {k : Nat} (hs : G.Shared n)
    (hr : ∀ e ∈ G.inEdges n, ∃ p, G.PathFromTo r e.1 p ∧ p.length ≤ k + 1) :
    2 ≤ G.copies (k + 1) r n := by
  rw [copies_last]
  have := length_le_sum_map (fun e => G.copies k r e.1) (L := G.inEdges n) (fun e he => by
    obtain ⟨p, hp, hl⟩ := hr e he
    exact copies_pos_of_path G p k r e.1 hp hl)
  unfold Shared parentCount at hs
  omega

theorem shared_not_nodup {r n : α} {k : Nat} (hs : G.Shared n)
    (hr : ∀ e ∈ G.inEdges n, ∃ p, G.PathFromTo r e.1 p ∧ p.length ≤ k + 1) :
    ¬ (G.unfold (k + 1) r).labels.Nodup := by
  intro hd
  have h2 := shared_copies hs hr
  have h1 := hd.count (a := n)
  simp only [copies] at h2
  split at h1 <;> omega

/-! ## Graphs given by successor lists -/

theorem succ_ofSucc {nodes : List α} {f : α → List α} {n : α} (hd : nodes.Nodup) (hn : n ∈ nodes) :
    (ofSucc nodes f).succ n = f n := by
  have blk : ∀ m, ((f m).map (fun x => (m, x))).filter (fun e => e.1 == n) =
      if m = n then (f m).map (fun x => (m, x)) else [] := by
    intro m
    split
    · rename_i h; subst h; rw [List.filter_eq_self]; intro e he; simp at he; obtain ⟨_, _, rfl⟩ := he; simp
    · rename_i h; rw [List.filter_eq_nil_iff]; intro e he; simp at he; obtain ⟨_, _, rfl⟩ := he; simpa using h
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hn
  have hA : n ∉ A := by
    intro h; have := (List.nodup_append.1 hd).2.2 n h n (by simp); exact this rfl
  have hB : n ∉ B := (List.nodup_cons.1 (List.nodup_append.1 hd).2.1).1
  simp only [succ, ofSucc, List.filter_flatMap, blk]
  rw [List.flatMap_append, List.flatMap_cons]
  have eA : A.flatMap (fun m => if m = n then (f m).map (fun x => (m, x)) else []) = [] := by
    rw [List.flatMap_eq_nil_iff]; intro m hm; exact ite_eq_right (fun (e : m = n) => hA (e ▸ hm))
  have eB : B.flatMap (fun m => if m = n then (f m).map (fun x => (m, x)) else []) = [] := by
    rw [List.flatMap_eq_nil_iff]; intro m hm; exact ite_eq_right (fun (e : m = n) => hB (e ▸ hm))
  rw [eA, eB]; simp [Function.comp_def]

/-! ## The unfolding may be exponentially larger -/

/-- Node `2j+2` points to `2j+1` and to `2j`; node `2j+1` points to `2j`. -/
def ladderSucc (m : Nat) : List Nat :=
  if m = 0 then [] else if m % 2 = 1 then [m - 1] else [m - 1, m - 2]

/-- A ladder of `n` rungs: `2n+1` nodes and `3n` edges. -/
def ladder (n : Nat) : Graph Nat := ofSucc (List.range (2 * n + 1)) ladderSucc

def ladderSize (m : Nat) : Nat := if m % 2 = 0 then 3 * 2 ^ (m / 2) - 2 else 3 * 2 ^ (m / 2) - 1

theorem ladderSize_even {m : Nat} (h : m % 2 = 0) : ladderSize m = 3 * 2 ^ (m / 2) - 2 := by
  simp [ladderSize, h]

theorem ladderSize_odd {m : Nat} (h : m % 2 = 1) : ladderSize m = 3 * 2 ^ (m / 2) - 1 := by
  simp [ladderSize, h]

theorem size_unfold_succ (G : Graph α) (k : Nat) (r : α) :
    (G.unfold (k + 1) r).size = 1 + ((G.succ r).map (fun m => (G.unfold k m).size)).sum := by
  simp only [RTree.size, labels_unfold_succ, List.length_cons, List.length_flatMap]
  omega

theorem ladder_unfold_size_aux (n : Nat) :
    ∀ m, m ≤ 2 * n → ∀ k, m < k → ((ladder n).unfold k m).size = ladderSize m := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro hm k hk
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hs : (ladder n).succ m = ladderSucc m :=
      succ_ofSucc List.nodup_range (List.mem_range.2 (by omega))
    rw [size_unfold_succ, hs]
    have p2 := Nat.one_le_two_pow (n := m / 2)
    unfold ladderSucc
    split
    · subst m; simp [ladderSize]
    · split
      · rename_i h0 h1
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        rw [ih (m - 1) (by omega) (by omega) k (by omega)]
        have e : (m - 1) / 2 = m / 2 := by omega
        rw [ladderSize_even (show (m - 1) % 2 = 0 by omega), ladderSize_odd h1, e]; omega
      · rename_i h0 h1
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        rw [ih (m - 1) (by omega) (by omega) k (by omega), ih (m - 2) (by omega) (by omega) k (by omega)]
        have e1 : (m - 1) / 2 = m / 2 - 1 := by omega
        have e2 : (m - 2) / 2 = m / 2 - 1 := by omega
        have e3 : 2 ^ (m / 2) = 2 * 2 ^ (m / 2 - 1) := by
          rw [← Nat.pow_succ']; congr 1; omega
        have p3 := Nat.one_le_two_pow (n := m / 2 - 1)
        rw [ladderSize_odd (show (m - 1) % 2 = 1 by omega), ladderSize_even (show (m - 2) % 2 = 0 by omega),
          ladderSize_even (show m % 2 = 0 by omega), e1, e2, e3]
        omega

/-- **Exponential unfolding.** The ladder of `n` rungs has `2n+1` nodes; its unfolding
from the top has `3·2ⁿ − 2`. -/
theorem ladder_unfold_size (n : Nat) :
    (ladder n).nodes.length = 2 * n + 1 ∧ (ladder n).IsDAG ∧
      ((ladder n).unfold (2 * n + 1) (2 * n)).size = 3 * 2 ^ n - 2 := by
  refine ⟨by simp [ladder, ofSucc], ?_, ?_⟩
  · apply dag_of_rank_gt id
    intro e he
    simp only [ladder, ofSucc, List.mem_flatMap, List.mem_map] at he
    obtain ⟨m, -, x, hx, rfl⟩ := he
    show x < m
    unfold ladderSucc at hx
    split at hx
    · simp at hx
    · split at hx <;> simp at hx <;> omega
  · rw [ladder_unfold_size_aux n (2 * n) (Nat.le_refl _) (2 * n + 1) (by omega)]
    simp [ladderSize]

end Graph

end LF
