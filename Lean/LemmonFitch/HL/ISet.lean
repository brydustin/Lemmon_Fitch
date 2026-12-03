/-
Finite sets of integers as strictly increasing lists: the `int set` of the HL
dependency columns.  A copy of NSet over Int; `=` is set equality.
-/

namespace LF

def isinsert (x : Int) : List Int → List Int
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else if x = y then y :: ys else y :: isinsert x ys

theorem mem_isinsert {x z : Int} : ∀ {l : List Int}, z ∈ isinsert x l ↔ z = x ∨ z ∈ l
  | [] => by simp [isinsert]
  | y :: ys => by
      unfold isinsert
      split
      · simp
      · split
        · subst_vars; simp
        · have := @mem_isinsert x z ys
          simp only [List.mem_cons, this]; grind

theorem sorted_isinsert {x : Int} : ∀ {l : List Int}, l.Pairwise (· < ·) →
    (isinsert x l).Pairwise (· < ·)
  | [], _ => by simp [isinsert]
  | y :: ys, h => by
      unfold isinsert
      have hy := List.pairwise_cons.1 h
      split
      · rename_i hxy
        refine List.pairwise_cons.2 ⟨?_, h⟩
        intro z hz
        rcases List.mem_cons.1 hz with rfl | hz
        · exact hxy
        · exact Int.lt_trans hxy (hy.1 z hz)
      · split
        · exact h
        · refine List.pairwise_cons.2 ⟨?_, sorted_isinsert hy.2⟩
          intro z hz
          rcases mem_isinsert.1 hz with rfl | hz
          · omega
          · exact hy.1 z hz

theorem ieq_of_sorted_mem_iff : ∀ {l₁ l₂ : List Int}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
    (∀ z, z ∈ l₁ ↔ z ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, h => by have := (h y).2 (by simp); simp at this
  | x :: _, [], _, _, h => by have := (h x).1 (by simp); simp at this
  | x :: xs, y :: ys, h₁, h₂, h => by
      have p₁ := List.pairwise_cons.1 h₁
      have p₂ := List.pairwise_cons.1 h₂
      have hxy : x = y := by
        have hx := (h x).1 (by simp)
        have hy := (h y).2 (by simp)
        rcases List.mem_cons.1 hx with hx | hx
        · exact hx
        rcases List.mem_cons.1 hy with hy | hy
        · exact hy.symm
        have := p₂.1 x hx; have := p₁.1 y hy; omega
      subst hxy
      congr 1
      apply ieq_of_sorted_mem_iff p₁.2 p₂.2
      intro z
      constructor
      · intro hz
        have := p₁.1 z hz
        rcases List.mem_cons.1 ((h z).1 (List.mem_cons_of_mem _ hz)) with rfl | h'
        · omega
        · exact h'
      · intro hz
        have := p₂.1 z hz
        rcases List.mem_cons.1 ((h z).2 (List.mem_cons_of_mem _ hz)) with rfl | h'
        · omega
        · exact h'

structure ISet where
  toList : List Int
  sorted : toList.Pairwise (· < ·)

namespace ISet

instance : DecidableEq ISet := fun a b =>
  if h : a.toList = b.toList then isTrue (by cases a; cases b; simp_all)
  else isFalse (by intro e; subst e; exact h rfl)

instance : Membership Int ISet := ⟨fun s x => x ∈ s.toList⟩

instance (x : Int) (s : ISet) : Decidable (x ∈ s) :=
  inferInstanceAs (Decidable (x ∈ s.toList))

theorem mem_def {x : Int} {s : ISet} : x ∈ s ↔ x ∈ s.toList := Iff.rfl

@[ext] theorem ext {s t : ISet} (h : ∀ x, x ∈ s ↔ x ∈ t) : s = t := by
  cases s; cases t
  simp only [mk.injEq]
  exact ieq_of_sorted_mem_iff ‹_› ‹_› h

def empty : ISet := ⟨[], List.Pairwise.nil⟩
instance : EmptyCollection ISet := ⟨empty⟩

@[simp] theorem not_mem_empty (x : Int) : x ∉ (∅ : ISet) := by
  simp [mem_def, EmptyCollection.emptyCollection, empty]

def insert (x : Int) (s : ISet) : ISet := ⟨isinsert x s.toList, sorted_isinsert s.sorted⟩

@[simp] theorem mem_insert {x z : Int} {s : ISet} : z ∈ insert x s ↔ z = x ∨ z ∈ s := mem_isinsert

def single (x : Int) : ISet := insert x ∅

@[simp] theorem mem_single {x z : Int} : z ∈ single x ↔ z = x := by simp [single]

def ofList (l : List Int) : ISet := l.foldr insert ∅

@[simp] theorem mem_ofList {z : Int} : ∀ {l : List Int}, z ∈ ofList l ↔ z ∈ l
  | [] => by simp [ofList]
  | x :: xs => by
      have := @mem_ofList z xs
      simp only [ofList, List.foldr_cons] at this ⊢
      simp [this]

def union (s t : ISet) : ISet := s.toList.foldr insert t

instance : Union ISet := ⟨union⟩

@[simp] theorem mem_union {z : Int} {s t : ISet} : z ∈ s ∪ t ↔ z ∈ s ∨ z ∈ t := by
  show z ∈ s.toList.foldr insert t ↔ _
  rw [mem_def (s := s)]
  induction s.toList with
  | nil => simp
  | cons x xs ih => simp [ih, or_assoc]

def erase (s : ISet) (x : Int) : ISet := ⟨s.toList.filter (· ≠ x), s.sorted.filter _⟩

@[simp] theorem mem_erase {x z : Int} {s : ISet} : z ∈ s.erase x ↔ z ∈ s ∧ z ≠ x := by
  simp [erase, mem_def]

def sUnion (l : List ISet) : ISet := l.foldr (· ∪ ·) ∅

@[simp] theorem mem_sUnion {z : Int} : ∀ {l : List ISet}, z ∈ sUnion l ↔ ∃ s ∈ l, z ∈ s
  | [] => by simp [sUnion]
  | s :: ss => by
      have := @mem_sUnion z ss
      simp only [sUnion, List.foldr_cons] at this ⊢
      simp [this]

def map (f : Int → Int) (s : ISet) : ISet := ofList (s.toList.map f)

@[simp] theorem mem_map {f : Int → Int} {z : Int} {s : ISet} : z ∈ s.map f ↔ ∃ x ∈ s, f x = z := by
  show z ∈ ofList _ ↔ _
  rw [mem_ofList]; simp [mem_def]

instance : HasSubset ISet := ⟨fun s t => ∀ x, x ∈ s → x ∈ t⟩

instance (s t : ISet) : Decidable (s ⊆ t) :=
  if h : s.toList.all (fun x => decide (x ∈ t)) then
    isTrue (fun x hx => by simpa using List.all_eq_true.1 h x hx)
  else isFalse (fun hs => h (List.all_eq_true.2 (fun x hx => by simpa using hs x hx)))

theorem subset_def {s t : ISet} : s ⊆ t ↔ ∀ x, x ∈ s → x ∈ t := Iff.rfl

instance : Repr ISet := ⟨fun s _ => repr s.toList⟩

end ISet

/-- Literal notation: `⟪1, 2⟫` is the set `{1, 2}`. -/
syntax "⟪" term,* "⟫" : term
macro_rules
  | `(⟪ $xs,* ⟫) => `(ISet.ofList [$xs,*])

end LF
