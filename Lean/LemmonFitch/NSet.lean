/-
Finite sets of natural numbers, represented as strictly increasing lists.
This stands in for Isabelle's `nat set` in dependency columns: the
representation is canonical, so `=` is set equality.
-/

namespace LF

def sinsert (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x < y then x :: y :: ys else if x = y then y :: ys else y :: sinsert x ys

theorem mem_sinsert {x z : Nat} : ∀ {l : List Nat}, z ∈ sinsert x l ↔ z = x ∨ z ∈ l
  | [] => by simp [sinsert]
  | y :: ys => by
      unfold sinsert
      split
      · simp
      · split
        · subst_vars; simp
        · have := @mem_sinsert x z ys
          simp only [List.mem_cons, this]; grind

theorem sorted_sinsert {x : Nat} : ∀ {l : List Nat}, l.Pairwise (· < ·) →
    (sinsert x l).Pairwise (· < ·)
  | [], _ => by simp [sinsert]
  | y :: ys, h => by
      unfold sinsert
      have hy := List.pairwise_cons.1 h
      split
      · rename_i hxy
        refine List.pairwise_cons.2 ⟨?_, h⟩
        intro z hz
        rcases List.mem_cons.1 hz with rfl | hz
        · exact hxy
        · exact Nat.lt_trans hxy (hy.1 z hz)
      · split
        · exact h
        · refine List.pairwise_cons.2 ⟨?_, sorted_sinsert hy.2⟩
          intro z hz
          rcases mem_sinsert.1 hz with rfl | hz
          · omega
          · exact hy.1 z hz

theorem eq_of_sorted_mem_iff : ∀ {l₁ l₂ : List Nat}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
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
      apply eq_of_sorted_mem_iff p₁.2 p₂.2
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

structure NSet where
  toList : List Nat
  sorted : toList.Pairwise (· < ·)

namespace NSet

instance : DecidableEq NSet := fun a b =>
  if h : a.toList = b.toList then isTrue (by cases a; cases b; simp_all)
  else isFalse (by intro e; subst e; exact h rfl)

instance : Membership Nat NSet := ⟨fun s x => x ∈ s.toList⟩

instance (x : Nat) (s : NSet) : Decidable (x ∈ s) :=
  inferInstanceAs (Decidable (x ∈ s.toList))

theorem mem_def {x : Nat} {s : NSet} : x ∈ s ↔ x ∈ s.toList := Iff.rfl

@[ext] theorem ext {s t : NSet} (h : ∀ x, x ∈ s ↔ x ∈ t) : s = t := by
  cases s; cases t
  simp only [mk.injEq]
  exact eq_of_sorted_mem_iff ‹_› ‹_› h

def empty : NSet := ⟨[], List.Pairwise.nil⟩
instance : EmptyCollection NSet := ⟨empty⟩

@[simp] theorem not_mem_empty (x : Nat) : x ∉ (∅ : NSet) := by
  simp [mem_def, EmptyCollection.emptyCollection, empty]

def insert (x : Nat) (s : NSet) : NSet := ⟨sinsert x s.toList, sorted_sinsert s.sorted⟩

@[simp] theorem mem_insert {x z : Nat} {s : NSet} : z ∈ insert x s ↔ z = x ∨ z ∈ s := mem_sinsert

def single (x : Nat) : NSet := insert x ∅

@[simp] theorem mem_single {x z : Nat} : z ∈ single x ↔ z = x := by simp [single]

def ofList (l : List Nat) : NSet := l.foldr insert ∅

@[simp] theorem mem_ofList {z : Nat} : ∀ {l : List Nat}, z ∈ ofList l ↔ z ∈ l
  | [] => by simp [ofList]
  | x :: xs => by
      have := @mem_ofList z xs
      simp only [ofList, List.foldr_cons] at this ⊢
      simp [this]

def union (s t : NSet) : NSet := s.toList.foldr insert t

instance : Union NSet := ⟨union⟩

@[simp] theorem mem_union {z : Nat} {s t : NSet} : z ∈ s ∪ t ↔ z ∈ s ∨ z ∈ t := by
  show z ∈ s.toList.foldr insert t ↔ _
  rw [mem_def (s := s)]
  induction s.toList with
  | nil => simp
  | cons x xs ih => simp [ih, or_assoc]

def erase (s : NSet) (x : Nat) : NSet := ⟨s.toList.filter (· ≠ x), s.sorted.filter _⟩

@[simp] theorem mem_erase {x z : Nat} {s : NSet} : z ∈ s.erase x ↔ z ∈ s ∧ z ≠ x := by
  simp [erase, mem_def]

def sUnion (l : List NSet) : NSet := l.foldr (· ∪ ·) ∅

@[simp] theorem mem_sUnion {z : Nat} : ∀ {l : List NSet}, z ∈ sUnion l ↔ ∃ s ∈ l, z ∈ s
  | [] => by simp [sUnion]
  | s :: ss => by
      have := @mem_sUnion z ss
      simp only [sUnion, List.foldr_cons] at this ⊢
      simp [this]

def map (f : Nat → Nat) (s : NSet) : NSet := ofList (s.toList.map f)

@[simp] theorem mem_map {f : Nat → Nat} {z : Nat} {s : NSet} : z ∈ s.map f ↔ ∃ x ∈ s, f x = z := by
  show z ∈ ofList _ ↔ _
  rw [mem_ofList]; simp [mem_def]

instance : HasSubset NSet := ⟨fun s t => ∀ x, x ∈ s → x ∈ t⟩

instance (s t : NSet) : Decidable (s ⊆ t) :=
  if h : s.toList.all (fun x => decide (x ∈ t)) then
    isTrue (fun x hx => by simpa using List.all_eq_true.1 h x hx)
  else isFalse (fun hs => h (List.all_eq_true.2 (fun x hx => by simpa using hs x hx)))

theorem subset_def {s t : NSet} : s ⊆ t ↔ ∀ x, x ∈ s → x ∈ t := Iff.rfl

instance : Repr NSet := ⟨fun s _ => repr s.toList⟩

end NSet

/-- Literal notation: `⦃1, 2⦄` is the set `{1, 2}`. -/
syntax "⦃" term,* "⦄" : term
macro_rules
  | `(⦃ $xs,* ⦄) => `(NSet.ofList [$xs,*])

end LF
