/-
Port of LF_Span.thy: a subproof occupies a contiguous block of the flattened
proof, from its assumption line to its last line.  So a line lies inside a
subproof exactly when its number lies between the subproof's endpoints
(`subs_span`), which is what makes Theorem 10 provable as the paper states it.
-/
import LemmonFitch.Conjecture27

namespace LF

/-! ## Subproofs as objects -/

structure Sub where
  a : Nat
  fa : Fm
  body : List FItem
  deriving DecidableEq, Repr

def Sub.item (s : Sub) : FItem := .sub s.a s.fa s.body
def Sub.last (s : Sub) : Nat := subLastLine s.a s.fa s.body
def flatSub (s : Sub) (p : List Nat) : List FLine := flatItem s.item p

theorem flatSub_eq (s : Sub) (p : List Nat) :
    flatSub s p = ⟨s.a, s.fa, .assume, p ++ [s.a]⟩ :: flatItems s.body (p ++ [s.a]) := by
  simp [flatSub, Sub.item, flatItem]

mutual
def subsItem : FItem → List Nat → List (Sub × List Nat)
  | .line _ _ _, _ => []
  | .sub a fa body, path => (⟨a, fa, body⟩, path) :: subsItems body (path ++ [a])
def subsItems : List FItem → List Nat → List (Sub × List Nat)
  | [], _ => []
  | it :: its, path => subsItem it path ++ subsItems its path
end

def subs (F : FitchProof) : List (Sub × List Nat) := subsItems F []

/-! ## subs and subrefs carry the same subproofs -/

mutual
theorem subs_subrefs_item {s : Sub} {p : List Nat} :
    ∀ (it : FItem) (path : List Nat), (s, p) ∈ subsItem it path →
      ((s.a, s.last), p) ∈ subrefsItem it path
  | .line _ _ _, _, h => by simp [subsItem] at h
  | .sub a fa body, path, h => by
      simp only [subsItem, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | h
      · simp [subrefsItem, Sub.last]
      · simp [subrefsItem, subs_subrefs_items body _ h]
theorem subs_subrefs_items {s : Sub} {p : List Nat} :
    ∀ (its : List FItem) (path : List Nat), (s, p) ∈ subsItems its path →
      ((s.a, s.last), p) ∈ subrefsItems its path
  | [], _, h => by simp [subsItems] at h
  | it :: its, path, h => by
      simp only [subsItems, List.mem_append] at h
      simp only [subrefsItems, List.mem_append]
      rcases h with h | h
      · exact Or.inl (subs_subrefs_item it path h)
      · exact Or.inr (subs_subrefs_items its path h)
end

mutual
theorem subrefs_subs_item {a c : Nat} {p : List Nat} :
    ∀ (it : FItem) (path : List Nat), ((a, c), p) ∈ subrefsItem it path →
      ∃ s, (s, p) ∈ subsItem it path ∧ s.a = a ∧ s.last = c
  | .line _ _ _, _, h => by simp [subrefsItem] at h
  | .sub a' fa body, path, h => by
      simp only [subrefsItem, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨⟨rfl, rfl⟩, rfl⟩ | h
      · exact ⟨⟨a, fa, body⟩, by simp [subsItem], rfl, rfl⟩
      · obtain ⟨s, hs, h1, h2⟩ := subrefs_subs_items body _ h
        exact ⟨s, by simp [subsItem, hs], h1, h2⟩
theorem subrefs_subs_items {a c : Nat} {p : List Nat} :
    ∀ (its : List FItem) (path : List Nat), ((a, c), p) ∈ subrefsItems its path →
      ∃ s, (s, p) ∈ subsItems its path ∧ s.a = a ∧ s.last = c
  | [], _, h => by simp [subrefsItems] at h
  | it :: its, path, h => by
      simp only [subrefsItems, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨s, hs, h1, h2⟩ := subrefs_subs_item it path h
        exact ⟨s, by simp [subsItems, hs], h1, h2⟩
      · obtain ⟨s, hs, h1, h2⟩ := subrefs_subs_items its path h
        exact ⟨s, by simp [subsItems, hs], h1, h2⟩
end

theorem subs_subrefs_proof {F : FitchProof} {s : Sub} {p : List Nat} (h : (s, p) ∈ subs F) :
    ((s.a, s.last), p) ∈ subrefs F := subs_subrefs_items F [] h

theorem subrefs_subs_proof {F : FitchProof} {a c : Nat} {p : List Nat}
    (h : ((a, c), p) ∈ subrefs F) : ∃ s, (s, p) ∈ subs F ∧ s.a = a ∧ s.last = c :=
  subrefs_subs_items F [] h

/-! ## Scopes only grow inward -/

mutual
theorem flat_scope_prefix_item {fl : FLine} :
    ∀ (it : FItem) (path : List Nat), fl ∈ flatItem it path → path <+: fl.flScope
  | .line _ _ _, path, h => by simp [flatItem] at h; subst h; exact List.prefix_refl _
  | .sub a fa body, path, h => by
      simp only [flatItem, List.mem_cons] at h
      rcases h with rfl | h
      · exact List.prefix_append _ _
      · exact (List.prefix_append path [a]).trans (flat_scope_prefix_items body _ h)
theorem flat_scope_prefix_items {fl : FLine} :
    ∀ (its : List FItem) (path : List Nat), fl ∈ flatItems its path → path <+: fl.flScope
  | [], _, h => by simp [flatItems] at h
  | it :: its, path, h => by
      simp only [flatItems, List.mem_append] at h
      rcases h with h | h
      · exact flat_scope_prefix_item it path h
      · exact flat_scope_prefix_items its path h
end

/-! ## A subproof occupies a contiguous block -/

mutual
theorem subs_block_item {s : Sub} {p : List Nat} :
    ∀ (it : FItem) (path : List Nat), (s, p) ∈ subsItem it path →
      ∃ as bs, flatItem it path = as ++ flatSub s p ++ bs
  | .line _ _ _, _, h => by simp [subsItem] at h
  | .sub a fa body, path, h => by
      simp only [subsItem, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | h
      · exact ⟨[], [], by simp [flatSub, Sub.item]⟩
      · obtain ⟨as, bs, e⟩ := subs_block_items body _ h
        exact ⟨⟨a, fa, .assume, path ++ [a]⟩ :: as, bs, by simp [flatItem, e]⟩
theorem subs_block_items {s : Sub} {p : List Nat} :
    ∀ (its : List FItem) (path : List Nat), (s, p) ∈ subsItems its path →
      ∃ as bs, flatItems its path = as ++ flatSub s p ++ bs
  | [], _, h => by simp [subsItems] at h
  | it :: its, path, h => by
      simp only [subsItems, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨as, bs, e⟩ := subs_block_item it path h
        exact ⟨as, bs ++ flatItems its path, by simp [flatItems, e]⟩
      · obtain ⟨as, bs, e⟩ := subs_block_items its path h
        exact ⟨flatItem it path ++ as, bs, by simp [flatItems, e]⟩
end

theorem subs_block_proof {F : FitchProof} {s : Sub} {p : List Nat} (h : (s, p) ∈ subs F) :
    ∃ as bs, flatten F = as ++ flatSub s p ++ bs := subs_block_items F [] h

/-- Every line of a subproof's block lies one level inside the subproof's path. -/
theorem flatSub_scope {s : Sub} {p : List Nat} {fl : FLine} (h : fl ∈ flatSub s p) :
    p ++ [s.a] <+: fl.flScope := by
  rw [flatSub_eq] at h
  rcases List.mem_cons.1 h with rfl | h
  · exact List.prefix_refl _
  · exact flat_scope_prefix_items _ _ h

theorem subs_assume_mem_item {s : Sub} {q path : List Nat} {it : FItem}
    (h : (s, q) ∈ subsItem it path) : s.a ∈ (flatItem it path).map FLine.flNum := by
  obtain ⟨as, bs, e⟩ := subs_block_item it path h
  rw [e, flatSub_eq]; simp

theorem subs_assume_mem_items {s : Sub} {q path : List Nat} {its : List FItem}
    (h : (s, q) ∈ subsItems its path) : s.a ∈ (flatItems its path).map FLine.flNum := by
  obtain ⟨as, bs, e⟩ := subs_block_items its path h
  rw [e, flatSub_eq]; simp

-- A number in a line's scope beyond the current level names a subproof
-- containing the line.
mutual
theorem scope_mem_sub_item {fl : FLine} {n : Nat} :
    ∀ (it : FItem) (path : List Nat), fl ∈ flatItem it path → n ∈ fl.flScope → n ∉ path →
      ∃ s q, (s, q) ∈ subsItem it path ∧ s.a = n ∧ fl ∈ flatSub s q
  | .line _ _ _, path, h, hn, hp => by
      simp [flatItem] at h; subst h; exact absurd hn hp
  | .sub a fa body, path, h, hn, hp => by
      have hs : (⟨a, fa, body⟩, path) ∈ subsItem (.sub a fa body) path := by simp [subsItem]
      by_cases hna : n = a
      · subst hna; exact ⟨⟨n, fa, body⟩, path, hs, rfl, h⟩
      · simp only [flatItem, List.mem_cons] at h
        rcases h with rfl | h
        · simp only [List.mem_append, List.mem_singleton] at hn
          exact absurd (hn.resolve_left hp) hna
        · have hp' : n ∉ path ++ [a] := by simp [hp, hna]
          obtain ⟨s, q, h1, h2, h3⟩ := scope_mem_sub_items body _ h hn hp'
          exact ⟨s, q, by simp [subsItem, h1], h2, h3⟩
theorem scope_mem_sub_items {fl : FLine} {n : Nat} :
    ∀ (its : List FItem) (path : List Nat), fl ∈ flatItems its path → n ∈ fl.flScope → n ∉ path →
      ∃ s q, (s, q) ∈ subsItems its path ∧ s.a = n ∧ fl ∈ flatSub s q
  | [], _, h, _, _ => by simp [flatItems] at h
  | it :: its, path, h, hn, hp => by
      simp only [flatItems, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨s, q, h1, h2, h3⟩ := scope_mem_sub_item it path h hn hp
        exact ⟨s, q, by simp [subsItems, h1], h2, h3⟩
      · obtain ⟨s, q, h1, h2, h3⟩ := scope_mem_sub_items its path h hn hp
        exact ⟨s, q, by simp [subsItems, h1], h2, h3⟩
end

/-! ## A subproof is determined by its assumption line -/

mutual
theorem subs_unique_item {s s' : Sub} {q q' : List Nat} :
    ∀ (it : FItem) (path : List Nat), (s, q) ∈ subsItem it path → (s', q') ∈ subsItem it path →
      ((flatItem it path).map FLine.flNum).Nodup → s.a = s'.a → s = s' ∧ q = q'
  | .line _ _ _, _, h, _, _, _ => by simp [subsItem] at h
  | .sub a fa body, path, h, h', hd, he => by
      simp only [flatItem, List.map_cons, List.nodup_cons] at hd
      simp only [subsItem, List.mem_cons, Prod.mk.injEq] at h h'
      rcases h with ⟨rfl, rfl⟩ | h <;> rcases h' with ⟨rfl, rfl⟩ | h'
      · exact ⟨rfl, rfl⟩
      · have := subs_assume_mem_items h'; rw [← he] at this; exact absurd this hd.1
      · have := subs_assume_mem_items h; rw [he] at this; exact absurd this hd.1
      · exact subs_unique_items body _ h h' hd.2 he
theorem subs_unique_items {s s' : Sub} {q q' : List Nat} :
    ∀ (its : List FItem) (path : List Nat), (s, q) ∈ subsItems its path →
      (s', q') ∈ subsItems its path →
      ((flatItems its path).map FLine.flNum).Nodup → s.a = s'.a → s = s' ∧ q = q'
  | [], _, h, _, _, _ => by simp [subsItems] at h
  | it :: its, path, h, h', hd, he => by
      simp only [flatItems, List.map_append, List.nodup_append] at hd
      simp only [subsItems, List.mem_append] at h h'
      rcases h with h | h <;> rcases h' with h' | h'
      · exact subs_unique_item it path h h' hd.1 he
      · exact absurd rfl (hd.2.2 _ (subs_assume_mem_item h) _ (he ▸ subs_assume_mem_items h'))
      · exact absurd rfl (hd.2.2 _ (subs_assume_mem_item h') _ (he.symm ▸ subs_assume_mem_items h))
      · exact subs_unique_items its path h h' hd.2.1 he
end

theorem subs_unique_proof {F : FitchProof} {s s' : Sub} {q q' : List Nat}
    (hd : ((flatten F).map FLine.flNum).Nodup) (h : (s, q) ∈ subs F) (h' : (s', q') ∈ subs F)
    (he : s.a = s'.a) : s = s' ∧ q = q' :=
  subs_unique_items F [] h h' hd he

mutual
theorem subs_lastIsLine_item {s : Sub} {q : List Nat} :
    ∀ (it : FItem) (path : List Nat), (s, q) ∈ subsItem it path → lastIsLineItem it = true →
      lastIsLineItem s.item = true
  | .line _ _ _, _, h, _ => by simp [subsItem] at h
  | .sub a fa body, path, h, hl => by
      simp only [subsItem, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | h
      · exact hl
      · simp only [lastIsLineItem, Bool.and_eq_true] at hl
        exact subs_lastIsLine_items body _ h hl.1
theorem subs_lastIsLine_items {s : Sub} {q : List Nat} :
    ∀ (its : List FItem) (path : List Nat), (s, q) ∈ subsItems its path →
      lastIsLineItems its = true → lastIsLineItem s.item = true
  | [], _, h, _ => by simp [subsItems] at h
  | it :: its, path, h, hl => by
      simp only [lastIsLineItems, Bool.and_eq_true] at hl
      simp only [subsItems, List.mem_append] at h
      rcases h with h | h
      · exact subs_lastIsLine_item it path h hl.1
      · exact subs_lastIsLine_items its path h hl.2
end

/-! ## The span of a subproof -/

theorem pairwise_lt_getLast {xs : List Nat} (h : xs.Pairwise (· < ·)) (ne : xs ≠ []) :
    ∀ y ∈ xs, y ≤ xs.getLast ne := by
  intro y hy
  have e := List.dropLast_concat_getLast ne
  rw [← e] at h hy
  rcases List.mem_append.1 hy with hy | hy
  · exact Nat.le_of_lt (List.pairwise_append.1 h |>.2.2 y hy _ (by simp))
  · simp at hy; omega

/-- **The span theorem.** A line of a well-formed Fitch proof lies inside a
given subproof exactly when its number lies between the subproof's endpoints. -/
theorem subs_span_structural {F : FitchProof} {s : Sub} {p : List Nat} {fl : FLine}
    (srt : ((flatten F).map FLine.flNum).Pairwise (· < ·)) (lilF : lastIsLineItems F = true)
    (sp : (s, p) ∈ subs F) (hfl : fl ∈ flatten F) :
    (p ++ [s.a] <+: fl.flScope) ↔ (s.a ≤ fl.flNum ∧ fl.flNum ≤ s.last) := by
  have nd : ((flatten F).map FLine.flNum).Nodup := srt.imp Nat.ne_of_lt
  have lil : lastIsLineItem s.item = true := subs_lastIsLine_items F [] sp lilF
  obtain ⟨as, bs, split⟩ := subs_block_proof sp
  obtain ⟨f, r, hlast⟩ := subLastLine_last (a := s.a) (fa := s.fa) (body := s.body) p lil
  have hlast' : (flatSub s p).getLast? = some ⟨s.last, f, r, p ++ [s.a]⟩ := hlast
  -- sortedness, split into the three parts
  rw [split, List.map_append, List.map_append, List.pairwise_append, List.pairwise_append] at srt
  obtain ⟨⟨-, sb, S1'⟩, -, S3'⟩ := srt
  have S3 : ∀ x ∈ (flatSub s p).map FLine.flNum, ∀ y ∈ bs.map FLine.flNum, x < y :=
    fun x hx y hy => S3' x (List.mem_append_right _ hx) y hy
  -- the block runs from the assumption line to the last line
  have blk_ne : (flatSub s p).map FLine.flNum ≠ [] := by simp [flatSub_eq]
  have hd_blk : ((flatSub s p).map FLine.flNum).head blk_ne = s.a := by simp [flatSub_eq]
  have last_blk : ((flatSub s p).map FLine.flNum).getLast blk_ne = s.last := by
    have := List.getLast?_eq_some_getLast blk_ne
    rw [List.getLast?_map, hlast'] at this
    simp only [Option.map_some, Option.some.injEq] at this
    exact this.symm
  have ain : s.a ∈ (flatSub s p).map FLine.flNum := by simp [flatSub_eq]
  have cin : s.last ∈ (flatSub s p).map FLine.flNum := by
    rw [← last_blk]; exact List.getLast_mem _
  have inblk : ∀ g ∈ flatSub s p, s.a ≤ g.flNum ∧ g.flNum ≤ s.last := by
    intro g hg
    have m : g.flNum ∈ (flatSub s p).map FLine.flNum := List.mem_map_of_mem hg
    constructor
    · rw [flatSub_eq] at hg sb
      simp only [List.map_cons, List.pairwise_cons] at sb
      rcases List.mem_cons.1 hg with rfl | hg
      · exact Nat.le_refl _
      · exact Nat.le_of_lt (sb.1 _ (List.mem_map_of_mem hg))
    · rw [← last_blk]; exact pairwise_lt_getLast sb blk_ne _ m
  have memblk : fl ∈ flatSub s p ↔ (s.a ≤ fl.flNum ∧ fl.flNum ≤ s.last) := by
    refine ⟨inblk fl, fun R => ?_⟩
    rw [split] at hfl
    rcases List.mem_append.1 hfl with hfl | hfl
    · rcases List.mem_append.1 hfl with hfl | hfl
      · have := S1' _ (List.mem_map_of_mem hfl) _ ain; omega
      · exact hfl
    · have := S3 _ cin _ (List.mem_map_of_mem hfl); omega
  rw [← memblk]
  constructor
  · intro pref
    have ha : s.a ∈ fl.flScope := pref.subset (by simp)
    obtain ⟨s', q', h1, h2, h3⟩ := scope_mem_sub_items F [] hfl ha (by simp)
    obtain ⟨rfl, rfl⟩ := subs_unique_proof nd h1 sp h2
    exact h3
  · exact flatSub_scope

theorem subs_span {F : FitchProof} {s : Sub} {p : List Nat} {fl : FLine} (wf : fitchWF F)
    (sp : (s, p) ∈ subs F) (hfl : fl ∈ flatten F) :
    (p ++ [s.a] <+: fl.flScope) ↔ (s.a ≤ fl.flNum ∧ fl.flNum ≤ s.last) :=
  subs_span_structural wf.1 wf.2.2.2.2.1 sp hfl

end LF
