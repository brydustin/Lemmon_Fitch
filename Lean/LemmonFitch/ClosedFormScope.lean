/-
Port of LF_Closed_Form_Scope.thy: item lists placed at a scope path, where they
sit in the whole proof, and what it takes for their lines to check.
-/
import LemmonFitch.ClosedFormRenaming

namespace LF
set_option linter.unusedSimpArgs false

/-! ## Items with no assumption line, premise, or subproof ending in a subproof -/

mutual
def cleanItem : FItem → Bool
  | .line _ _ r => r != .assume && r != .premise
  | .sub _ _ body =>
      cleanItems body && !body.isEmpty && (body.getLast?.map FItem.isLine).getD false
def cleanItems : List FItem → Bool
  | [] => true
  | it :: its => cleanItem it && cleanItems its
end

theorem cleanItems_iff : ∀ {its : List FItem},
    cleanItems its = true ↔ ∀ it ∈ its, cleanItem it = true
  | [] => by simp [cleanItems]
  | it :: its => by simp [cleanItems, cleanItems_iff]

theorem cleanItems_append {xs ys : List FItem} :
    cleanItems (xs ++ ys) = true ↔ cleanItems xs = true ∧ cleanItems ys = true := by
  simp only [cleanItems_iff, List.mem_append]
  constructor
  · intro h; exact ⟨fun it hi => h it (Or.inl hi), fun it hi => h it (Or.inr hi)⟩
  · rintro ⟨h1, h2⟩ it (hi | hi)
    · exact h1 it hi
    · exact h2 it hi

mutual
theorem clean_noAssume : ∀ {it : FItem}, cleanItem it = true → noAssumeLinesItem it = true
  | .line _ _ r, h => by
      simp only [cleanItem, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      simp [noAssumeLinesItem, h.1]
  | .sub _ _ body, h => by
      simp only [cleanItem, Bool.and_eq_true] at h
      exact cleans_noAssume h.1.1
theorem cleans_noAssume : ∀ {its : List FItem}, cleanItems its = true →
    noAssumeLinesItems its = true
  | [], _ => rfl
  | it :: its, h => by
      simp only [cleanItems, Bool.and_eq_true] at h
      simp [noAssumeLinesItems, clean_noAssume h.1, cleans_noAssume h.2]
end

mutual
theorem clean_lastIsLine : ∀ {it : FItem}, cleanItem it = true → lastIsLineItem it = true
  | .line _ _ _, _ => rfl
  | .sub _ _ body, h => by
      simp only [cleanItem, Bool.and_eq_true] at h
      obtain ⟨⟨h1, _⟩, h3⟩ := h
      simp only [lastIsLineItem, cleans_lastIsLine h1, Bool.true_and]
      cases hl : body.getLast? with
      | none => simp [hl] at h3
      | some it => simp [hl] at h3 ⊢; exact h3
theorem cleans_lastIsLine : ∀ {its : List FItem}, cleanItems its = true →
    lastIsLineItems its = true
  | [], _ => rfl
  | it :: its, h => by
      simp only [cleanItems, Bool.and_eq_true] at h
      simp [lastIsLineItems, clean_lastIsLine h.1, cleans_lastIsLine h.2]
end

mutual
theorem clean_noPremise : ∀ {it : FItem} {p : List Nat} {fl : FLine},
    cleanItem it = true → fl ∈ flatItem it p → fl.flRule ≠ .premise
  | .line _ _ r, _, _, h, hm => by
      simp only [flatItem, List.mem_singleton] at hm; subst hm
      simp only [cleanItem, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      exact h.2
  | .sub _ _ body, _, _, h, hm => by
      simp only [flatItem, List.mem_cons] at hm
      simp only [cleanItem, Bool.and_eq_true] at h
      rcases hm with rfl | hm
      · simp
      · exact cleans_noPremise h.1.1 hm
theorem cleans_noPremise : ∀ {its : List FItem} {p : List Nat} {fl : FLine},
    cleanItems its = true → fl ∈ flatItems its p → fl.flRule ≠ .premise
  | [], _, _, _, hm => by simp [flatItems] at hm
  | it :: its, _, _, h, hm => by
      simp only [cleanItems, Bool.and_eq_true] at h
      simp only [flatItems, List.mem_append] at hm
      rcases hm with hm | hm
      · exact clean_noPremise h.1 hm
      · exact cleans_noPremise h.2 hm
end

/-! ## Where items sit in the whole proof -/

def within (F : FitchProof) (its : List FItem) (path : List Nat) : Prop :=
  (∀ fl ∈ flatItems its path, fl ∈ flatten F) ∧ (∀ r ∈ subrefsItems its path, r ∈ subrefs F)

theorem within_append {F : FitchProof} {xs ys : List FItem} {p : List Nat} :
    within F (xs ++ ys) p ↔ within F xs p ∧ within F ys p := by
  simp only [within, flatItems_append, subrefsItems_append, List.mem_append]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨fun fl h => h1 fl (Or.inl h), fun r h => h2 r (Or.inl h)⟩,
      ⟨fun fl h => h1 fl (Or.inr h), fun r h => h2 r (Or.inr h)⟩⟩
  · rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
    exact ⟨fun fl h => h.elim (a1 fl) (b1 fl), fun r h => h.elim (a2 r) (b2 r)⟩

theorem within_cons {F : FitchProof} {x : FItem} {ys : List FItem} {p : List Nat} :
    within F (x :: ys) p ↔ within F [x] p ∧ within F ys p :=
  within_append (xs := [x])

theorem within_line {F : FitchProof} {n : Nat} {f : Fm} {r : FRule} {p : List Nat}
    (h : within F [.line n f r] p) : ⟨n, f, r, p⟩ ∈ flatten F :=
  h.1 _ (by simp [flatItems, flatItem])

theorem within_sub {F : FitchProof} {a : Nat} {f : Fm} {body : List FItem} {p : List Nat}
    (h : within F [.sub a f body] p) :
    within F body (p ++ [a]) ∧ ⟨a, f, .assume, p ++ [a]⟩ ∈ flatten F ∧
      ((a, subLastLine a f body), p) ∈ subrefs F := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨⟨fun fl hf => h1 fl ?_, fun r hr => h2 r ?_⟩, h1 _ ?_, h2 _ ?_⟩ <;>
    simp_all [flatItems, flatItem, subrefsItems, subrefsItem]

theorem within_top (F : FitchProof) : within F F [] :=
  ⟨fun _ h => h, fun _ h => h⟩

/-- A line in the whole proof that a line at `path` may cite. -/
def avail (F : FitchProof) (path : List Nat) (n : Nat) (f : Fm) : Prop :=
  ∃ r sc, (⟨n, f, r, sc⟩ : FLine) ∈ flatten F ∧ sc <+: path

theorem avail_mono {F : FitchProof} {p q : List Nat} {n : Nat} {f : Fm}
    (h : avail F p n f) : avail F (p ++ q) n f := by
  obtain ⟨r, sc, hm, pre⟩ := h
  exact ⟨r, sc, hm, pre.trans (List.prefix_append p q)⟩

theorem avail_line {F : FitchProof} {n : Nat} {f : Fm} {r : FRule} {p : List Nat}
    (h : (⟨n, f, r, p⟩ : FLine) ∈ flatten F) : avail F p n f :=
  ⟨r, p, h, List.prefix_refl p⟩

theorem avail_top {F : FitchProof} {n : Nat} {f : Fm} {r : FRule} {p : List Nat}
    (h : (⟨n, f, r, []⟩ : FLine) ∈ flatten F) : avail F p n f :=
  ⟨r, [], h, List.nil_prefix⟩

/-! ## Reading the whole proof when its line numbers are distinct -/

abbrev distinctNums (F : FitchProof) : Prop := ((flatten F).map FLine.flNum).Nodup

theorem flatten_unique {F : FitchProof} (d : distinctNums F) {fl fl' : FLine}
    (h : fl ∈ flatten F) (h' : fl' ∈ flatten F) (e : fl.flNum = fl'.flNum) : fl = fl' := by
  have a := findFL_mem d h
  have b := findFL_mem d h'
  rw [e, b] at a
  exact (Option.some.inj a).symm

theorem delta_lookup_distinct {F : FitchProof} (d : distinctNums F) {fl : FLine}
    (hfl : fl ∈ flatten F) :
    fmAt (δ F) fl.flNum = some fl.flFm ∧ justAt (δ F) fl.flNum = some fl.flRule.toLemmon := by
  have h : (fl.flNum, fl.flFm, fl.flRule.toLemmon) ∈
      (δ F).map (fun l => (l.lineNumber, l.formula, l.justification)) := by
    rw [delta, deltaAux_triples]; simp only [List.map_nil, List.nil_append]
    exact List.mem_map_of_mem (f := fun fl => (fl.flNum, fl.flFm, fl.flRule.toLemmon)) hfl
  obtain ⟨l, hl, e⟩ := List.mem_map.1 h
  simp only [Prod.mk.injEq] at e
  have nd : ((δ F).map PLine.lineNumber).Nodup := by rw [delta_nums]; exact d
  have lk := lookupLine_mem nd hl
  rw [e.1] at lk
  simp [fmAt, justAt, lk, e.2.1, e.2.2]

theorem avail_fmAt {F : FitchProof} (d : distinctNums F) {p : List Nat} {n : Nat} {f : Fm}
    (h : avail F p n f) : fmAt (δ F) n = some f := by
  obtain ⟨r, sc, hm, _⟩ := h
  exact (delta_lookup_distinct d hm).1

theorem head_isAssumptionLine {F : FitchProof} (d : distinctNums F) {a : Nat} {f : Fm}
    {sc : List Nat} (h : (⟨a, f, .assume, sc⟩ : FLine) ∈ flatten F) :
    isAssumptionLine (δ F) a = true := by
  have := (delta_lookup_distinct d h).2
  simp only at this
  simp [isAssumptionLine, this, FRule.toLemmon]

theorem avail_findFL {F : FitchProof} (d : distinctNums F) {p : List Nat} {n : Nat} {f : Fm}
    (h : avail F p n f) : ∃ fl', findFL (flatten F) n = some fl' ∧ fl'.flScope <+: p := by
  obtain ⟨r, sc, hm, pre⟩ := h
  exact ⟨_, findFL_mem d hm, pre⟩

theorem scopeOf_line {F : FitchProof} (d : distinctNums F) {n : Nat} {f : Fm} {r : FRule}
    {p : List Nat} (h : (⟨n, f, r, p⟩ : FLine) ∈ flatten F) {x : Nat} :
    x ∈ scopeOf F n ↔ x ∈ premiseLines F ∨ x ∈ p := by
  have := findFL_mem d h
  simp only at this
  rw [mem_scopeOf, scopePath, this]

/-- The assumptions in scope at a line are the premises and the heads of its path. -/
theorem depFms_scope {F : FitchProof} (d : distinctNums F) {n : Nat} {f : Fm} {r : FRule}
    {p : List Nat} (m : (⟨n, f, r, p⟩ : FLine) ∈ flatten F) {g : Fm}
    (hg : g ∈ depFms (δ F) (scopeOf F n)) :
    ∃ fl' ∈ flatten F, fl'.flFm = g ∧ (fl'.flRule = .premise ∨ fl'.flNum ∈ p) := by
  simp only [depFms, List.mem_map, List.mem_filter, decide_eq_true_eq] at hg
  obtain ⟨l, ⟨hl, ln⟩, rfl⟩ := hg
  have h : (l.lineNumber, l.formula, l.justification) ∈
      (flatten F).map (fun fl => (fl.flNum, fl.flFm, fl.flRule.toLemmon)) := by
    have := List.mem_map_of_mem (f := fun l : PLine => (l.lineNumber, l.formula, l.justification)) hl
    rw [delta, deltaAux_triples] at this
    simpa using this
  obtain ⟨fl', hfl', e⟩ := List.mem_map.1 h
  simp only [Prod.mk.injEq] at e
  rcases (scopeOf_line d m).1 ln with hp | hp
  · simp only [premiseLines, List.mem_map, List.mem_filter, beq_iff_eq] at hp
    obtain ⟨fp, ⟨hfp, hr⟩, hn⟩ := hp
    have : fp = fl' := flatten_unique d hfp hfl' (by rw [hn, e.1])
    subst this
    exact ⟨fp, hfp, e.2.1, Or.inl hr⟩
  · exact ⟨fl', hfl', e.2.1, Or.inr (by rw [e.1]; exact hp)⟩

/-! ## A line that checks -/

def goodLine (F : FitchProof) (fl : FLine) : Prop :=
  citationOK F fl = true ∧
    (fl.flRule ≠ .assume → fl.flRule ≠ .premise →
      ruleOK (δ F) fl.flFm (depFms (δ F) (scopeOf F fl.flNum)) fl.flRule.toLemmon = true)

def allGood (F : FitchProof) (its : List FItem) (p : List Nat) : Prop :=
  ∀ fl ∈ flatItems its p, goodLine F fl

theorem allGood_nil (F : FitchProof) (p : List Nat) : allGood F [] p := by
  simp [allGood, flatItems]

theorem allGood_append {F : FitchProof} {xs ys : List FItem} {p : List Nat} :
    allGood F (xs ++ ys) p ↔ allGood F xs p ∧ allGood F ys p := by
  simp only [allGood, flatItems_append, List.mem_append]
  constructor
  · intro h; exact ⟨fun fl hf => h fl (Or.inl hf), fun fl hf => h fl (Or.inr hf)⟩
  · rintro ⟨h1, h2⟩ fl (hf | hf)
    · exact h1 fl hf
    · exact h2 fl hf

theorem allGood_cons {F : FitchProof} {x : FItem} {ys : List FItem} {p : List Nat} :
    allGood F (x :: ys) p ↔ allGood F [x] p ∧ allGood F ys p :=
  allGood_append (xs := [x])

theorem allGood_sub {F : FitchProof} {a : Nat} {f : Fm} {body : List FItem} {p : List Nat}
    (h : allGood F body (p ++ [a])) : allGood F [.sub a f body] p := by
  intro fl hf
  simp only [flatItems, flatItem, List.append_nil, List.mem_cons] at hf
  rcases hf with rfl | hf
  · exact ⟨by simp [citationOK, FRule.citedLines, FRule.citedSubs], fun h _ => absurd rfl h⟩
  · exact h fl hf

theorem goodLine_intro {F : FitchProof} (d : distinctNums F) {n : Nat} {f : Fm} {r : FRule}
    {p : List Nat}
    (lines : ∀ m ∈ r.citedLines, m < n ∧ ∃ g, avail F p m g)
    (subs : ∀ s ∈ r.citedSubs, s.2 < n ∧ (s, p) ∈ subrefs F)
    (rule : r ≠ .assume → r ≠ .premise →
      ruleOK (δ F) f (depFms (δ F) (scopeOf F n)) r.toLemmon = true) :
    allGood F [.line n f r] p := by
  intro fl hf
  simp only [flatItems, flatItem, List.append_nil, List.mem_singleton] at hf
  subst hf
  refine ⟨?_, rule⟩
  simp only [citationOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  refine ⟨fun m hm => ?_, fun s hs => ?_⟩
  · obtain ⟨lt, g, av⟩ := lines m hm
    obtain ⟨fl', hf', pre⟩ := avail_findFL d av
    rw [hf']
    exact ⟨lt, List.isPrefixOf_iff_prefix.2 pre⟩
  · obtain ⟨lt, sr⟩ := subs s hs
    exact ⟨lt, by simpa using sr⟩

end LF
