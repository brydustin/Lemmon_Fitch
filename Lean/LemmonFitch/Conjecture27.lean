/-
Port of LF_Conjecture27.thy.  Conjecture 27 ("every correct Lemmon proof can
be permuted into one with a positional Fitch image") and Conjecture 28 ("every
correct Lemmon proof has a Fitch image without duplication") are false.  The
obstruction: a Lemmon proof may discharge two different assumptions at the
same line, and no renumbering removes that.
-/
import LemmonFitch.Examples

namespace LF

/-! ## Definition 9, as a predicate -/

/-- A Lemmon assumption corresponds to a premise or to a subproof head. -/
def ruleMatches (j : Just) (r : FRule) : Prop :=
  if j = .assumption then r = .premise ∨ r = .assume else r = j.toFitch

instance (j : Just) (r : FRule) : Decidable (ruleMatches j r) := by
  unfold ruleMatches; exact inferInstance

theorem ruleMatches_not_assumption {j : Just} {r : FRule} (hj : j ≠ .assumption)
    (h : ruleMatches j r) : r = j.toFitch := by
  simpa [ruleMatches, hj] using h

def lineMatches (fl : FLine) (l : PLine) : Prop :=
  fl.flNum = l.lineNumber ∧ fl.flFm = l.formula ∧ ruleMatches l.justification fl.flRule

instance (fl : FLine) (l : PLine) : Decidable (lineMatches fl l) := by
  unfold lineMatches; exact inferInstance

/-- Isabelle's `list_all2`. -/
def listAll2 {α β : Type _} (R : α → β → Prop) : List α → List β → Prop
  | [], [] => True
  | x :: xs, y :: ys => R x y ∧ listAll2 R xs ys
  | _, _ => False

def decListAll2 {α β : Type _} (R : α → β → Prop) [∀ a b, Decidable (R a b)] :
    ∀ (xs : List α) (ys : List β), Decidable (listAll2 R xs ys)
  | [], [] => isTrue trivial
  | x :: xs, y :: ys =>
      have := decListAll2 R xs ys
      inferInstanceAs (Decidable (R x y ∧ listAll2 R xs ys))
  | [], _ :: _ => isFalse id
  | _ :: _, [] => isFalse id

instance {α β : Type _} (R : α → β → Prop) [∀ a b, Decidable (R a b)] (xs : List α) (ys : List β) :
    Decidable (listAll2 R xs ys) := decListAll2 R xs ys

theorem listAll2_mem_left {α β : Type _} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, listAll2 R xs ys → ∀ x ∈ xs, ∃ y ∈ ys, R x y
  | [], [], _, _, h => by simp at h
  | x :: xs, y :: ys, h, z, hz => by
      rcases List.mem_cons.1 hz with rfl | hz
      · exact ⟨y, by simp, h.1⟩
      · obtain ⟨w, hw, hr⟩ := listAll2_mem_left h.2 z hz; exact ⟨w, by simp [hw], hr⟩
  | [], _ :: _, h, _, _ => h.elim
  | _ :: _, [], h, _, _ => h.elim

theorem listAll2_mem_right {α β : Type _} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, listAll2 R xs ys → ∀ y ∈ ys, ∃ x ∈ xs, R x y
  | [], [], _, _, h => by simp at h
  | x :: xs, y :: ys, h, z, hz => by
      rcases List.mem_cons.1 hz with rfl | hz
      · exact ⟨x, by simp, h.1⟩
      · obtain ⟨w, hw, hr⟩ := listAll2_mem_right h.2 z hz; exact ⟨w, by simp [hw], hr⟩
  | [], _ :: _, h, _, _ => h.elim
  | _ :: _, [], h, _, _ => h.elim

theorem listAll2_length {α β : Type _} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, listAll2 R xs ys → xs.length = ys.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [listAll2_length h.2]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

/-- Definition 9: flattening `F` recovers `P` line for line. -/
def positionalImage (F : FitchProof) (P : LemmonProof) : Prop := listAll2 lineMatches (flatten F) P

instance (F : FitchProof) (P : LemmonProof) : Decidable (positionalImage F P) := by
  unfold positionalImage; exact inferInstance

/-- Order forgotten: `F` carries exactly the lines of `P`. -/
def fitchImage (F : FitchProof) (P : LemmonProof) : Prop :=
  (∀ l ∈ P, ∃ fl ∈ flatten F, lineMatches fl l) ∧ (∀ fl ∈ flatten F, ∃ l ∈ P, lineMatches fl l)

def noDuplication (F : FitchProof) (P : LemmonProof) : Prop :=
  fitchImage F P ∧ (flatten F).length = P.length

theorem positionalImage_fitchImage {F : FitchProof} {P : LemmonProof} (h : positionalImage F P) :
    fitchImage F P :=
  ⟨listAll2_mem_right h, listAll2_mem_left h⟩

theorem positionalImage_noDuplication {F : FitchProof} {P : LemmonProof}
    (h : positionalImage F P) : noDuplication F P :=
  ⟨positionalImage_fitchImage h, listAll2_length h⟩

/-- Without well-formedness every proof has a positional image (lay the lines
out flat), so "positional Fitch image" must mean a well-formed one. -/
theorem positionalImage_flat (P : LemmonProof) :
    positionalImage (P.map (fun l => .line l.lineNumber l.formula l.justification.toFitch)) P := by
  unfold positionalImage flatten
  suffices ∀ Q : LemmonProof, listAll2 lineMatches
      (flatItems (Q.map (fun l => .line l.lineNumber l.formula l.justification.toFitch)) []) Q from this P
  intro Q
  induction Q with
  | nil => trivial
  | cons l ls ih =>
      refine ⟨⟨rfl, rfl, ?_⟩, ih⟩
      unfold ruleMatches; split
      · rename_i h; simp [h, Just.toFitch]
      · rfl

theorem positionalImage_always (P : LemmonProof) : ∃ F, positionalImage F P :=
  ⟨_, positionalImage_flat P⟩

/-- Non-vacuity: the running example has a well-formed positional image. -/
theorem sec2_positional_image : fitchWF sec2Fitch ∧ positionalImage sec2Fitch sec2Lemmon := by
  decide +kernel

/-! ## A late premise has no positional image at all -/

def premLate : LemmonProof :=
  [ ⟨1, Pf, .assumption, ⦃1⦄⟩
  , ⟨2, .disj Pf Rf, .orIntroL 1, ⦃1⦄⟩
  , ⟨3, Qf, .assumption, ⦃3⦄⟩ ]

theorem premLate_correct : lemmonCorrect premLate := by decide +kernel

theorem premLate_rejected : lemmonToFitchDirect premLate = .inl (.premiseLate 3 2) := by
  decide +kernel

def premLateFitchAlt : FitchProof :=
  [ .line 1 Pf .premise, .line 2 (.disj Pf Rf) (.orIntroL 1), .sub 3 Qf [] ]

theorem premLate_fitch_alt_now_rejected :
    positionalImage premLateFitchAlt premLate ∧ ¬ fitchWF premLateFitchAlt ∧
    concludesAtTop premLateFitchAlt = false := by decide +kernel

theorem assume_scope_nonempty {F : FitchProof} {fl : FLine} (wf : fitchWF F)
    (m : fl ∈ flatten F) (r : fl.flRule = .assume) : fl.flScope ≠ [] := by
  obtain ⟨n, f, r', sc⟩ := fl
  simp only at r; subst r
  have := flat_assume_scope_items F [] m wf.2.1
  intro h; simp only at h; subst h; simp at this

theorem premLate_no_positional_image : ¬ ∃ F, fitchWF F ∧ positionalImage F premLate := by
  rintro ⟨F, wf, img⟩
  unfold positionalImage at img
  match hfl : flatten F, img with
  | [fl1, fl2, fl3], img =>
    obtain ⟨m1, m2, m3, -⟩ := img
    have ne : F ≠ [] := by intro e; subst e; simp [flatten, flatItems] at hfl
    obtain ⟨fl, hl, hsc⟩ := flatten_last_top wf.2.2.2.2.2.1 ne
    rw [hfl] at hl; simp only [List.getLast?_cons_cons, List.getLast?_singleton,
      Option.some.injEq] at hl
    subst hl
    have mem3 : fl3 ∈ flatten F := by rw [hfl]; simp
    have r3 : fl3.flRule ≠ .assume := fun h => assume_scope_nonempty wf mem3 h hsc
    have p3 : fl3.flRule = .premise := by
      have := m3.2.2; simp only [ruleMatches, ite_true] at this; exact this.resolve_right r3
    have p2 : fl2.flRule ≠ .premise := by
      have := m2.2.2; simp [ruleMatches, Just.toFitch] at this; rw [this]; decide
    have pf := wf.2.2.2.1
    simp only [premisesFirst, hfl] at pf
    have b2 : (fl2.flRule == .premise) = false := by simp [p2]
    have b3 : (fl3.flRule != .premise) = false := by simp [p3]
    by_cases p1 : fl1.flRule = .premise
    · have b1 : (fl1.flRule == .premise) = true := by simp [p1]
      simp [List.dropWhile, b1, b2, b3] at pf
    · have b1 : (fl1.flRule == .premise) = false := by simp [p1]
      simp [List.dropWhile, b1, b3] at pf

/-! ## In a Fitch proof, distinct subproofs end at distinct lines -/

theorem citationOK_subs {F : FitchProof} {fl : FLine} {s : Subref} (wf : fitchWF F)
    (m : fl ∈ flatten F) (hs : s ∈ fl.flRule.citedSubs) : (s, fl.flScope) ∈ subrefs F := by
  have cok : citationOK F fl = true := List.all_eq_true.1 wf.2.2.2.2.2.2 fl m
  simp only [citationOK, Bool.and_eq_true, List.all_eq_true] at cok
  simpa using (cok.2 s hs).2

/-- One line has one scope path, so subproofs closing at the same line are the
same subproof. -/
theorem subrefs_same_last {F : FitchProof} {a b c : Nat} {P Q : List Nat} (wf : fitchWF F)
    (hA : ((a, c), P) ∈ subrefs F) (hB : ((b, c), Q) ∈ subrefs F) : a = b := by
  obtain ⟨-, ⟨f, r, fa⟩⟩ := subrefs_lines wf hA
  obtain ⟨-, ⟨g, t, gb⟩⟩ := subrefs_lines wf hB
  have h1 := findFL_mem (fitchWF_nodup wf) fa
  have h2 := findFL_mem (fitchWF_nodup wf) gb
  simp only at h1 h2
  rw [h1] at h2
  simp only [Option.some.injEq, FLine.mk.injEq] at h2
  have := h2.2.2.2
  exact (by simpa using this : P = Q ∧ a = b).2

/-! ## The third obstruction -/

def sharedDischarge (P : LemmonProof) : Prop :=
  ∃ l1 ∈ P, ∃ l2 ∈ P, ∃ a b c, (a, c) ∈ l1.justification.dischargePairs ∧
    (b, c) ∈ l2.justification.dischargePairs ∧ a ≠ b

/-- Source coverage: every source line occurs with its formula and rule; any
number of auxiliary lines allowed. -/
def sourceCovered (F : FitchProof) (P : LemmonProof) : Prop :=
  ∀ l ∈ P, ∃ fl ∈ flatten F, lineMatches fl l

theorem sharedDischarge_no_auxiliary_image {P : LemmonProof} (sh : sharedDischarge P) :
    ¬ ∃ F, fitchWF F ∧ sourceCovered F P := by
  rintro ⟨F, wf, img⟩
  obtain ⟨l1, hl1, l2, hl2, a, b, c, p1, p2, ab⟩ := sh
  have j1 : l1.justification ≠ .assumption := by intro h; simp [h, Just.dischargePairs] at p1
  have j2 : l2.justification ≠ .assumption := by intro h; simp [h, Just.dischargePairs] at p2
  obtain ⟨fl1, m1, lm1⟩ := img l1 hl1
  obtain ⟨fl2, m2, lm2⟩ := img l2 hl2
  have r1 := ruleMatches_not_assumption j1 lm1.2.2
  have r2 := ruleMatches_not_assumption j2 lm2.2.2
  have s1 := citationOK_subs wf m1 (s := (a, c)) (by rw [r1, citedSubs_toFitch]; exact p1)
  have s2 := citationOK_subs wf m2 (s := (b, c)) (by rw [r2, citedSubs_toFitch]; exact p2)
  exact ab (subrefs_same_last wf s1 s2)

theorem sharedDischarge_no_image {P : LemmonProof} (sh : sharedDischarge P) :
    ¬ ∃ F, fitchWF F ∧ fitchImage F P :=
  fun ⟨F, wf, img⟩ => sharedDischarge_no_auxiliary_image sh ⟨F, wf, img.1⟩

theorem sharedDischarge_no_positional_image {P : LemmonProof} (sh : sharedDischarge P) :
    ¬ ∃ F, fitchWF F ∧ positionalImage F P :=
  fun ⟨F, wf, img⟩ => sharedDischarge_no_image sh ⟨F, wf, positionalImage_fitchImage img⟩

/-! ## Permutation -/

def renumberJust (r : Nat → Nat) : Just → Just
  | .assumption => .assumption
  | .mp i j => .mp (r i) (r j)
  | .cp i j => .cp (r i) (r j)
  | .raa i j => .raa (r i) (r j)
  | .dn i => .dn (r i)
  | .botI i j => .botI (r i) (r j)
  | .andIntro i j => .andIntro (r i) (r j)
  | .andElimL i => .andElimL (r i)
  | .andElimR i => .andElimR (r i)
  | .orIntroL i => .orIntroL (r i)
  | .orIntroR i => .orIntroR (r i)
  | .orElim i0 i1 i2 i3 i4 => .orElim (r i0) (r i1) (r i2) (r i3) (r i4)
  | .iffIntro i j => .iffIntro (r i) (r j)
  | .iffElimL i => .iffElimL (r i)
  | .iffElimR i => .iffElimR (r i)
  | .forallElim i => .forallElim (r i)
  | .forallIntro i => .forallIntro (r i)
  | .existsIntro i => .existsIntro (r i)
  | .existsElim i j k => .existsElim (r i) (r j) (r k)
  | .eqIntro => .eqIntro
  | .eqElim i j => .eqElim (r i) (r j)
  | .reit i => .reit (r i)

theorem dischargePairs_renumber (r : Nat → Nat) (j : Just) :
    (renumberJust r j).dischargePairs = j.dischargePairs.map (fun ac => (r ac.1, r ac.2)) := by
  cases j <;> rfl

def relabel (r : Nat → Nat) (l : PLine) : PLine :=
  ⟨r l.lineNumber, l.formula, renumberJust r l.justification, l.references.map r⟩

/-- Renumber injectively and re-sort: every reordering arises this way. -/
def permuteProof (r : Nat → Nat) (P : LemmonProof) : LemmonProof :=
  (P.map (relabel r)).mergeSort (fun a b => a.lineNumber ≤ b.lineNumber)

theorem mem_permuteProof {r : Nat → Nat} {P : LemmonProof} {l : PLine} (h : l ∈ P) :
    relabel r l ∈ permuteProof r P := by
  simp only [permuteProof, List.mem_mergeSort, List.mem_map]; exact ⟨l, h, rfl⟩

/-- Sharing a discharge is a property of the proof, not of the page. -/
theorem sharedDischarge_permute {P : LemmonProof} {r : Nat → Nat} (sh : sharedDischarge P)
    (hr : ∀ x y, r x = r y → x = y) : sharedDischarge (permuteProof r P) := by
  obtain ⟨l1, hl1, l2, hl2, a, b, c, p1, p2, ab⟩ := sh
  refine ⟨_, mem_permuteProof hl1, _, mem_permuteProof hl2, r a, r b, r c, ?_, ?_, ?_⟩
  · simp only [relabel, dischargePairs_renumber, List.mem_map]; exact ⟨_, p1, rfl⟩
  · simp only [relabel, dischargePairs_renumber, List.mem_map]; exact ⟨_, p2, rfl⟩
  · exact fun h => ab (hr _ _ h)

/-! ## The counterexample -/

def c27 : LemmonProof :=
  [ ⟨1, Pf, .assumption, ⦃1⦄⟩
  , ⟨2, Qf, .assumption, ⦃2⦄⟩
  , ⟨3, .conj Pf Qf, .andIntro 1 2, ⦃1, 2⦄⟩
  , ⟨4, .impl Pf (.conj Pf Qf), .cp 1 3, ⦃2⦄⟩
  , ⟨5, .impl Qf (.conj Pf Qf), .cp 2 3, ⦃1⦄⟩ ]

theorem c27_correct : lemmonCorrect c27 := by decide +kernel

theorem c27_shared : sharedDischarge c27 :=
  ⟨⟨4, .impl Pf (.conj Pf Qf), .cp 1 3, ⦃2⦄⟩, by simp [c27],
   ⟨5, .impl Qf (.conj Pf Qf), .cp 2 3, ⦃1⦄⟩, by simp [c27], 1, 2, 3,
   by simp [Just.dischargePairs], by simp [Just.dischargePairs], by decide⟩

theorem no_permutation_of_c27_works {r : Nat → Nat} (hr : ∀ x y, r x = r y → x = y) :
    ¬ ∃ F, fitchWF F ∧ positionalImage F (permuteProof r c27) :=
  sharedDischarge_no_positional_image (sharedDischarge_permute c27_shared hr)

/-- **Conjecture 27 is false.** -/
theorem conjecture_27_false :
    ¬ ∀ P, lemmonCorrect P →
      ∃ r : Nat → Nat, (∀ x y, r x = r y → x = y) ∧ lemmonCorrect (permuteProof r P) ∧
        ∃ F, fitchWF F ∧ positionalImage F (permuteProof r P) := by
  intro C
  obtain ⟨r, hr, -, hF⟩ := C c27 c27_correct
  exact no_permutation_of_c27_works hr hF

/-- None of the three obstructions of Section 4 detects c27. -/
theorem c27_passes_the_three :
    nestingError c27 = none ∧ premiseError c27 = none ∧ scopeError c27 = none := by decide +kernel

theorem c27_image_would_be_malformed : ¬ fitchWF (buildItems (boxesOf c27) c27) := by
  decide +kernel

theorem c27_rejected : lemmonToFitchDirect c27 = .inl (.outOfScope 5 3 2) := by decide +kernel

/-- **Conjecture 28 is false.** -/
theorem conjecture_28_false : ¬ ∀ P, lemmonCorrect P → ∃ F, fitchCorrect F ∧ noDuplication F P := by
  intro C
  obtain ⟨F, cor, nd⟩ := C c27 c27_correct
  exact sharedDischarge_no_image c27_shared ⟨F, cor.1, nd.1⟩

/-- Even allowing arbitrary auxiliary lines. -/
theorem conjecture_28_with_auxiliaries_false :
    ¬ ∀ P, lemmonCorrect P → ∃ F, fitchCorrect F ∧ sourceCovered F P := by
  intro C
  obtain ⟨F, cor, cov⟩ := C c27 c27_correct
  exact sharedDischarge_no_auxiliary_image c27_shared ⟨F, cor.1, cov⟩

/-! ## The paper's own argument for Conjecture 28 (Section 6.3) breaks on c27 -/

def dependents (P : LemmonProof) (a : Nat) : List Nat :=
  (P.filter (fun l => decide (a ∈ l.references))).map PLine.lineNumber

theorem c27_dependents : dependents c27 1 = [1, 3, 5] ∧ dependents c27 2 = [2, 3, 4] := by
  decide +kernel

/-- The dependency regions of c27 are not laminar. -/
theorem c27_not_laminar :
    ¬ (∀ x ∈ dependents c27 1, x ∈ dependents c27 2) ∧
    ¬ (∀ x ∈ dependents c27 2, x ∈ dependents c27 1) ∧
    (∃ x ∈ dependents c27 1, x ∈ dependents c27 2) := by
  rw [c27_dependents.1, c27_dependents.2]; decide

end LF
