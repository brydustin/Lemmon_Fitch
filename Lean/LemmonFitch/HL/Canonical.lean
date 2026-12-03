/-
Port of LF_HLW_Canonical.thy: Definition 3 and Proposition 7 on the exact HL rule
language.  `hlCorrect` keeps the Haskell LEM branch's unconstrained dependencies;
paper correctness adds the exact dependency arithmetic.
-/
import LemmonFitch.HL.HLW

namespace LF
open HlFormula HlLine

/-! ## The paper's exact dependency arithmetic -/

def hlPaperDependenciesOf (look : Int → ISet) : HlJust → Int → ISet
  | .assumption, self => ISet.single self
  | .cp a c, _ | .raa a c, _ => (look c).erase a
  | .orElim d a1 c1 a2 c2, _ => look d ∪ (look c1).erase a1 ∪ (look c2).erase a2
  | .existsElim m a c, _ => look m ∪ (look c).erase a
  | j, _ => ISet.sUnion ((hlCitedLines j).map look)

def hlPaperDependencyAt (E : HlProof) (n : Int) : ISet := (hlReferencesAt E n).getD ∅

def hlCanonicalFrom : HlProof → HlProof → Bool
  | _, [] => true
  | E, l :: ls => decide (l.hlReferences = hlPaperDependenciesOf (hlPaperDependencyAt E)
      l.hlJustification l.hlLineNumber) && hlCanonicalFrom (E ++ [l]) ls

def hlCanonicalDependencies (P : HlProof) : Bool := hlCanonicalFrom [] P

def hlPaperCorrect (P : HlProof) : Prop := hlVerifiedCorrect P ∧ hlCanonicalDependencies P = true

instance (P : HlProof) : Decidable (hlPaperCorrect P) := by
  unfold hlPaperCorrect; exact inferInstance

theorem hlPaperCorrect_verified {P : HlProof} (h : hlPaperCorrect P) : hlVerifiedCorrect P := h.1

/-- A rule without citations, such as excluded middle, contributes no dependencies. -/
theorem hlCanonicalFrom_LEM_empty : ∀ {E P : HlProof} {l : HlLine}, hlCanonicalFrom E P = true →
    l ∈ P → l.hlJustification = .lem → l.hlReferences = ∅
  | _, [], _, _, h, _ => by simp at h
  | E, k :: ks, l, h, m, j => by
      simp only [hlCanonicalFrom, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases List.mem_cons.1 m with rfl | m
      · rw [h.1, j]; rfl
      · exact hlCanonicalFrom_LEM_empty h.2 m j

theorem hlPaperCorrect_LEM_empty {P : HlProof} {l : HlLine} (h : hlPaperCorrect P) (m : l ∈ P)
    (j : l.hlJustification = .lem) : l.hlReferences = ∅ :=
  hlCanonicalFrom_LEM_empty h.2 m j

/-! ## Proposition 7: reconstructing the deleted column -/

abbrev HlStrippedLine := Int × HlFormula × HlJust

def hlStripDependencies (P : HlProof) : List HlStrippedLine :=
  P.map fun l => (l.hlLineNumber, l.hlFormula, l.hlJustification)

def hlRecomputeDependenciesFrom : HlProof → List HlStrippedLine → HlProof
  | E, [] => E
  | E, (n, p, j) :: ls =>
      hlRecomputeDependenciesFrom (E ++ [⟨n, p, j, hlPaperDependenciesOf (hlPaperDependencyAt E) j n⟩]) ls

def hlRecomputeDependencies (S : List HlStrippedLine) : HlProof := hlRecomputeDependenciesFrom [] S

theorem hlRecomputeDependenciesFrom_id : ∀ {E P : HlProof}, hlCanonicalFrom E P = true →
    hlRecomputeDependenciesFrom E (hlStripDependencies P) = E ++ P
  | E, [], _ => by simp [hlStripDependencies, hlRecomputeDependenciesFrom]
  | E, l :: ls, h => by
      simp only [hlCanonicalFrom, Bool.and_eq_true, decide_eq_true_eq] at h
      have line : (⟨l.hlLineNumber, l.hlFormula, l.hlJustification,
          hlPaperDependenciesOf (hlPaperDependencyAt E) l.hlJustification l.hlLineNumber⟩ : HlLine) = l := by
        rw [← h.1]
      simp only [hlStripDependencies, List.map_cons, hlRecomputeDependenciesFrom, line]
      have := hlRecomputeDependenciesFrom_id (E := E ++ [l]) h.2
      simp only [hlStripDependencies] at this
      rw [this, List.append_assoc, List.singleton_append]

theorem hl_proposition_7 {P : HlProof} (h : hlPaperCorrect P) :
    hlRecomputeDependencies (hlStripDependencies P) = P := by
  have := hlRecomputeDependenciesFrom_id (E := []) h.2
  simpa [hlRecomputeDependencies] using this

theorem hlPaperCorrect_dependencies_unique {P Q : HlProof} (hP : hlPaperCorrect P)
    (hQ : hlPaperCorrect Q) (e : hlStripDependencies P = hlStripDependencies Q) : P = Q := by
  rw [← hl_proposition_7 hP, ← hl_proposition_7 hQ, e]

/-! ## Why the strengthened legacy predicate is insufficient -/

def hlDependencyAmbiguity (G : ISet) : HlProof :=
  [⟨1, hlP, .assumption, ⟪1⟫⟩, ⟨2, disj hlQ (neg hlQ), .lem, G⟩]

theorem hlDependencyAmbiguity_verified :
    hlVerifiedCorrect (hlDependencyAmbiguity ∅) ∧ hlVerifiedCorrect (hlDependencyAmbiguity ⟪1⟫) := by
  decide +kernel

theorem hlDependencyAmbiguity_same_stripped (G H : ISet) :
    hlStripDependencies (hlDependencyAmbiguity G) = hlStripDependencies (hlDependencyAmbiguity H) := by
  simp [hlStripDependencies, hlDependencyAmbiguity]

theorem hlDependencyAmbiguity_distinct : hlDependencyAmbiguity ∅ ≠ hlDependencyAmbiguity ⟪1⟫ := by
  decide +kernel

theorem hlDependencyAmbiguity_paper_status :
    hlPaperCorrect (hlDependencyAmbiguity ∅) ∧ ¬ hlPaperCorrect (hlDependencyAmbiguity ⟪1⟫) := by
  decide +kernel

theorem hlVerifiedCorrect_does_not_determine_dependencies :
    ∃ P Q, hlVerifiedCorrect P ∧ hlVerifiedCorrect Q ∧
      hlStripDependencies P = hlStripDependencies Q ∧ P ≠ Q :=
  ⟨_, _, hlDependencyAmbiguity_verified.1, hlDependencyAmbiguity_verified.2,
    hlDependencyAmbiguity_same_stripped _ _, hlDependencyAmbiguity_distinct⟩

theorem hlVerifiedCorrect_has_no_dependency_reconstructor :
    ¬ ∃ R : List HlStrippedLine → HlProof, ∀ P, hlVerifiedCorrect P → R (hlStripDependencies P) = P := by
  rintro ⟨R, hR⟩
  obtain ⟨P, Q, hP, hQ, e, ne⟩ := hlVerifiedCorrect_does_not_determine_dependencies
  exact ne (by rw [← hR P hP, ← hR Q hQ, e])

end LF
