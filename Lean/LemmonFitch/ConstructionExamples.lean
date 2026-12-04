/-
What the checked translation returns on the paper's examples: the proofs the
paper displays.  On each source the direct translation fails or returns an
incorrect proof, so the checked translation takes the tree route.
Isabelle counterpart: `LF_Construction_Examples.thy`, except `ex12_unfolds`
(`LF_Citation_Graph.thy`) and `exE_repair` (`LF_Examples.thy`).
-/
import LemmonFitch.Unfold

namespace LF

/-- Example 11 unfolds to two nested discharges: the one of assumption 2 outside
the one of assumption 1. -/
def ex11Deriv : Deriv :=
  .cp (.impl Qf (.impl Pf (.conj Pf Qf))) 2 Qf
    (.cp (.impl Pf (.conj Pf Qf)) 1 Pf
      (.andIntro (.conj Pf Qf) (.assume Pf 1) (.assume Qf 2)))

theorem ex11_unfolds : toDerivation ex11 = .inr ex11Deriv := by decide +kernel

/-- The emitted proof opens the box for `Q` first, so discharge is last in, first out. -/
def ex11Tree : FitchProof :=
  [ .sub 1 Qf
      [ .sub 2 Pf [.line 3 (.conj Pf Qf) (.andIntro 2 1)]
      , .line 4 (.impl Pf (.conj Pf Qf)) (.cp (2, 3)) ]
  , .line 5 (.impl Qf (.impl Pf (.conj Pf Qf))) (.cp (1, 4)) ]

theorem ex11_tree_route :
    lemmonToFitchChecked ex11 = .inr (.viaTree, ex11Tree) ∧ fitchCorrect ex11Tree := by
  decide +kernel

/-- Example 12 unfolded: line 4 cites line 2 twice, so the tree has two copies of it. -/
def ex12Deriv : Deriv :=
  .andIntro (.conj (.disj Pf Rf) (.impl Qf (.conj Qf Qf)))
    (.orIntroL (.disj Pf Rf) (.premise Pf 1))
    (.cp (.impl Qf (.conj Qf Qf)) 2 Qf (.andIntro (.conj Qf Qf) (.assume Qf 2) (.assume Qf 2)))

theorem ex12_unfolds : toDerivation ex12 = .inr ex12Deriv := by decide +kernel

/-- Line 3 of Example 12 is emitted before the box, so nothing is trapped. -/
def ex12Tree : FitchProof :=
  [ .line 1 Pf .premise
  , .line 2 (.disj Pf Rf) (.orIntroL 1)
  , .sub 3 Qf [.line 4 (.conj Qf Qf) (.andIntro 3 3)]
  , .line 5 (.impl Qf (.conj Qf Qf)) (.cp (3, 4))
  , .line 6 (.conj (.disj Pf Rf) (.impl Qf (.conj Qf Qf))) (.andIntro 2 5) ]

theorem ex12_tree_route :
    lemmonToFitchChecked ex12 = .inr (.viaTree, ex12Tree) ∧ fitchCorrect ex12Tree := by
  decide +kernel

/-- The unfolding keeps only the conclusion's ancestors: line 4 of `c27` is dropped,
and what remains is the Section 2 proof. -/
theorem c27_tree_route : lemmonToFitchChecked c27 = .inr (.viaTree, sec2Fitch) := by
  decide +kernel

/-- The repair renames `a` to the fresh name `cc` at line 3. -/
def thm22FitchTree : FitchProof :=
  [ .line 1 allxG .premise
  , .sub 2 (Ff "a")
      [ .line 3 (Gf (.nm "cc")) (.forallElim 1)
      , .line 4 allyG (.forallIntro 3)
      , .line 5 (.conj (Ff "a") allyG) (.andIntro 2 4) ]
  , .line 6 (.impl (Ff "a") (.conj (Ff "a") allyG)) (.cp (2, 5)) ]

theorem thm22_tree_route :
    lemmonToFitchChecked thm22Lemmon = .inr (.viaTree, thm22FitchTree) ∧
      fitchCorrect thm22FitchTree := by
  decide +kernel

/-- Only the conclusion's ancestors remain: source lines 1 and 4, renumbered 1 and 2. -/
def premMidTree : FitchProof :=
  [ .line 1 Pf .premise, .line 2 (.disj Pf Rf) (.orIntroL 1) ]

theorem premMid_tree_route :
    lemmonToFitchChecked premMid = .inr (.viaTree, premMidTree) ∧ fitchCorrect premMidTree := by
  decide +kernel

/-- With the repair at existential elimination, the checked translation takes the tree
route on `exELemmon` and returns a correct proof with the same conclusion. -/
theorem exE_repair :
    (match lemmonToFitchChecked exELemmon with
     | .inr (r, F) => decide (r = .viaTree ∧ fitchCorrect F ∧ fitchConclusion F = conclusion exELemmon)
     | .inl _ => false) = true := by
  decide +kernel

end LF
