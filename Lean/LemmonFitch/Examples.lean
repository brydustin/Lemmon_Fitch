/-
Port of LF_Examples.thy (the part before the derivation-tree translation):
the paper's displayed proofs, checked by kernel evaluation (`decide +kernel`;
Isabelle used `by eval`).
-/
import LemmonFitch.Direct

namespace LF

def Pf : Fm := .atom "P" []
def Qf : Fm := .atom "Q" []
def Rf : Fm := .atom "R" []
def Ff (a : Nm) : Fm := .atom "F" [.nm a]
def Gf (t : Trm) : Fm := .atom "G" [t]
def allxG : Fm := .uni "x" (Gf (.vr "x"))
def allyG : Fm := .uni "y" (Gf (.vr "y"))

/-! ## Section 2: the running example -/

def sec2Lemmon : LemmonProof :=
  [ ⟨1, Pf, .assumption, ⦃1⦄⟩
  , ⟨2, Qf, .assumption, ⦃2⦄⟩
  , ⟨3, .conj Pf Qf, .andIntro 1 2, ⦃1, 2⦄⟩
  , ⟨4, .impl Qf (.conj Pf Qf), .cp 2 3, ⦃1⦄⟩ ]

def sec2Fitch : FitchProof :=
  [ .line 1 Pf .premise
  , .sub 2 Qf [.line 3 (.conj Pf Qf) (.andIntro 1 2)]
  , .line 4 (.impl Qf (.conj Pf Qf)) (.cp (2, 3)) ]

/-! ## Example 11: discharge order -/

def ex11 : LemmonProof :=
  [ ⟨1, Pf, .assumption, ⦃1⦄⟩
  , ⟨2, Qf, .assumption, ⦃2⦄⟩
  , ⟨3, .conj Pf Qf, .andIntro 1 2, ⦃1, 2⦄⟩
  , ⟨4, .impl Pf (.conj Pf Qf), .cp 1 3, ⦃2⦄⟩
  , ⟨5, .impl Qf (.impl Pf (.conj Pf Qf)), .cp 2 4, ⦃⦄⟩ ]

/-! ## Example 12: positional trapping -/

def ex12 : LemmonProof :=
  [ ⟨1, Pf, .assumption, ⦃1⦄⟩
  , ⟨2, Qf, .assumption, ⦃2⦄⟩
  , ⟨3, .disj Pf Rf, .orIntroL 1, ⦃1⦄⟩
  , ⟨4, .conj Qf Qf, .andIntro 2 2, ⦃2⦄⟩
  , ⟨5, .impl Qf (.conj Qf Qf), .cp 2 4, ⦃⦄⟩
  , ⟨6, .conj (.disj Pf Rf) (.impl Qf (.conj Qf Qf)), .andIntro 3 5, ⦃1⦄⟩ ]

/-! ## Theorem 22: the eigenvariable proof -/

def thm22Lemmon : LemmonProof :=
  [ ⟨1, allxG, .assumption, ⦃1⦄⟩
  , ⟨2, Ff "a", .assumption, ⦃2⦄⟩
  , ⟨3, Gf (.nm "a"), .forallElim 1, ⦃1⦄⟩
  , ⟨4, allyG, .forallIntro 3, ⦃1⦄⟩
  , ⟨5, .conj (Ff "a") allyG, .andIntro 2 4, ⦃1, 2⦄⟩
  , ⟨6, .impl (Ff "a") (.conj (Ff "a") allyG), .cp 2 5, ⦃1⦄⟩ ]

def thm22FitchBad : FitchProof :=
  [ .line 1 allxG .premise
  , .sub 2 (Ff "a")
      [ .line 3 (Gf (.nm "a")) (.forallElim 1)
      , .line 4 allyG (.forallIntro 3)
      , .line 5 (.conj (Ff "a") allyG) (.andIntro 2 4) ]
  , .line 6 (.impl (Ff "a") (.conj (Ff "a") allyG)) (.cp (2, 5)) ]

def thm22FitchGood : FitchProof :=
  [ .line 1 allxG .premise
  , .sub 2 (Ff "a")
      [ .line 3 (Gf (.nm "b")) (.forallElim 1)
      , .line 4 allyG (.forallIntro 3)
      , .line 5 (.conj (Ff "a") allyG) (.andIntro 2 4) ]
  , .line 6 (.impl (Ff "a") (.conj (Ff "a") allyG)) (.cp (2, 5)) ]

/-! ## Corollary 6: δ is not injective -/

def cor6Wide : FitchProof :=
  [ .line 1 Pf .premise
  , .sub 2 Qf [.line 3 (.disj Pf Rf) (.orIntroL 1)]
  , .line 4 (.disj Pf Rf) (.orIntroL 1) ]

def cor6Narrow : FitchProof :=
  [ .line 1 Pf .premise
  , .line 2 Qf .premise
  , .line 3 (.disj Pf Rf) (.orIntroL 1)
  , .line 4 (.disj Pf Rf) (.orIntroL 1) ]

/-! ## What the examples show -/

theorem correct_sources :
    lemmonCorrect sec2Lemmon ∧ lemmonCorrect ex11 ∧ lemmonCorrect ex12 ∧
    lemmonCorrect thm22Lemmon ∧ fitchCorrect sec2Fitch := by decide +kernel

theorem sec2_delta : δ sec2Fitch = sec2Lemmon := by decide +kernel

theorem sec2_roundtrip : lemmonToFitchDirect sec2Lemmon = .inr sec2Fitch := by decide +kernel

/-- Example 11 is rejected at line 4, which discharges assumption 1 while the
box opened at 2 is still open. -/
theorem example_11_not_positional :
    lemmonToFitchDirect ex11 = .inl (.notNested 4 1 [2]) := by decide +kernel

/-- Example 12: line 3 sits inside the box opened at 2 and line 6 cites it after
that box has closed. -/
theorem example_12_not_positional :
    lemmonToFitchDirect ex12 = .inl (.outOfScope 6 3 2) := by decide +kernel

theorem examples_rejected_by_direct_construction :
    (lemmonCorrect ex11 ∧ ∀ F, lemmonToFitchDirect ex11 ≠ .inr F) ∧
    (lemmonCorrect ex12 ∧ ∀ F, lemmonToFitchDirect ex12 ≠ .inr F) := by
  refine ⟨⟨correct_sources.2.1, ?_⟩, ⟨correct_sources.2.2.1, ?_⟩⟩ <;> intro F h
  · rw [example_11_not_positional] at h; cases h
  · rw [example_12_not_positional] at h; cases h

theorem corollary_6 :
    fitchCorrect cor6Wide ∧ fitchCorrect cor6Narrow ∧ cor6Wide ≠ cor6Narrow ∧
    δ cor6Wide = δ cor6Narrow := by
  refine ⟨by decide +kernel, by decide +kernel, ?_, by decide +kernel⟩
  intro h; simp [cor6Wide, cor6Narrow] at h

theorem roundtrip_normalises : lemmonToFitchDirect (δ cor6Wide) = .inr cor6Narrow := by
  decide +kernel

theorem proposition_7_ex12 : recompute (stripDeps ex12) = ex12 := by decide +kernel

/-- The positional translation applies to Theorem 22's proof and returns the
Fitch proof the paper displays. -/
theorem theorem_22_construction : lemmonToFitchDirect thm22Lemmon = .inr thm22FitchBad := by
  decide +kernel

/-- **Theorem 22.** That Fitch proof is not correct: line 4 generalises on `a`
while `F(a)` is an undischarged assumption in its scope. -/
theorem theorem_22 : ¬ fitchCorrect thm22FitchBad := by decide +kernel

/-- The renaming repair: line 3 instantiates to a fresh name. -/
theorem renaming_repair : fitchCorrect thm22FitchGood := by decide +kernel

/-- Theorem 4's "if" direction fails, on the very pair the paper prints. -/
theorem theorem_4_backward_fails :
    ¬ fitchCorrect thm22FitchBad ∧ lemmonCorrect (δ thm22FitchBad) := by decide +kernel

theorem theorem_22_delta : δ thm22FitchBad = thm22Lemmon := by decide +kernel

/-! ## Existential elimination needs the same repair -/

def exxG : Fm := .exi "x" (Gf (.vr "x"))
def exyG : Fm := .exi "y" (Gf (.vr "y"))

/-- Theorem 22 with ∃ in place of ∀: line 5 eliminates the existential on `a`. -/
def exELemmon : LemmonProof :=
  [ ⟨1, exxG, .assumption, ⦃1⦄⟩
  , ⟨2, Ff "a", .assumption, ⦃2⦄⟩
  , ⟨3, Gf (.nm "a"), .assumption, ⦃3⦄⟩
  , ⟨4, exyG, .existsIntro 3, ⦃3⦄⟩
  , ⟨5, exyG, .existsElim 1 3 4, ⦃1⦄⟩
  , ⟨6, .conj (Ff "a") exyG, .andIntro 2 5, ⦃1, 2⦄⟩
  , ⟨7, .impl (Ff "a") (.conj (Ff "a") exyG), .cp 2 6, ⦃1⦄⟩ ]

theorem exE_source_correct : lemmonCorrect exELemmon := by decide +kernel

/-- The direct translation returns a positional image that is not correct: at line 5
the witness `a` stands in `F a`, which is in scope. -/
theorem exE_defect :
    (match lemmonToFitchDirect exELemmon with
     | .inr F => decide (¬ fitchCorrect F)
     | .inl _ => false) = true := by
  decide +kernel

end LF
