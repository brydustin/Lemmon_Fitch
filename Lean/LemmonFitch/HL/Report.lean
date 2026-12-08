/-
Port of LF_HLW_Report.thy: the structured reason a line fails.  `hlLineOK` answers yes or no;
the handwritten checker answers with a message.  The bridge `hlLineError_None` says the
diagnostic reports no error exactly when `hlLineOK` holds, so the messages add no trust.
The wording itself belongs to a renderer.
-/
import LemmonFitch.HL.Delta

namespace LF
open HlFormula HlTerm HlLine

inductive HlCheckError where
  /-- the line number, and how many lines carry it -/
  | duplicateLine : Int → Int → HlCheckError
  /-- the line number, and the cited lines that do not come earlier -/
  | lateCitation : Int → List Int → HlCheckError
  /-- an assumption whose dependency set is not itself -/
  | invalidAssumption : Int → HlCheckError
  /-- the rule and the line number, when a citation names no line -/
  | missingCited : HlJust → Int → HlCheckError
  | mpFirstNotConditional : Int → HlCheckError
  | mpSecondNotAntecedent : Int → HlCheckError
  | andElimNotConjunction : Int → HlCheckError
  | orIntroNotDisjunct
  | dnShape : Int → HlCheckError
  /-- line, cited lines, and whether the pattern matches, matches reversed, and the dependencies
  are the union -/
  | mtFailed : Int → Int → Int → Bool → Bool → Bool → HlCheckError
  | eqElimNotEquality
  | andIntroMismatch : Int → HlFormula → HlFormula → HlFormula → HlCheckError
  | mpNotConsequent : HlFormula → HlCheckError
  | forallIntroNotInstance : Int → HlCheckError
  | forallIntroAbstraction
  /-- the generalised constants that occur in the assumptions, and the dependencies of the
  cited line -/
  | forallIntroAssumedConstants : List HlName → List Int → HlCheckError
  | forallElimNoConstants
  | existsIntroNotWitness
  | existsElimNotAssumption : Int → HlCheckError
  | existsElimNotRepeated : Int → Int → HlCheckError
  /-- line, assumption line, contradiction line, the three conditions, expected and actual
  references -/
  | raaFailed : Int → Int → Int → Bool → Bool → Bool → List Int → List Int → HlCheckError
  | orElimFailed : Int → Int → Int → Int → Bool → Bool → HlCheckError
  | ruleRejected : HlJust → Int → HlCheckError
  | ruleFailed : Int → HlCheckError
  deriving DecidableEq, Repr

/-! ## Structural errors (`checkStructure`, tests in the source's order) -/

def hlStructureError (P : HlProof) (l : HlLine) : Option HlCheckError :=
  let n := l.hlLineNumber
  let dupes := (P.filter fun k => k.hlLineNumber = n).length
  let late := (hlCitedLines l.hlJustification).filter fun m => ¬ m < n
  if 1 < dupes then some (.duplicateLine n dupes)
  else if late ≠ [] then some (.lateCitation n late)
  else none

/-- The membership hypothesis is needed: `hlStructureOK` demands exactly one occurrence, while
`checkStructure` only rejects more than one. -/
theorem hlStructureError_None {P : HlProof} {l : HlLine} (m : l ∈ P) :
    hlStructureError P l = none ↔ hlStructureOK P l = true := by
  have one : 1 ≤ (P.filter fun k => k.hlLineNumber = l.hlLineNumber).length :=
    List.length_pos_of_mem (List.mem_filter.2 ⟨m, by simp⟩)
  simp only [hlStructureError, hlStructureOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · intro h
    split at h; · cases h
    split at h; · cases h
    rename_i h1 h2
    refine ⟨by omega, fun x hx => ?_⟩
    have := List.filter_eq_nil_iff.1 (Classical.not_not.1 h2) x hx
    simpa using this
  · rintro ⟨h1, h2⟩
    have : ¬ 1 < (P.filter fun k => k.hlLineNumber = l.hlLineNumber).length := by omega
    rw [if_neg this, if_neg]
    simp only [ne_eq, Classical.not_not]
    exact List.filter_eq_nil_iff.2 fun x hx => by simpa using h2 x hx

/-! ## The whole line check -/

def hlAnyCitationMissing (P : HlProof) (j : HlJust) : Bool :=
  (hlCitedLines j).any fun m => (hlLookupLine P m).isNone

def hlIsMT : HlFormula → HlFormula → HlFormula → Bool
  | impl phi psi, neg psi', neg phi' => psi = psi' && phi = phi'
  | _, _, _ => false

/-- Why one attempt of ∀ Intro fails, ranked as the checker ranks it: a cited line that is
not an instance (0), a failed abstraction (1), a generalised constant in an assumption (2). -/
def hlForallAttemptError (forbidden : List HlName) (source : HlFormula) (xs : List HlName)
    (core : HlFormula) (m : Int) (refs : List Int) (t : Nat) : Option (Nat × HlCheckError) :=
  let tailCore := hlPrefixForalls (xs.drop t) core
  match hlInferWitnessConstsK xs tailCore t source with
  | none => some (0, .forallIntroNotInstance m)
  | some cs =>
      let pairs := (xs.zip cs).filter (fun xc => xc.2 ≠ "")
      if hlAbstractMany pairs source ≠ some tailCore then some (1, .forallIntroAbstraction)
      else if pairs.all (fun xc => xc.2 ∉ forbidden) then none
      else some (2, .forallIntroAssumedConstants ((pairs.map Prod.snd).filter (· ∈ forbidden)) refs)

def hlRejectionReason (P : HlProof) (l : HlLine) (j : HlJust) (n : Int) : HlCheckError :=
  match j with
  | .mp m k => match hlLookupLine P m with
      | some lm => match lm.hlFormula with
          | impl p q => match hlLookupLine P k with
              | some lk => if lk.hlFormula ≠ p then .mpSecondNotAntecedent n
                  else if l.hlFormula ≠ q then .mpNotConsequent q
                  else .ruleRejected j n
              | none => .ruleRejected j n
          | _ => .mpFirstNotConditional n
      | none => .ruleRejected j n
  | .andElim m => match hlLookupLine P m with
      | some lm => match lm.hlFormula with
          | conj _ _ => .ruleRejected j n
          | _ => .andElimNotConjunction m
      | none => .ruleRejected j n
  | .orIntro _ => match l.hlFormula with
      | disj _ _ => .orIntroNotDisjunct
      | _ => .ruleRejected j n
  | .dn _ => .dnShape n
  | .forallIntro m => match hlLookupLine P m with
      | some lm =>
          let c := hlCollectForalls l.hlFormula
          let F := hlAssumptionConstants P lm.hlReferences
          if c.1 = [] then .ruleRejected j n
          else if (List.range' 1 c.1.length).any (hlForallAttempt F lm.hlFormula c.1 c.2)
          then .ruleRejected j n
          else (((List.range' 1 c.1.length).reverse.filterMap
                  (hlForallAttemptError F lm.hlFormula c.1 c.2 m lm.hlReferences.toList)).foldl
                (fun best e => if e.1 > best.1 then e else best) (0, .forallIntroNotInstance m)).2
      | none => .ruleRejected j n
  | .forallElim m => match hlLookupLine P m with
      | some lm =>
          let s := hlCollectForalls lm.hlFormula
          let d := hlCollectForalls l.hlFormula
          match hlEliminationCount s.1 d.1 with
          | none => .ruleRejected j n
          | some k => match hlInferWitnessConstsK s.1 s.2 k d.2 with
              | none => .forallElimNoConstants
              | some _ => .ruleRejected j n
      | none => .ruleRejected j n
  | .existsIntro m => match hlLookupLine P m with
      | some _ => if (hlCollectExists l.hlFormula).1 = [] then .ruleRejected j n else .existsIntroNotWitness
      | none => .ruleRejected j n
  | .existsElim m a c => match hlLookupLine P m, hlLookupLine P a, hlLookupLine P c with
      | some lm, some la, some lc =>
          if (hlCollectExists lm.hlFormula).1 = [] then .ruleRejected j n
          else if la.hlJustification ≠ .assumption then .existsElimNotAssumption a
          else if l.hlFormula ≠ lc.hlFormula then .existsElimNotRepeated n c
          else .ruleRejected j n
      | _, _, _ => .ruleRejected j n
  | .raa m k => match hlLookupLine P m, hlLookupLine P k with
      | some lm, some lk =>
          .raaFailed n m k (lm.hlJustification = .assumption)
            (match lk.hlFormula with
             | conj ps (neg ps') => ps = ps'
             | conj (neg ps) ps' => ps = ps'
             | _ => false)
            (l.hlFormula = neg lm.hlFormula)
            (lk.hlReferences.erase lm.hlLineNumber).toList l.hlReferences.toList
      | _, _ => .ruleRejected j n
  | .orElim d a1 _ a2 _ => match hlLookupLine P a1, hlLookupLine P a2 with
      | some la1, some la2 => .orElimFailed n d a1 a2 (la1.hlJustification = .assumption)
          (la2.hlJustification = .assumption)
      | _, _ => .ruleRejected j n
  | .andIntro m k => match hlLookupLine P m, hlLookupLine P k with
      | some lm, some lk =>
          if l.hlFormula ≠ conj lm.hlFormula lk.hlFormula ∧ l.hlFormula ≠ conj lk.hlFormula lm.hlFormula
          then .andIntroMismatch n lm.hlFormula lk.hlFormula l.hlFormula else .ruleRejected j n
      | _, _ => .ruleRejected j n
  | .eqElim _ k => match hlLookupLine P k with
      | some lk => match lk.hlFormula with
          | pred e [const _, const _] => if e = "=" then .ruleRejected j n else .eqElimNotEquality
          | _ => .eqElimNotEquality
      | none => .ruleRejected j n
  | .mt m k => match hlLookupLine P m, hlLookupLine P k with
      | some lm, some lk => .mtFailed n m k (hlIsMT lm.hlFormula lk.hlFormula l.hlFormula)
          (hlIsMT lk.hlFormula lm.hlFormula l.hlFormula)
          (l.hlReferences = lm.hlReferences ∪ lk.hlReferences)
      | _, _ => .ruleRejected j n
  | _ => .ruleRejected j n

/-- Only chooses how to describe a failure `hlRuleOK` has already established, so messages cannot
change which proofs are accepted. -/
def hlRuleError (P : HlProof) (l : HlLine) : Option HlCheckError :=
  if hlRuleOK P l then none
  else some (let n := l.hlLineNumber; let j := l.hlJustification
    if j = .assumption then .invalidAssumption n
    else if hlAnyCitationMissing P j then .missingCited j n
    else hlRejectionReason P l j n)

theorem hlRuleError_None (P : HlProof) (l : HlLine) : hlRuleError P l = none ↔ hlRuleOK P l = true := by
  unfold hlRuleError; split <;> simp_all

def hlLineError (P : HlProof) (l : HlLine) : Option HlCheckError :=
  match hlStructureError P l with
  | some e => some e
  | none => hlRuleError P l

theorem hlLineError_None {P : HlProof} {l : HlLine} (m : l ∈ P) :
    hlLineError P l = none ↔ hlLineOK P l = true := by
  have hs := hlStructureError_None m
  have hr := hlRuleError_None P l
  unfold hlLineError hlLineOK
  cases h : hlStructureError P l with
  | some e => simp only [h, reduceCtorEq, false_iff, Bool.and_eq_true, not_and]; intro hs'; simp_all
  | none => simp only [Bool.and_eq_true]; rw [hr]; simp_all

def hlProofReport (P : HlProof) : List (Int × Option HlCheckError) :=
  P.map fun l => (l.hlLineNumber, hlLineError P l)

/-- A report built from `hlLineError` accepts exactly the proofs `hlCorrect` accepts. -/
theorem hlProofReport_valid (P : HlProof) :
    (∀ e ∈ hlProofReport P, e.2 = none) ↔ hlCorrect P = true := by
  simp only [hlProofReport, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    hlCorrect, List.all_eq_true]
  exact forall_congr' fun l => ⟨fun h m => (hlLineError_None m).1 (h m), fun h m => (hlLineError_None m).2 (h m)⟩

end LF
