/-
Port of LF_HLW.thy: the executable Lemmon checker of Halvorson's Haskell program
(src/{ProofTypes,LemmonChecker,TruthTable}.hs).  Constructor shapes, citation order,
dependency arithmetic, multi-quantifier rules, and integer line numbers are kept.
Checkers are Bool; `int set` is `ISet`.
-/
import LemmonFitch.HL.Formula
import LemmonFitch.HL.ISet

namespace LF
open HlFormula HlTerm

/-! ## The twenty-one How Logic Works justifications -/

inductive HlJust where
  | assumption
  | mp : Int → Int → HlJust
  | mt : Int → Int → HlJust
  | dn : Int → HlJust
  | cp : Int → Int → HlJust
  | andIntro : Int → Int → HlJust
  | andElim : Int → HlJust
  | orIntro : Int → HlJust
  | orElim : Int → Int → Int → Int → Int → HlJust
  | raa : Int → Int → HlJust
  | forallElim : Int → HlJust
  | existsIntro : Int → HlJust
  | forallIntro : Int → HlJust
  | existsElim : Int → Int → Int → HlJust
  | eqIntro
  | eqElim : Int → Int → HlJust
  | lem
  | propTaut : List Int → HlJust
  | iffIntro : Int → Int → HlJust
  | iffElim : Int → Int → HlJust
  | qn : Int → HlJust
  deriving DecidableEq, Repr, Inhabited

structure HlLine where
  hlLineNumber : Int
  hlFormula : HlFormula
  hlJustification : HlJust
  hlReferences : ISet
  deriving DecidableEq, Repr

abbrev HlProof := List HlLine

open HlLine

def hlCitedLines : HlJust → List Int
  | .assumption => []
  | .mp m n | .mt m n | .cp m n | .andIntro m n | .raa m n | .eqElim m n
  | .iffIntro m n | .iffElim m n => [m, n]
  | .dn m | .andElim m | .orIntro m | .forallElim m | .existsIntro m | .forallIntro m
  | .qn m => [m]
  | .orElim d a1 c1 a2 c2 => [d, a1, c1, a2, c2]
  | .existsElim m a c => [m, a, c]
  | .eqIntro | .lem => []
  | .propTaut ms => ms

def hlDischargePairs : HlJust → List (Int × Int)
  | .cp a c | .raa a c | .existsElim _ a c => [(a, c)]
  | .orElim _ a1 c1 a2 c2 => [(a1, c1), (a2, c2)]
  | _ => []

def hlLookupLine : HlProof → Int → Option HlLine
  | [], _ => none
  | l :: ls, n => if l.hlLineNumber = n then some l else hlLookupLine ls n

def hlFormulaAt (P : HlProof) (n : Int) : Option HlFormula := (hlLookupLine P n).map hlFormula
def hlReferencesAt (P : HlProof) (n : Int) : Option ISet := (hlLookupLine P n).map hlReferences
def hlJustificationAt (P : HlProof) (n : Int) : Option HlJust := (hlLookupLine P n).map hlJustification

def hlIsAssumptionLine (P : HlProof) (n : Int) : Bool := hlJustificationAt P n = some .assumption

def hlMapFilter {α β : Type} (f : α → Option β) : List α → List β
  | [] => []
  | x :: xs => match f x with
      | none => hlMapFilter f xs
      | some y => y :: hlMapFilter f xs

def hlReferenceUnion (P : HlProof) (ns : List Int) : ISet := ISet.sUnion (hlMapFilter (hlReferencesAt P) ns)

/-- The dependency set of line `m`, empty when there is no such line. -/
def hlRefsF (P : HlProof) (m : Int) : ISet :=
  match hlLookupLine P m with
  | some k => k.hlReferences
  | none => ∅

theorem hlReferenceUnion_mem {Q : HlProof} {x : Int} : ∀ {ms : List Int},
    x ∈ hlReferenceUnion Q ms ↔ ∃ m ∈ ms, x ∈ hlRefsF Q m
  | [] => by simp [hlReferenceUnion, hlMapFilter, ISet.sUnion]
  | m :: ms => by
      have ih := hlReferenceUnion_mem (Q := Q) (x := x) (ms := ms)
      simp only [hlReferenceUnion] at ih ⊢
      unfold hlRefsF
      cases hm : hlLookupLine Q m with
      | none => simp_all [hlMapFilter, hlReferencesAt, hlRefsF]
      | some lm =>
          simp only [hlMapFilter, hlReferencesAt, hm, Option.map_some, ISet.mem_sUnion, List.mem_cons,
            exists_eq_or_imp] at ih ⊢
          rw [ih]; simp [hlRefsF]


def hlAssumptionConstants (P : HlProof) (G : ISet) : List HlName :=
  (P.filter fun l => l.hlLineNumber ∈ G ∧ l.hlJustification = .assumption).flatMap
    (hlConstantsInFormula ∘ hlFormula)

def hlReferencedConstants (P : HlProof) (G : ISet) : List HlName :=
  (P.filter fun l => l.hlLineNumber ∈ G).flatMap (hlConstantsInFormula ∘ hlFormula)

/-! ## Propositional consequence -/

def hlPropositionalAtoms : HlFormula → List HlFormula
  | pred P ts => [pred P ts]
  | tv _ => []
  | neg p => hlPropositionalAtoms p
  | conj p q | disj p q | impl p q | iff p q => hlPropositionalAtoms p ++ hlPropositionalAtoms q
  | p => [p]

def hlValuations : List HlFormula → List (HlFormula → Bool)
  | [] => [fun _ => false]
  | p :: ps =>
      (hlValuations ps).map (fun v q => if q = p then false else v q) ++
      (hlValuations ps).map (fun v q => if q = p then true else v q)

def hlPropositionalValue (v : HlFormula → Bool) : HlFormula → Bool
  | tv b => b
  | neg p => !hlPropositionalValue v p
  | conj p q => hlPropositionalValue v p && hlPropositionalValue v q
  | disj p q => hlPropositionalValue v p || hlPropositionalValue v q
  | impl p q => !hlPropositionalValue v p || hlPropositionalValue v q
  | iff p q => hlPropositionalValue v p == hlPropositionalValue v q
  | p => v p

def hlPropositionalConsequence (premises : List HlFormula) (conclusion : HlFormula) : Bool :=
  let atoms := ((conclusion :: premises).flatMap hlPropositionalAtoms).eraseDups
  (hlValuations atoms).all fun v =>
    !(premises.all (hlPropositionalValue v)) || hlPropositionalValue v conclusion

def hlContradiction : HlFormula → Bool
  | conj q (neg r) => q = r
  | conj (neg q) r => q = r
  | _ => false

def hlExcludedMiddle : HlFormula → Bool
  | disj q (neg r) => q = r
  | disj (neg q) r => q = r
  | _ => false

/-! ## The line checker -/

/-- One attempt of ∀ Intro on the cited formula `source`: generalise the first `t`
variables of the goal's prefix, leaving the remaining quantifiers on `source`. No
generalised constant may be in `forbidden`. -/
def hlForallAttempt (forbidden : List HlName) (source : HlFormula) (xs : List HlName)
    (core : HlFormula) (t : Nat) : Bool :=
  let tailCore := hlPrefixForalls (xs.drop t) core
  match hlInferWitnessConstsK xs tailCore t source with
  | some cs =>
      let pairs := (xs.zip cs).filter (fun xc => xc.2 ≠ "")
      decide (hlAbstractMany pairs source = some tailCore) &&
      pairs.all (fun xc => xc.2 ∉ forbidden)
  | none => false

theorem hlForallAttempt_mono {F F' : List HlName} {source core : HlFormula}
    {xs : List HlName} {t : Nat} (h : hlForallAttempt F source xs core t = true)
    (sm : ∀ c ∈ F', c ∈ F) : hlForallAttempt F' source xs core t = true := by
  simp only [hlForallAttempt] at h ⊢
  cases hcs : hlInferWitnessConstsK xs (hlPrefixForalls (xs.drop t) core) t source with
  | none => simp [hcs] at h
  | some cs =>
    simp only [hcs, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h ⊢
    exact ⟨h.1, fun xc hx hc => h.2 xc hx (sm _ hc)⟩

def hlRuleOK (P : HlProof) (l : HlLine) : Bool :=
  let phi := l.hlFormula
  let G := l.hlReferences
  match l.hlJustification with
  | .assumption => decide (G = ISet.single l.hlLineNumber)
  | .mp m n =>
      match hlLookupLine P m, hlLookupLine P n with
      | some lm, some ln =>
          match lm.hlFormula with
          | impl p q => decide (ln.hlFormula = p ∧ phi = q ∧ G = lm.hlReferences ∪ ln.hlReferences)
          | _ => false
      | _, _ => false
  | .mt m n =>
      match hlLookupLine P m, hlLookupLine P n, phi with
      | some lm, some ln, neg p =>
          match lm.hlFormula, ln.hlFormula with
          | impl q r, neg s => decide (p = q ∧ r = s ∧ G = lm.hlReferences ∪ ln.hlReferences)
          | _, _ => false
      | _, _, _ => false
  | .dn m =>
      match hlLookupLine P m with
      | some lm => decide ((lm.hlFormula = neg (neg phi) ∨ phi = neg (neg lm.hlFormula)) ∧
          G = lm.hlReferences)
      | none => false
  | .cp a c =>
      match hlLookupLine P a, hlLookupLine P c with
      | some la, some lc => decide (la.hlJustification = .assumption ∧
          phi = impl la.hlFormula lc.hlFormula ∧ G = lc.hlReferences.erase la.hlLineNumber)
      | _, _ => false
  | .andIntro m n =>
      match hlLookupLine P m, hlLookupLine P n with
      | some lm, some ln => decide ((phi = conj lm.hlFormula ln.hlFormula ∨
          phi = conj ln.hlFormula lm.hlFormula) ∧ G = lm.hlReferences ∪ ln.hlReferences)
      | _, _ => false
  | .andElim m =>
      match hlLookupLine P m with
      | some lm =>
          match lm.hlFormula with
          | conj p q => decide ((phi = p ∨ phi = q) ∧ G = lm.hlReferences)
          | _ => false
      | none => false
  | .orIntro m =>
      match hlLookupLine P m, phi with
      | some lm, disj p q => decide ((lm.hlFormula = p ∨ lm.hlFormula = q) ∧ G = lm.hlReferences)
      | _, _ => false
  | .orElim d a1 c1 a2 c2 =>
      match hlLookupLine P d, hlLookupLine P a1, hlLookupLine P c1, hlLookupLine P a2,
        hlLookupLine P c2 with
      | some ld, some la1, some lc1, some la2, some lc2 =>
          decide (la1.hlJustification = .assumption ∧ la2.hlJustification = .assumption ∧
            lc1.hlFormula = phi ∧ lc2.hlFormula = phi) &&
          (match ld.hlFormula with
           | disj p q => decide ((la1.hlFormula = p ∧ la2.hlFormula = q) ∨
               (la1.hlFormula = q ∧ la2.hlFormula = p))
           | _ => false) &&
          decide (G = ld.hlReferences ∪ lc1.hlReferences.erase la1.hlLineNumber ∪
            lc2.hlReferences.erase la2.hlLineNumber)
      | _, _, _, _, _ => false
  | .raa a c =>
      match hlLookupLine P a, hlLookupLine P c with
      | some la, some lc => decide (la.hlJustification = .assumption ∧
          phi = neg la.hlFormula) && hlContradiction lc.hlFormula &&
          decide (G = lc.hlReferences.erase la.hlLineNumber)
      | _, _ => false
  | .forallElim m =>
      match hlLookupLine P m with
      | some lm =>
          let src := hlCollectForalls lm.hlFormula
          let tgt := hlCollectForalls phi
          match hlEliminationCount src.1 tgt.1 with
          | some k => (hlInferWitnessConstsK src.1 src.2 k tgt.2).isSome && decide (G = lm.hlReferences)
          | none => false
      | none => false
  | .existsIntro m =>
      match hlLookupLine P m with
      | some lm =>
          let c := hlCollectExists phi
          decide (c.1 ≠ []) &&
          (List.range (c.1.length + 1)).any (fun k =>
            (hlInferWitnessConstsK c.1 (hlPrefixExists (c.1.drop k) c.2) k lm.hlFormula).isSome) &&
          decide (G = lm.hlReferences)
      | none => false
  | .forallIntro m =>
      match hlLookupLine P m with
      | some lm =>
          let c := hlCollectForalls phi
          decide (c.1 ≠ []) &&
          (List.range' 1 c.1.length).any
            (hlForallAttempt (hlAssumptionConstants P lm.hlReferences) lm.hlFormula c.1 c.2) &&
          decide (G = lm.hlReferences)
      | none => false
  | .existsElim m a c =>
      match hlLookupLine P m, hlLookupLine P a, hlLookupLine P c with
      | some lm, some la, some lc =>
          let s := hlCollectExists lm.hlFormula
          let t := hlCollectExists la.hlFormula
          let delta := lc.hlReferences.erase la.hlLineNumber
          decide (s.1 ≠ [] ∧ la.hlJustification = .assumption) &&
          match hlEliminationCount s.1 t.1 with
          | some k =>
              let template := hlPrefixExists t.1 s.2
              match hlInferWitnessConstsK s.1 template k la.hlFormula with
              | some cs =>
                  let pairs := ((s.1.take k).zip cs).filter (fun xc => xc.2 ≠ "")
                  decide (hlAbstractMany pairs la.hlFormula = some template) &&
                  pairs.all (fun w => w.2 ∉ hlConstantsInFormula lc.hlFormula ∧
                    w.2 ∉ hlReferencedConstants P delta) &&
                  decide (phi = lc.hlFormula ∧ G = lm.hlReferences ∪ delta)
              | none => false
          | none => false
      | _, _, _ => false
  | .eqIntro =>
      match phi with
      | pred E [const a, const b] => decide (E = "=" ∧ a = b ∧ G = ∅)
      | _ => false
  | .eqElim m n =>
      match hlLookupLine P m, hlLookupLine P n with
      | some lm, some ln =>
          match hlEqualityFormula ln.hlFormula with
          | some (const a, const b) => hlEqualUpToConstantReplacement a b lm.hlFormula phi &&
              decide (G = lm.hlReferences ∪ ln.hlReferences)
          | _ => false
      | _, _ => false
  | .lem => hlExcludedMiddle phi
  | .propTaut ms =>
      ms.all (fun m => (hlLookupLine P m).isSome) &&
      hlPropositionalConsequence (hlMapFilter (hlFormulaAt P) ms) phi &&
      decide (G = hlReferenceUnion P ms)
  | .iffIntro m n =>
      match hlLookupLine P m, hlLookupLine P n, phi with
      | some lm, some ln, iff u v =>
          match lm.hlFormula, ln.hlFormula with
          | impl p q, impl r s => decide (p = s ∧ q = r ∧ ((u = p ∧ v = q) ∨ (u = q ∧ v = p)) ∧
              G = lm.hlReferences ∪ ln.hlReferences)
          | _, _ => false
      | _, _, _ => false
  | .iffElim m n =>
      match hlLookupLine P m, hlLookupLine P n with
      | some lm, some ln =>
          match lm.hlFormula with
          | iff p q => decide (((ln.hlFormula = p ∧ phi = q) ∨ (ln.hlFormula = q ∧ phi = p)) ∧
              G = lm.hlReferences ∪ ln.hlReferences)
          | _ => false
      | _, _ => false
  | .qn m =>
      match hlLookupLine P m with
      | some lm => hlQuantifierNegationEquivalent lm.hlFormula phi && decide (G = lm.hlReferences)
      | none => false

def hlStructureOK (P : HlProof) (l : HlLine) : Bool :=
  (P.filter fun k => k.hlLineNumber = l.hlLineNumber).length = 1 &&
  (hlCitedLines l.hlJustification).all (· < l.hlLineNumber)

def hlLineOK (P : HlProof) (l : HlLine) : Bool := hlStructureOK P l && hlRuleOK P l

def hlCorrect (P : HlProof) : Bool := P.all (hlLineOK P)

def hlConclusion (P : HlProof) : Option HlFormula := P.getLast?.map hlFormula

def hlOpenPremises (P : HlProof) : List HlFormula :=
  match P.getLast? with
  | none => []
  | some last => (P.filter fun l => l.hlLineNumber ∈ last.hlReferences ∧
      l.hlJustification = .assumption).map hlFormula

/-- The Haskell LEM branch checks only the displayed formula, so a LEM line may carry
arbitrary dependencies.  `hlRuleOK` keeps that; the strengthened predicate below is the
kernel for verified translation. -/
def hlDependencyClosed (P : HlProof) : Bool :=
  P.all fun l => l.hlReferences.toList.all fun n =>
    P.any fun a => a.hlJustification = .assumption ∧ a.hlLineNumber = n

def hlCanonicalOrder (P : HlProof) : Prop :=
  (∀ n ∈ P.map hlLineNumber, 0 < n) ∧ (P.map hlLineNumber).Pairwise (· < ·)

instance (P : HlProof) : Decidable (hlCanonicalOrder P) := by
  unfold hlCanonicalOrder; exact inferInstance

def hlVerifiedCorrect (P : HlProof) : Prop :=
  hlCorrect P = true ∧ hlDependencyClosed P = true ∧ hlCanonicalOrder P

instance (P : HlProof) : Decidable (hlVerifiedCorrect P) := by
  unfold hlVerifiedCorrect; exact inferInstance

theorem hl_LEM_preserves_legacy_dependency_behavior (P : HlProof) (n : Int) (p : HlFormula)
    (G : ISet) : hlRuleOK P ⟨n, disj p (neg p), .lem, G⟩ = true := by
  simp [hlRuleOK, hlExcludedMiddle]

/-! ## Executable correspondence examples -/

abbrev hlP : HlFormula := pred "P" []
abbrev hlQ : HlFormula := pred "Q" []
abbrev hlPredF (t : HlTerm) : HlFormula := pred "F" [t]
abbrev hlx : HlName := "x"
abbrev hla : HlName := "a"
abbrev hlb : HlName := "b"

def hl_assumption_example : HlProof := [⟨1, hlP, .assumption, ⟪1⟫⟩]

def hl_mp_example : HlProof :=
  [⟨1, impl hlP hlQ, .assumption, ⟪1⟫⟩, ⟨2, hlP, .assumption, ⟪2⟫⟩, ⟨3, hlQ, .mp 1 2, ⟪1, 2⟫⟩]

def hl_mt_example : HlProof :=
  [⟨1, impl hlP hlQ, .assumption, ⟪1⟫⟩, ⟨2, neg hlQ, .assumption, ⟪2⟫⟩,
   ⟨3, neg hlP, .mt 1 2, ⟪1, 2⟫⟩]

def hl_dn_example : HlProof :=
  [⟨1, hlP, .assumption, ⟪1⟫⟩, ⟨2, neg (neg hlP), .dn 1, ⟪1⟫⟩]

def hl_cp_example : HlProof :=
  [⟨1, hlP, .assumption, ⟪1⟫⟩, ⟨2, hlQ, .assumption, ⟪2⟫⟩,
   ⟨3, conj hlP hlQ, .andIntro 1 2, ⟪1, 2⟫⟩, ⟨4, impl hlQ (conj hlP hlQ), .cp 2 3, ⟪1⟫⟩]

def hl_and_elim_example : HlProof :=
  [⟨1, conj hlP hlQ, .assumption, ⟪1⟫⟩, ⟨2, hlQ, .andElim 1, ⟪1⟫⟩]

def hl_or_intro_example : HlProof :=
  [⟨1, hlP, .assumption, ⟪1⟫⟩, ⟨2, disj hlQ hlP, .orIntro 1, ⟪1⟫⟩]

def hl_or_elim_example : HlProof :=
  [⟨1, disj hlP hlQ, .assumption, ⟪1⟫⟩, ⟨2, hlP, .assumption, ⟪2⟫⟩,
   ⟨3, disj hlQ hlP, .orIntro 2, ⟪2⟫⟩, ⟨4, hlQ, .assumption, ⟪4⟫⟩,
   ⟨5, disj hlQ hlP, .orIntro 4, ⟪4⟫⟩, ⟨6, disj hlQ hlP, .orElim 1 2 3 4 5, ⟪1⟫⟩]

def hl_raa_example : HlProof :=
  [⟨1, hlP, .assumption, ⟪1⟫⟩, ⟨2, neg hlP, .assumption, ⟪2⟫⟩,
   ⟨3, conj hlP (neg hlP), .andIntro 1 2, ⟪1, 2⟫⟩, ⟨4, neg hlP, .raa 1 3, ⟪2⟫⟩]

def hl_forall_elim_example : HlProof :=
  [⟨1, all hlx (hlPredF (var hlx)), .assumption, ⟪1⟫⟩, ⟨2, hlPredF (const hla), .forallElim 1, ⟪1⟫⟩]

def hl_exists_intro_example : HlProof :=
  [⟨1, hlPredF (const hla), .assumption, ⟪1⟫⟩, ⟨2, ex hlx (hlPredF (var hlx)), .existsIntro 1, ⟪1⟫⟩]

def hl_forall_intro_example : HlProof :=
  [⟨1, all hlx (hlPredF (var hlx)), .assumption, ⟪1⟫⟩, ⟨2, hlPredF (const hla), .forallElim 1, ⟪1⟫⟩,
   ⟨3, all hlx (hlPredF (var hlx)), .forallIntro 2, ⟪1⟫⟩]

def hl_exists_elim_example : HlProof :=
  [⟨1, ex hlx (hlPredF (var hlx)), .assumption, ⟪1⟫⟩, ⟨2, hlPredF (const hla), .assumption, ⟪2⟫⟩,
   ⟨3, hlP, .assumption, ⟪3⟫⟩, ⟨4, hlP, .existsElim 1 2 3, ⟪1, 3⟫⟩]

def hl_eq_intro_example : HlProof := [⟨1, HlFormula.eq (const hla) (const hla), .eqIntro, ∅⟩]

def hl_eq_elim_example : HlProof :=
  [⟨1, hlPredF (const hla), .assumption, ⟪1⟫⟩, ⟨2, HlFormula.eq (const hla) (const hlb), .assumption, ⟪2⟫⟩,
   ⟨3, hlPredF (const hlb), .eqElim 1 2, ⟪1, 2⟫⟩]

def hl_lem_example : HlProof := [⟨1, disj hlP (neg hlP), .lem, ∅⟩]

def hl_prop_taut_example : HlProof := [⟨1, impl hlP hlP, .propTaut [], ∅⟩]

def hl_iff_intro_example : HlProof :=
  [⟨1, impl hlP hlQ, .assumption, ⟪1⟫⟩, ⟨2, impl hlQ hlP, .assumption, ⟪2⟫⟩,
   ⟨3, iff hlP hlQ, .iffIntro 1 2, ⟪1, 2⟫⟩]

def hl_iff_elim_example : HlProof :=
  [⟨1, iff hlP hlQ, .assumption, ⟪1⟫⟩, ⟨2, hlP, .assumption, ⟪2⟫⟩, ⟨3, hlQ, .iffElim 1 2, ⟪1, 2⟫⟩]

def hl_qn_example : HlProof :=
  [⟨1, neg (all hlx (hlPredF (var hlx))), .assumption, ⟪1⟫⟩,
   ⟨2, ex hlx (neg (hlPredF (var hlx))), .qn 1, ⟪1⟫⟩]

def hl_all_rule_examples : List HlProof :=
  [hl_assumption_example, hl_mp_example, hl_mt_example, hl_dn_example, hl_cp_example,
   hl_cp_example.take 3, hl_and_elim_example, hl_or_intro_example, hl_or_elim_example,
   hl_raa_example, hl_forall_elim_example, hl_exists_intro_example, hl_forall_intro_example,
   hl_exists_elim_example, hl_eq_intro_example, hl_eq_elim_example, hl_lem_example,
   hl_prop_taut_example, hl_iff_intro_example, hl_iff_elim_example, hl_qn_example]

theorem hl_all_authoritative_examples : hl_all_rule_examples.all hlCorrect = true := by
  decide +kernel

theorem hl_truth_constants_regression :
    hlPropositionalConsequence [] verum = true ∧ hlPropositionalConsequence [] falsum = false := by
  decide +kernel

end LF
