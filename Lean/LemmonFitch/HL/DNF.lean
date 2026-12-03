/-
Port of LF_HLW_DNF.thy: executable propositional normalisation for the formula datatype of
Halvorson's PropDNF.hs.  The Haskell program omits biconditionals in several pattern matches;
this operation is total and eliminates biconditionals before building the DNF.
-/
import LemmonFitch.HL.Semantics

namespace LF
open HlFormula HlTerm

def hlIsPropositional : HlFormula → Bool
  | pred _ ts => ts.isEmpty
  | tv _ => true
  | neg p => hlIsPropositional p
  | conj p q | disj p q | impl p q | iff p q => hlIsPropositional p && hlIsPropositional q
  | all _ _ | ex _ _ => false

def hlEliminateImplications : HlFormula → HlFormula
  | pred P ts => pred P ts
  | tv b => tv b
  | neg p => neg (hlEliminateImplications p)
  | conj p q => conj (hlEliminateImplications p) (hlEliminateImplications q)
  | disj p q => disj (hlEliminateImplications p) (hlEliminateImplications q)
  | impl p q => disj (neg (hlEliminateImplications p)) (hlEliminateImplications q)
  | iff p q =>
      let p' := hlEliminateImplications p
      let q' := hlEliminateImplications q
      conj (disj (neg p') q') (disj (neg q') p')
  | all x p => all x (hlEliminateImplications p)
  | ex x p => ex x (hlEliminateImplications p)

-- `hlPushNegated p` is `hlPushNegations (neg p)`; the mutual form is structural, so the kernel evaluates it.
mutual
def hlPushNegations : HlFormula → HlFormula
  | neg p => hlPushNegated p
  | conj p q => conj (hlPushNegations p) (hlPushNegations q)
  | disj p q => disj (hlPushNegations p) (hlPushNegations q)
  | all x p => all x (hlPushNegations p)
  | ex x p => ex x (hlPushNegations p)
  | p => p

def hlPushNegated : HlFormula → HlFormula
  | neg p => hlPushNegations p
  | conj p q => disj (hlPushNegated p) (hlPushNegated q)
  | disj p q => conj (hlPushNegated p) (hlPushNegated q)
  | tv b => tv (!b)
  | all x p => ex x (hlPushNegated p)
  | ex x p => all x (hlPushNegated p)
  | p => neg p
end

def hlToNNF (p : HlFormula) : HlFormula := hlPushNegations (hlEliminateImplications p)

abbrev HlLiteral := HlName × Bool
abbrev HlClause := List HlLiteral

def hlDNFClauses : HlFormula → Option (List HlClause)
  | tv true => some [[]]
  | tv false => some []
  | disj p q => match hlDNFClauses p, hlDNFClauses q with
      | some ps, some qs => some (ps ++ qs)
      | _, _ => none
  | conj p q => match hlDNFClauses p, hlDNFClauses q with
      | some ps, some qs => some (ps.flatMap fun r => qs.map fun s => r ++ s)
      | _, _ => none
  | pred P [] => some [[(P, true)]]
  | neg (pred P []) => some [[(P, false)]]
  | _ => none

def hlLiteralFormula : HlLiteral → HlFormula
  | (P, true) => pred P []
  | (P, false) => neg (pred P [])

def hlConjoin : List HlFormula → HlFormula
  | [] => tv true
  | p :: rest => rest.foldl conj p

def hlDisjoin : List HlFormula → HlFormula
  | [] => tv false
  | p :: rest => rest.foldl disj p

def hlClausesFormula (clauses : List HlClause) : HlFormula :=
  hlDisjoin (clauses.map (hlConjoin ∘ List.map hlLiteralFormula))

def hlToDNF (p : HlFormula) : Option HlFormula :=
  if hlIsPropositional p then (hlDNFClauses (hlToNNF p)).map hlClausesFormula else none

theorem hlEliminateImplications_sound (M : HlInterp α) (p : HlFormula) :
    ∀ asg : HlName → α, hlSatisfies M asg (hlEliminateImplications p) ↔ hlSatisfies M asg p := by
  induction p with
  | pred | tv => intro asg; exact Iff.rfl
  | neg p ih => intro asg; simp only [hlEliminateImplications, hlSatisfies, ih]
  | conj p q ihp ihq | disj p q ihp ihq =>
      intro asg; simp only [hlEliminateImplications, hlSatisfies, ihp, ihq]
  | impl p q ihp ihq =>
      intro asg; simp only [hlEliminateImplications, hlSatisfies, ihp, ihq]
      exact ⟨fun h hp => h.resolve_left (Classical.not_not.2 hp), fun h => (Classical.em _).elim (fun hp => .inr (h hp)) .inl⟩
  | iff p q ihp ihq =>
      intro asg; simp only [hlEliminateImplications, hlSatisfies, ihp, ihq]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨fun hp => h1.resolve_left (Classical.not_not.2 hp), fun hq => h2.resolve_left (Classical.not_not.2 hq)⟩
      · rintro ⟨h1, h2⟩
        exact ⟨(Classical.em (hlSatisfies M asg p)).elim (fun hp => .inr (h1 hp)) .inl,
          (Classical.em (hlSatisfies M asg q)).elim (fun hq => .inr (h2 hq)) .inl⟩
  | all x p ih => intro asg; simp only [hlEliminateImplications, hlSatisfies, ih]
  | ex x p ih => intro asg; simp only [hlEliminateImplications, hlSatisfies, ih]

theorem hl_dnf_biconditional_example :
    hlToDNF (iff hlP hlQ) =
      some (disj (disj (disj (conj (neg hlP) (neg hlQ)) (conj (neg hlP) hlP)) (conj hlQ (neg hlQ)))
        (conj hlQ hlP)) := by decide +kernel

theorem hl_dnf_rejects_predicate_arguments : hlToDNF (hlPredF (const hla)) = none := by decide +kernel

end LF
