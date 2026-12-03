/-
Port of LF_HLW_Formula.thy: the formula language of Halvorson's Haskell checker
(lemmon-checker-main/src/ProofTypes.hs), kept apart from the compact `Fm`.
It has a genuine Boolean constructor and writes equality as the predicate "=".
Name sets are lists read by membership; `sortedSet` is Isabelle's
`sorted_list_of_set`.
-/

namespace LF

abbrev HlName := String

inductive HlTerm where
  | var : HlName → HlTerm
  | const : HlName → HlTerm
  deriving DecidableEq, Repr, Inhabited

inductive HlFormula where
  | pred : HlName → List HlTerm → HlFormula
  | tv : Bool → HlFormula
  | neg : HlFormula → HlFormula
  | conj : HlFormula → HlFormula → HlFormula
  | disj : HlFormula → HlFormula → HlFormula
  | impl : HlFormula → HlFormula → HlFormula
  | iff : HlFormula → HlFormula → HlFormula
  | all : HlName → HlFormula → HlFormula
  | ex : HlName → HlFormula → HlFormula
  deriving DecidableEq, Repr, Inhabited

namespace HlFormula

abbrev falsum : HlFormula := .tv false
abbrev verum : HlFormula := .tv true
abbrev eq (t u : HlTerm) : HlFormula := .pred "=" [t, u]

end HlFormula

open HlTerm HlFormula

def hlInsortName (x : HlName) : List HlName → List HlName
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: hlInsortName x ys

/-- Isabelle's `sorted_list_of_set` on names; insertion sort, so the kernel evaluates it. -/
def sortedSet (l : List HlName) : List HlName := (l.foldr hlInsortName []).eraseDups

/-! ## Total versions of the ProofTypes operations -/

def hlVariablesInTerm : HlTerm → List HlName
  | var x => [x]
  | const _ => []

def hlConstantsInTerm : HlTerm → List HlName
  | var _ => []
  | const a => [a]

def hlVariablesInFormula : HlFormula → List HlName
  | pred _ ts => ts.flatMap hlVariablesInTerm
  | tv _ => []
  | neg p => hlVariablesInFormula p
  | conj p q | disj p q | impl p q | iff p q => hlVariablesInFormula p ++ hlVariablesInFormula q
  | all _ p | ex _ p => hlVariablesInFormula p

def hlConstantsInFormula : HlFormula → List HlName
  | pred _ ts => ts.flatMap hlConstantsInTerm
  | tv _ => []
  | neg p => hlConstantsInFormula p
  | conj p q | disj p q | impl p q | iff p q => hlConstantsInFormula p ++ hlConstantsInFormula q
  | all _ p | ex _ p => hlConstantsInFormula p

def hlFreeVariables : HlFormula → List HlName
  | pred _ ts => ts.flatMap hlVariablesInTerm
  | tv _ => []
  | neg p => hlFreeVariables p
  | conj p q | disj p q | impl p q | iff p q => hlFreeVariables p ++ hlFreeVariables q
  | all x p | ex x p => (hlFreeVariables p).filter (· ≠ x)

def hlSubstituteTerm (x : HlName) (t : HlTerm) : HlTerm → HlTerm
  | var y => if x = y then t else var y
  | const a => const a

def hlSubstituteFree (x : HlName) (t : HlTerm) : HlFormula → HlFormula
  | pred P ts => pred P (ts.map (hlSubstituteTerm x t))
  | tv b => tv b
  | neg p => neg (hlSubstituteFree x t p)
  | conj p q => conj (hlSubstituteFree x t p) (hlSubstituteFree x t q)
  | disj p q => disj (hlSubstituteFree x t p) (hlSubstituteFree x t q)
  | impl p q => impl (hlSubstituteFree x t p) (hlSubstituteFree x t q)
  | iff p q => iff (hlSubstituteFree x t p) (hlSubstituteFree x t q)
  | all y p => all y (if x = y then p else hlSubstituteFree x t p)
  | ex y p => ex y (if x = y then p else hlSubstituteFree x t p)

def hlFreeForUnder (B : List HlName) (x : HlName) (t : HlTerm) : HlFormula → Bool
  | pred _ ts => ts.all fun u => match u with
      | var y => y != x || (hlVariablesInTerm t).all (· ∉ B)
      | const _ => true
  | tv _ => true
  | neg p => hlFreeForUnder B x t p
  | conj p q | disj p q | impl p q | iff p q => hlFreeForUnder B x t p && hlFreeForUnder B x t q
  | all y p | ex y p => hlFreeForUnder (y :: B) x t p

def hlFreeFor (x : HlName) (t : HlTerm) (p : HlFormula) : Bool := hlFreeForUnder [] x t p

def hlReplaceConstantInTerm (a x : HlName) : HlTerm → HlTerm
  | const b => if a = b then var x else const b
  | var y => var y

def hlAbstractConstantFree (a x : HlName) : HlFormula → Option HlFormula
  | pred P ts => some (pred P (ts.map (hlReplaceConstantInTerm a x)))
  | tv b => some (tv b)
  | neg p => (hlAbstractConstantFree a x p).map neg
  | conj p q => match hlAbstractConstantFree a x p, hlAbstractConstantFree a x q with
      | some r, some s => some (conj r s) | _, _ => none
  | disj p q => match hlAbstractConstantFree a x p, hlAbstractConstantFree a x q with
      | some r, some s => some (disj r s) | _, _ => none
  | impl p q => match hlAbstractConstantFree a x p, hlAbstractConstantFree a x q with
      | some r, some s => some (impl r s) | _, _ => none
  | iff p q => match hlAbstractConstantFree a x p, hlAbstractConstantFree a x q with
      | some r, some s => some (iff r s) | _, _ => none
  | all y p => if y = x then none else (hlAbstractConstantFree a x p).map (all y)
  | ex y p => if y = x then none else (hlAbstractConstantFree a x p).map (ex y)

def hlAbstractMany : List (HlName × HlName) → HlFormula → Option HlFormula
  | [], p => some p
  | (x, a) :: ps, p => match hlAbstractConstantFree a x p with
      | none => none
      | some q => hlAbstractMany ps q

def hlEqualityFormula : HlFormula → Option (HlTerm × HlTerm)
  | pred P [t, u] => if P = "=" then some (t, u) else none
  | _ => none

def hlTermEqualUpToConstantReplacement (a b : HlName) : HlTerm → HlTerm → Bool
  | var x, var y => x == y
  | const c, const d => (c == a && d == b) || c == d
  | _, _ => false

def hlTermsEqualUpTo (a b : HlName) : List HlTerm → List HlTerm → Bool
  | [], [] => true
  | t :: ts, u :: us => hlTermEqualUpToConstantReplacement a b t u && hlTermsEqualUpTo a b ts us
  | _, _ => false

def hlEqualUpToConstantReplacement (a b : HlName) : HlFormula → HlFormula → Bool
  | pred P ts, pred Q us => P == Q && hlTermsEqualUpTo a b ts us
  | tv c, tv d => c == d
  | neg r, neg s => hlEqualUpToConstantReplacement a b r s
  | conj r s, conj u v | disj r s, disj u v | impl r s, impl u v | iff r s, iff u v =>
      hlEqualUpToConstantReplacement a b r u && hlEqualUpToConstantReplacement a b s v
  | all x r, all y s | ex x r, ex y s =>
      x == y && hlEqualUpToConstantReplacement a b r s
  | _, _ => false

/-! ## Quantifier-prefix operations used by the checker -/

def hlCollectForalls : HlFormula → List HlName × HlFormula
  | all x p => let (xs, q) := hlCollectForalls p; (x :: xs, q)
  | p => ([], p)

def hlCollectExists : HlFormula → List HlName × HlFormula
  | ex x p => let (xs, q) := hlCollectExists p; (x :: xs, q)
  | p => ([], p)

def hlPrefixForalls (xs : List HlName) (p : HlFormula) : HlFormula := xs.foldr all p

def hlPrefixExists (xs : List HlName) (p : HlFormula) : HlFormula := xs.foldr ex p

def hlEliminationCount (source destination : List HlName) : Option Nat :=
  let k := source.length - destination.length
  if destination.length ≤ source.length ∧ source.drop k = destination then some k else none

/-- The Haskell program marks a vacuous quantifier by the empty string; kept here. -/
def hlWitnessLists : List HlName → HlFormula → HlFormula → List (List HlName)
  | [], p, q => if p = q then [[]] else []
  | x :: xs, p, q =>
      if x ∉ hlFreeVariables p then (hlWitnessLists xs p q).map (List.cons "")
      else (sortedSet (hlConstantsInFormula q)).flatMap fun a =>
        (hlWitnessLists xs (hlSubstituteFree x (const a) p) q).map (List.cons a)

def hlInferWitnessConstsK (xs : List HlName) (p : HlFormula) (k : Nat) (q : HlFormula) :
    Option (List HlName) :=
  let candidates := hlWitnessLists (xs.take k) p q
  if candidates = [] then none else some (candidates.getLast!)

def hlQuantifierNegationForms : HlFormula → List HlFormula
  | neg (all x p) => neg (all x p) :: (hlQuantifierNegationForms (neg p)).map (ex x)
  | neg (ex x p) => neg (ex x p) :: (hlQuantifierNegationForms (neg p)).map (all x)
  | all x p => (hlQuantifierNegationForms p).map (all x)
  | ex x p => (hlQuantifierNegationForms p).map (ex x)
  | p => [p]
termination_by p => sizeOf p

def hlQuantifierNegationReachable (p q : HlFormula) : Bool :=
  match p with
  | neg _ => (hlQuantifierNegationForms p).contains q
  | _ => false

def hlQuantifierNegationEquivalent (p q : HlFormula) : Bool :=
  hlQuantifierNegationReachable p q || hlQuantifierNegationReachable q p

/-! ## Regression guards for formerly partial Haskell cases -/

theorem hl_boolean_operations_are_total (b : Bool) (x a : HlName) (t : HlTerm) :
    hlVariablesInFormula (tv b) = [] ∧ hlConstantsInFormula (tv b) = [] ∧
    hlFreeVariables (tv b) = [] ∧ hlSubstituteFree x t (tv b) = tv b ∧
    hlAbstractConstantFree a x (tv b) = some (tv b) := by
  simp [hlVariablesInFormula, hlConstantsInFormula, hlFreeVariables, hlSubstituteFree,
    hlAbstractConstantFree]

theorem hl_biconditional_replacement_is_total (a b : HlName) (p q r s : HlFormula) :
    hlEqualUpToConstantReplacement a b (iff p q) (iff r s) =
    (hlEqualUpToConstantReplacement a b p r && hlEqualUpToConstantReplacement a b q s) := by
  simp [hlEqualUpToConstantReplacement]

end LF
