/-
Port of LF_HLW_Unfold.thy: the derivation-tree fallback of FitchConvert.hs on the exact HL
datatypes.  A verified Lemmon citation DAG is unfolded into a finite derivation, then laid
out as a Fitch proof, with local eigenconstant repair for ∀-introduction and ∃-elimination.
-/
import LemmonFitch.HL.Translate
import LemmonFitch.HL.Semantics
import LemmonFitch.HL.Scope
import LemmonFitch.Unfold

namespace LF
open HlFormula HlTerm HlLine

/-! ## Exact derivation trees -/

mutual
inductive HlDerivation where
  | mk : HlFormula → HlDRule → HlDerivation
inductive HlDRule where
  | assume : Int → HlDRule
  | premise : Int → HlDRule
  | mp : HlDerivation → HlDerivation → HlDRule
  | mt : HlDerivation → HlDerivation → HlDRule
  | dn : HlDerivation → HlDRule
  | cp : Int → HlFormula → HlDerivation → HlDRule
  | andI : HlDerivation → HlDerivation → HlDRule
  | andE : HlDerivation → HlDRule
  | orI : HlDerivation → HlDRule
  | orE : HlDerivation → Int → HlFormula → HlDerivation → Int → HlFormula → HlDerivation → HlDRule
  | raa : Int → HlFormula → HlDerivation → HlDRule
  | forallE : HlDerivation → HlDRule
  | forallI : HlDerivation → HlDRule
  | existsI : HlDerivation → HlDRule
  | existsE : HlDerivation → Int → HlFormula → HlDerivation → HlDRule
  | eqI
  | eqE : HlDerivation → HlDerivation → HlDRule
  | lem
  | propTaut : List HlDerivation → HlDRule
  | iffI : HlDerivation → HlDerivation → HlDRule
  | iffE : HlDerivation → HlDerivation → HlDRule
  | qn : HlDerivation → HlDRule
end

def HlDerivation.formula : HlDerivation → HlFormula
  | .mk phi _ => phi

def HlDerivation.rule : HlDerivation → HlDRule
  | .mk _ r => r

/-! ## Unfolding the verified citation DAG -/

def hlUnfoldDerivation : Nat → HlProof → Int → Option HlDerivation
  | 0, _, _ => none
  | fuel + 1, P, n =>
      match hlLookupLine P n with
      | none => none
      | some l =>
          let node := HlDerivation.mk l.hlFormula
          let rec2 (m k : Int) (f : HlDerivation → HlDerivation → HlDRule) : Option HlDerivation :=
            match hlUnfoldDerivation fuel P m, hlUnfoldDerivation fuel P k with
            | some d1, some d2 => some (node (f d1 d2))
            | _, _ => none
          match l.hlJustification with
          | .assumption => some (node (if n ∈ hlDischargedAssumptions P then .assume n else .premise n))
          | .mp m k => rec2 m k .mp
          | .mt m k => rec2 m k .mt
          | .dn m => (hlUnfoldDerivation fuel P m).map (node ∘ .dn)
          | .cp a c => match hlFormulaAt P a, hlUnfoldDerivation fuel P c with
              | some asm, some body => some (node (.cp a asm body))
              | _, _ => none
          | .andIntro m k => rec2 m k .andI
          | .andElim m => (hlUnfoldDerivation fuel P m).map (node ∘ .andE)
          | .orIntro m => (hlUnfoldDerivation fuel P m).map (node ∘ .orI)
          | .orElim d a1 c1 a2 c2 =>
              match hlUnfoldDerivation fuel P d, hlFormulaAt P a1, hlUnfoldDerivation fuel P c1,
                hlFormulaAt P a2, hlUnfoldDerivation fuel P c2 with
              | some dd, some f1, some b1, some f2, some b2 => some (node (.orE dd a1 f1 b1 a2 f2 b2))
              | _, _, _, _, _ => none
          | .raa a c => match hlFormulaAt P a, hlUnfoldDerivation fuel P c with
              | some asm, some body => some (node (.raa a asm body))
              | _, _ => none
          | .forallElim m => (hlUnfoldDerivation fuel P m).map (node ∘ .forallE)
          | .existsIntro m => (hlUnfoldDerivation fuel P m).map (node ∘ .existsI)
          | .forallIntro m => (hlUnfoldDerivation fuel P m).map (node ∘ .forallI)
          | .existsElim m a c =>
              match hlUnfoldDerivation fuel P m, hlFormulaAt P a, hlUnfoldDerivation fuel P c with
              | some src, some asm, some body => some (node (.existsE src a asm body))
              | _, _, _ => none
          | .eqIntro => some (node .eqI)
          | .eqElim m k => rec2 m k .eqE
          | .lem => some (node .lem)
          | .propTaut ms => (hlSequenceOptions (ms.map (hlUnfoldDerivation fuel P))).map (node ∘ .propTaut)
          | .iffIntro m k => rec2 m k .iffI
          | .iffElim m k => rec2 m k .iffE
          | .qn m => (hlUnfoldDerivation fuel P m).map (node ∘ .qn)

/- The handwritten fallback calls an assumption discharged when any line of the source discharges
it; after dead lines are removed that is too coarse, so leaves are classified by their actual
ancestors. -/
mutual
def hlClassifyAssumptions (bound : List Int) : HlDerivation → HlDerivation
  | .mk phi r => .mk phi (hlClassifyRule bound r)
def hlClassifyRule (bound : List Int) : HlDRule → HlDRule
  | .assume i | .premise i => if i ∈ bound then .assume i else .premise i
  | .mp d1 d2 => .mp (hlClassifyAssumptions bound d1) (hlClassifyAssumptions bound d2)
  | .mt d1 d2 => .mt (hlClassifyAssumptions bound d1) (hlClassifyAssumptions bound d2)
  | .dn d => .dn (hlClassifyAssumptions bound d)
  | .cp i p d => .cp i p (hlClassifyAssumptions (i :: bound) d)
  | .andI d1 d2 => .andI (hlClassifyAssumptions bound d1) (hlClassifyAssumptions bound d2)
  | .andE d => .andE (hlClassifyAssumptions bound d)
  | .orI d => .orI (hlClassifyAssumptions bound d)
  | .orE d0 a1 p1 d1 a2 p2 d2 => .orE (hlClassifyAssumptions bound d0)
      a1 p1 (hlClassifyAssumptions (a1 :: bound) d1) a2 p2 (hlClassifyAssumptions (a2 :: bound) d2)
  | .raa i p d => .raa i p (hlClassifyAssumptions (i :: bound) d)
  | .forallE d => .forallE (hlClassifyAssumptions bound d)
  | .forallI d => .forallI (hlClassifyAssumptions bound d)
  | .existsI d => .existsI (hlClassifyAssumptions bound d)
  | .existsE d0 i p d => .existsE (hlClassifyAssumptions bound d0) i p (hlClassifyAssumptions (i :: bound) d)
  | .eqI => .eqI
  | .eqE d1 d2 => .eqE (hlClassifyAssumptions bound d1) (hlClassifyAssumptions bound d2)
  | .lem => .lem
  | .propTaut ds => .propTaut (hlClassifyList bound ds)
  | .iffI d1 d2 => .iffI (hlClassifyAssumptions bound d1) (hlClassifyAssumptions bound d2)
  | .iffE d1 d2 => .iffE (hlClassifyAssumptions bound d1) (hlClassifyAssumptions bound d2)
  | .qn d => .qn (hlClassifyAssumptions bound d)
def hlClassifyList (bound : List Int) : List HlDerivation → List HlDerivation
  | [] => []
  | d :: ds => hlClassifyAssumptions bound d :: hlClassifyList bound ds
end

def hlToDerivation (P : HlProof) : Option HlDerivation :=
  if P = [] ∨ ¬ hlVerifiedCorrect P then none
  else (hlUnfoldDerivation (P.length + 1) P ((P.getLast?.map hlLineNumber).getD 0)).map
    (hlClassifyAssumptions [])

/-! ## Renaming and freshness -/

def hlRenameTerm (old new : HlName) : HlTerm → HlTerm
  | var x => var x
  | const a => const (if a = old then new else a)

def hlRenameFormula (old new : HlName) : HlFormula → HlFormula
  | pred P ts => pred P (ts.map (hlRenameTerm old new))
  | tv b => tv b
  | neg p => neg (hlRenameFormula old new p)
  | conj p q => conj (hlRenameFormula old new p) (hlRenameFormula old new q)
  | disj p q => disj (hlRenameFormula old new p) (hlRenameFormula old new q)
  | impl p q => impl (hlRenameFormula old new p) (hlRenameFormula old new q)
  | iff p q => iff (hlRenameFormula old new p) (hlRenameFormula old new q)
  | all x p => all x (hlRenameFormula old new p)
  | ex x p => ex x (hlRenameFormula old new p)

mutual
def hlRenameDerivation (old new : HlName) : HlDerivation → HlDerivation
  | .mk phi r => .mk (hlRenameFormula old new phi) (hlRenameRule old new r)
def hlRenameRule (old new : HlName) : HlDRule → HlDRule
  | .assume i => .assume i
  | .premise i => .premise i
  | .mp d1 d2 => .mp (hlRenameDerivation old new d1) (hlRenameDerivation old new d2)
  | .mt d1 d2 => .mt (hlRenameDerivation old new d1) (hlRenameDerivation old new d2)
  | .dn d => .dn (hlRenameDerivation old new d)
  | .cp i p d => .cp i (hlRenameFormula old new p) (hlRenameDerivation old new d)
  | .andI d1 d2 => .andI (hlRenameDerivation old new d1) (hlRenameDerivation old new d2)
  | .andE d => .andE (hlRenameDerivation old new d)
  | .orI d => .orI (hlRenameDerivation old new d)
  | .orE d0 a1 p1 d1 a2 p2 d2 => .orE (hlRenameDerivation old new d0)
      a1 (hlRenameFormula old new p1) (hlRenameDerivation old new d1)
      a2 (hlRenameFormula old new p2) (hlRenameDerivation old new d2)
  | .raa i p d => .raa i (hlRenameFormula old new p) (hlRenameDerivation old new d)
  | .forallE d => .forallE (hlRenameDerivation old new d)
  | .forallI d => .forallI (hlRenameDerivation old new d)
  | .existsI d => .existsI (hlRenameDerivation old new d)
  | .existsE d0 i p d => .existsE (hlRenameDerivation old new d0) i (hlRenameFormula old new p)
      (hlRenameDerivation old new d)
  | .eqI => .eqI
  | .eqE d1 d2 => .eqE (hlRenameDerivation old new d1) (hlRenameDerivation old new d2)
  | .lem => .lem
  | .propTaut ds => .propTaut (hlRenameList old new ds)
  | .iffI d1 d2 => .iffI (hlRenameDerivation old new d1) (hlRenameDerivation old new d2)
  | .iffE d1 d2 => .iffE (hlRenameDerivation old new d1) (hlRenameDerivation old new d2)
  | .qn d => .qn (hlRenameDerivation old new d)
def hlRenameList (old new : HlName) : List HlDerivation → List HlDerivation
  | [] => []
  | d :: ds => hlRenameDerivation old new d :: hlRenameList old new ds
end

mutual
def hlDerivationFormulas : HlDerivation → List HlFormula
  | .mk phi r => phi :: hlRuleFormulas r
def hlRuleFormulas : HlDRule → List HlFormula
  | .assume _ | .premise _ | .eqI | .lem => []
  | .mp d1 d2 | .mt d1 d2 | .andI d1 d2 | .eqE d1 d2 | .iffI d1 d2 | .iffE d1 d2 =>
      hlDerivationFormulas d1 ++ hlDerivationFormulas d2
  | .dn d | .andE d | .orI d | .forallE d | .forallI d | .existsI d | .qn d => hlDerivationFormulas d
  | .cp _ p d | .raa _ p d => p :: hlDerivationFormulas d
  | .orE d0 _ p1 d1 _ p2 d2 =>
      p1 :: p2 :: (hlDerivationFormulas d0 ++ hlDerivationFormulas d1 ++ hlDerivationFormulas d2)
  | .existsE d0 _ p d => p :: (hlDerivationFormulas d0 ++ hlDerivationFormulas d)
  | .propTaut ds => hlListFormulas ds
def hlListFormulas : List HlDerivation → List HlFormula
  | [] => []
  | d :: ds => hlDerivationFormulas d ++ hlListFormulas ds
end

def hlDerivationConstants (d : HlDerivation) : List HlName :=
  (hlDerivationFormulas d).flatMap hlConstantsInFormula

def hlFreshIndex (base k : Nat) : HlName := String.ofList (List.replicate (base + k) 'c')

def hlRenamePairsFormula : List (HlName × HlName) → HlFormula → HlFormula
  | [], p => p
  | (old, new) :: pairs, p => hlRenamePairsFormula pairs (hlRenameFormula old new p)

def hlRepairDerivation (base : Nat) : Nat → List HlName → HlDerivation →
    Nat × List (HlName × HlName) × HlDerivation
  | count, [], d => (count, [], d)
  | count, old :: olds, d =>
      let new := hlFreshIndex base count
      let r := hlRepairDerivation base (count + 1) olds (hlRenameDerivation old new d)
      (r.1, (old, new) :: r.2.1, r.2.2)

def hlConstantsInScope (scope : List HlFormula) : List HlName := scope.flatMap hlConstantsInFormula

def hlForallRepairConstants (scope : List HlFormula) (goal : HlFormula) (d : HlDerivation) : List HlName :=
  sortedSet ((hlConstantsInFormula d.formula).filter fun c =>
    c ∉ hlConstantsInFormula goal ∧ c ∈ hlConstantsInScope scope)

def hlExistsRepairConstants (scope : List HlFormula) (asm : HlFormula) (source : HlDerivation)
    (goal : HlFormula) : List HlName :=
  sortedSet ((hlConstantsInFormula asm).filter fun c =>
    c ∉ hlConstantsInFormula source.formula ∧ c ∉ hlConstantsInFormula goal ∧ c ∈ hlConstantsInScope scope)

/-! ## Premises and layout environment -/

mutual
def hlPremisesOf : HlDerivation → List (Int × HlFormula)
  | .mk phi r => hlRulePremises phi r
def hlRulePremises (phi : HlFormula) : HlDRule → List (Int × HlFormula)
  | .premise i => [(i, phi)]
  | .assume _ | .eqI | .lem => []
  | .mp d1 d2 | .mt d1 d2 | .andI d1 d2 | .eqE d1 d2 | .iffI d1 d2 | .iffE d1 d2 =>
      hlPremisesOf d1 ++ hlPremisesOf d2
  | .dn d | .andE d | .orI d | .forallE d | .forallI d | .existsI d | .qn d
  | .cp _ _ d | .raa _ _ d => hlPremisesOf d
  | .orE d0 _ _ d1 _ _ d2 => hlPremisesOf d0 ++ hlPremisesOf d1 ++ hlPremisesOf d2
  | .existsE d0 _ _ d => hlPremisesOf d0 ++ hlPremisesOf d
  | .propTaut ds => hlListPremises ds
def hlListPremises : List HlDerivation → List (Int × HlFormula)
  | [] => []
  | d :: ds => hlPremisesOf d ++ hlListPremises ds
end

abbrev HlLayoutEnvironment := List (Int × Int × HlFormula)

def hlNumberPremises : Int → List (Int × HlFormula) → HlLayoutEnvironment
  | _, [] => []
  | next, (source, phi) :: premises => (source, next, phi) :: hlNumberPremises (next + 1) premises

/-- Isabelle's `sort_key` with an integer key, by insertion. -/
def hlInsortKey {β : Type} (f : β → Int) (x : β) : List β → List β
  | [] => [x]
  | y :: ys => if f x ≤ f y then x :: y :: ys else y :: hlInsortKey f x ys

def hlSortKey {β : Type} (f : β → Int) (xs : List β) : List β := xs.foldr (hlInsortKey f) []

def hlPremiseEnvironment (d : HlDerivation) : HlLayoutEnvironment :=
  hlNumberPremises 1 (hlSortKey Prod.fst (remdupsI (hlPremisesOf d)))

def hlEnvironmentLine : HlLayoutEnvironment → Int → Int
  | [], _ => 0
  | (i, n, _) :: env, source => if i = source then n else hlEnvironmentLine env source

def hlPremiseFitchLines (env : HlLayoutEnvironment) : HlFitchProof :=
  env.map fun e => .line e.2.1 e.2.2 .premise

/-! ## Emitting a Fitch proof -/

abbrev HlEmitResult := HlFitchProof × Int × Int × Nat

def hlEmitDerivationsUsing (emit : Int → Nat → HlDerivation → HlEmitResult) :
    Int → Nat → List HlDerivation → HlFitchProof × List Int × Int × Nat
  | next, count, [] => ([], [], next, count)
  | next, count, d :: ds =>
      let r := emit next count d
      let s := hlEmitDerivationsUsing emit r.2.2.1 r.2.2.2 ds
      (r.1 ++ s.1, r.2.1 :: s.2.1, s.2.2.1, s.2.2.2)

/-- A box closed at `bodyLine`; a body with no lines of its own gets a reiteration. -/
def hlCloseBox (assumptionLine : Int) (bodyFormula : HlFormula) (bodyItems : HlFitchProof)
    (bodyLine next1 : Int) : HlFitchProof × Int × Int :=
  if bodyItems = [] ∧ bodyLine ≠ assumptionLine then
    ([.line next1 bodyFormula (.reit bodyLine)], next1, next1 + 1)
  else (bodyItems, bodyLine, next1)

def hlEmitDerivationFuel : List Unit → Nat → HlLayoutEnvironment → List HlFormula → Int → Nat →
    HlDerivation → HlEmitResult
  | [], _, _, _, next, count, _ => ([], 0, next, count)
  | _ :: fuel, base, env, scope, next, count, .mk phi rule =>
      let go := hlEmitDerivationFuel fuel base
      let two (d1 d2 : HlDerivation) (mk : Int → Int → HlFRule) : HlEmitResult :=
        let r1 := go env scope next count d1
        let r2 := go env scope r1.2.2.1 r1.2.2.2 d2
        (r1.1 ++ r2.1 ++ [.line r2.2.2.1 phi (mk r1.2.1 r2.2.1)], r2.2.2.1, r2.2.2.1 + 1, r2.2.2.2)
      let one (d : HlDerivation) (mk : Int → HlFRule) : HlEmitResult :=
        let r := go env scope next count d
        (r.1 ++ [.line r.2.2.1 phi (mk r.2.1)], r.2.2.1, r.2.2.1 + 1, r.2.2.2)
      let box (a : Int) (af : HlFormula) (body : HlDerivation) (mk : HlSubref → HlFRule) : HlEmitResult :=
        let r := go ((a, next, af) :: env) (af :: scope) (next + 1) count body
        let c := hlCloseBox next body.formula r.1 r.2.1 r.2.2.1
        ([.sub next af c.1, .line c.2.2 phi (mk (next, c.2.1))], c.2.2, c.2.2 + 1, r.2.2.2)
      match rule with
      | .assume i | .premise i => ([], hlEnvironmentLine env i, next, count)
      | .mp d1 d2 => two d1 d2 .mp
      | .mt d1 d2 => two d1 d2 .mt
      | .dn d => one d .dn
      | .cp a af body => box a af body .cp
      | .andI d1 d2 => two d1 d2 .andI
      | .andE d => one d .andE
      | .orI d => one d .orI
      | .orE d0 a1 f1 b1 a2 f2 b2 =>
          let r0 := go env scope next count d0
          let as1 := r0.2.2.1
          let r1 := go ((a1, as1, f1) :: env) (f1 :: scope) (as1 + 1) r0.2.2.2 b1
          let c1 := hlCloseBox as1 b1.formula r1.1 r1.2.1 r1.2.2.1
          let as2 := c1.2.2
          let r2 := go ((a2, as2, f2) :: env) (f2 :: scope) (as2 + 1) r1.2.2.2 b2
          let c2 := hlCloseBox as2 b2.formula r2.1 r2.2.1 r2.2.2.1
          (r0.1 ++ [.sub as1 f1 c1.1, .sub as2 f2 c2.1,
              .line c2.2.2 phi (.orE r0.2.1 (as1, c1.2.1) (as2, c2.2.1))],
            c2.2.2, c2.2.2 + 1, r2.2.2.2)
      | .raa a af body => box a af body .raa
      | .forallE d => one d .forallE
      | .forallI d =>
          let bad := hlForallRepairConstants scope phi d
          let rep := hlRepairDerivation base count bad d
          let r := go env scope next rep.1 rep.2.2
          (r.1 ++ [.line r.2.2.1 phi (.forallI r.2.1)], r.2.2.1, r.2.2.1 + 1, r.2.2.2)
      | .existsI d => one d .existsI
      | .existsE source a af body =>
          let r0 := go env scope next count source
          let bad := hlExistsRepairConstants scope af source phi
          let rep := hlRepairDerivation base r0.2.2.2 bad body
          let raf := hlRenamePairsFormula rep.2.1 af
          let asl := r0.2.2.1
          let r1 := go ((a, asl, raf) :: env) (raf :: scope) (asl + 1) rep.1 rep.2.2
          let c := hlCloseBox asl rep.2.2.formula r1.1 r1.2.1 r1.2.2.1
          (r0.1 ++ [.sub asl raf c.1, .line c.2.2 phi (.existsE r0.2.1 (asl, c.2.1))],
            c.2.2, c.2.2 + 1, r1.2.2.2)
      | .eqI => ([.line next phi .eqI], next, next + 1, count)
      | .eqE d1 d2 => two d1 d2 .eqE
      | .lem => ([.line next phi .lem], next, next + 1, count)
      | .propTaut ds =>
          let r := hlEmitDerivationsUsing (fun nx ct d => go env scope nx ct d) next count ds
          (r.1 ++ [.line r.2.2.1 phi (.propTaut r.2.1)], r.2.2.1, r.2.2.1 + 1, r.2.2.2)
      | .iffI d1 d2 => two d1 d2 .iffI
      | .iffE d1 d2 => two d1 d2 .iffE
      | .qn d => one d .qn

mutual
def hlDerivationSize : HlDerivation → Nat
  | .mk _ r => hlRuleSize r + 1
def hlRuleSize : HlDRule → Nat
  | .assume _ | .premise _ | .eqI | .lem => 0
  | .mp d1 d2 | .mt d1 d2 | .andI d1 d2 | .eqE d1 d2 | .iffI d1 d2 | .iffE d1 d2 =>
      hlDerivationSize d1 + hlDerivationSize d2
  | .dn d | .andE d | .orI d | .forallE d | .forallI d | .existsI d | .qn d
  | .cp _ _ d | .raa _ _ d => hlDerivationSize d
  | .orE d0 _ _ d1 _ _ d2 => hlDerivationSize d0 + hlDerivationSize d1 + hlDerivationSize d2
  | .existsE d0 _ _ d => hlDerivationSize d0 + hlDerivationSize d
  | .propTaut ds => hlListSize ds
def hlListSize : List HlDerivation → Nat
  | [] => 0
  | d :: ds => hlDerivationSize d + hlListSize ds
end

def hlEmitDerivation (base : Nat) (env : HlLayoutEnvironment) (scope : List HlFormula) (next : Int)
    (count : Nat) (d : HlDerivation) : HlEmitResult :=
  hlEmitDerivationFuel (List.replicate (hlDerivationSize d + 1) ()) base env scope next count d

def hlEmitDerivations (base : Nat) (env : HlLayoutEnvironment) (scope : List HlFormula) (next : Int)
    (count : Nat) (ds : List HlDerivation) : HlFitchProof × List Int × Int × Nat :=
  hlEmitDerivationsUsing (fun nx ct d => hlEmitDerivation base env scope nx ct d) next count ds

def hlDerivationToFitch (d : HlDerivation) : HlFitchProof :=
  let env := hlPremiseEnvironment d
  let base := maxlen (sortedSet (hlDerivationConstants d)) + 1
  hlPremiseFitchLines env ++ (hlEmitDerivation base env (env.map (·.2.2)) (1 + env.length) 0 d).1

/-! ## The checked exact translation -/

inductive HlRoute where
  | direct
  | viaTree
  deriving DecidableEq, Repr

/-- The tree image is accepted only after the exact checker approves it. -/
def hlTreeAccepted (P : HlProof) (F : HlFitchProof) : Prop :=
  hlFitchCorrect F ∧ (∀ p ∈ hlFitchPremises F, p ∈ hlOpenPremises P) ∧ hlConclusion (δH F) = hlConclusion P

instance (P : HlProof) (F : HlFitchProof) : Decidable (hlTreeAccepted P F) := by
  unfold hlTreeAccepted hlFitchCorrect; exact inferInstance

def hlViaTree (P : HlProof) : Sum HlTranslationError (HlRoute × HlFitchProof) :=
  match hlToDerivation P with
  | none => .inl (.sourceNotVerified 0)
  | some d =>
      let F := hlDerivationToFitch d
      if hlTreeAccepted P F then .inr (.viaTree, F) else .inl .targetNotVerified

def hlLemmonToFitch (P : HlProof) : Sum HlTranslationError (HlRoute × HlFitchProof) :=
  match hlLemmonToFitchDirect P with
  | .inr F => .inr (.direct, F)
  | .inl _ => hlViaTree P

def hlLemmonToFitchChecked (P : HlProof) : Sum HlTranslationError (HlRoute × HlFitchProof) :=
  match hlLemmonToFitchDirect P with
  | .inr F => if hlTreeAccepted P F then .inr (.direct, F) else hlViaTree P
  | .inl _ => hlViaTree P

theorem hl_exact_tree_cp_example :
    (hlViaTree hl_cp_example).elim (fun _ => false) (fun rF => decide (rF.1 = .viaTree ∧
      hlFitchVerified rF.2 ∧ hlConclusion (δH rF.2) = hlConclusion hl_cp_example)) = true := by
  decide +kernel

theorem hl_exact_complete_cp_example :
    (hlLemmonToFitchChecked hl_cp_example).elim (fun _ => false) (fun rF => decide (hlFitchVerified rF.2)) = true := by
  decide +kernel

def hl_shared_discharge_example : HlProof :=
  [⟨1, hlP, .assumption, ⟪1⟫⟩, ⟨2, hlQ, .assumption, ⟪2⟫⟩, ⟨3, conj hlP hlQ, .andIntro 1 2, ⟪1, 2⟫⟩,
   ⟨4, impl hlP (conj hlP hlQ), .cp 1 3, ⟪2⟫⟩, ⟨5, impl hlQ (conj hlP hlQ), .cp 2 3, ⟪1⟫⟩]

theorem hl_exact_complete_uses_tree :
    (hlLemmonToFitchChecked hl_shared_discharge_example).elim (fun _ => false) (fun rF =>
      decide (rF.1 = .viaTree ∧ hlFitchVerified rF.2 ∧
        hlConclusion (δH rF.2) = hlConclusion hl_shared_discharge_example)) = true := by
  decide +kernel

end LF
