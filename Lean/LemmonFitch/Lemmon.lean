/-
Port of LF_Lemmon.thy: Definition 1.  Justifications, Lemmon lines and
proofs, the dependency arithmetic of Definition 3, the rule side conditions,
and the checker (parametric in where side conditions read their assumptions).
-/
import LemmonFitch.Formula
import LemmonFitch.NSet

namespace LF

inductive Just where
  | assumption
  | mp : Nat → Nat → Just
  | cp : Nat → Nat → Just            -- assumption line, conclusion line
  | raa : Nat → Nat → Just
  | dn : Nat → Just
  | botI : Nat → Nat → Just
  | andIntro : Nat → Nat → Just
  | andElimL : Nat → Just
  | andElimR : Nat → Just
  | orIntroL : Nat → Just
  | orIntroR : Nat → Just
  | orElim : Nat → Nat → Nat → Nat → Nat → Just   -- disjunction, then two pairs
  | iffIntro : Nat → Nat → Just
  | iffElimL : Nat → Just
  | iffElimR : Nat → Just
  | forallElim : Nat → Just
  | forallIntro : Nat → Just
  | existsIntro : Nat → Just
  | existsElim : Nat → Nat → Nat → Just          -- existential, assumption, conclusion
  | eqIntro
  | eqElim : Nat → Nat → Just
  | reit : Nat → Just                            -- not one of the twenty-one
  deriving DecidableEq, Repr, Inhabited

namespace Just

def isReit : Just → Bool
  | reit _ => true
  | _ => false

def citedLines : Just → List Nat
  | assumption => []
  | mp i j | cp i j | raa i j | botI i j | andIntro i j | iffIntro i j | eqElim i j => [i, j]
  | dn i | andElimL i | andElimR i | orIntroL i | orIntroR i | iffElimL i | iffElimR i
  | forallElim i | forallIntro i | existsIntro i | reit i => [i]
  | orElim d a1 c1 a2 c2 => [d, a1, c1, a2, c2]
  | existsElim m a c => [m, a, c]
  | eqIntro => []

/-- The assumption/conclusion pairs a justification discharges. -/
def dischargePairs : Just → List (Nat × Nat)
  | cp a c | raa a c => [(a, c)]
  | orElim _ a1 c1 a2 c2 => [(a1, c1), (a2, c2)]
  | existsElim _ a c => [(a, c)]
  | _ => []

def discharges (j : Just) : Bool := !j.dischargePairs.isEmpty

end Just

structure PLine where
  lineNumber : Nat
  formula : Fm
  justification : Just
  references : NSet
  deriving DecidableEq, Repr

abbrev LemmonProof := List PLine

def lemmon21 (P : LemmonProof) : Bool := P.all (fun l => !l.justification.isReit)

def lookupLine : LemmonProof → Nat → Option PLine
  | [], _ => none
  | l :: ls, n => if l.lineNumber = n then some l else lookupLine ls n

def fmAt (P : LemmonProof) (n : Nat) : Option Fm := (lookupLine P n).map PLine.formula

def depsAt (P : LemmonProof) (n : Nat) : NSet :=
  match lookupLine P n with
  | none => ∅
  | some l => l.references

def justAt (P : LemmonProof) (n : Nat) : Option Just := (lookupLine P n).map PLine.justification

/-! ## The dependency arithmetic (Definition 3) -/

def depsOf (look : Nat → NSet) (j : Just) (self : Nat) : NSet :=
  match j with
  | .assumption => NSet.single self
  | .eqIntro => ∅
  | .cp a c | .raa a c => (look c).erase a
  | .orElim d a1 c1 a2 c2 => look d ∪ (look c1).erase a1 ∪ (look c2).erase a2
  | .existsElim m a c => look m ∪ (look c).erase a
  | _ => NSet.sUnion (j.citedLines.map look)

/-! ## Side conditions -/

def arbitraryIn (a : Nm) (ps : List Fm) : Bool := ps.all (fun p => !decide (p.occurs a))

/-- The names by which `q` could have been got from `p` by instantiating `x`. -/
def instWitnesses (x : Vr) (p q : Fm) : List Nm :=
  if x ∈ p.fvs then q.names.filter (fun a => p.inst x a = q) else []

theorem instWitnesses_sound {x : Vr} {p q : Fm} {a : Nm} (h : a ∈ instWitnesses x p q) :
    p.inst x a = q := by
  unfold instWitnesses at h
  split at h
  · simpa using (List.mem_filter.1 h).2
  · simp at h

theorem instWitnesses_complete {x : Vr} {p q : Fm} {a : Nm} (hx : x ∈ p.fvs) (h : p.inst x a = q) :
    a ∈ instWitnesses x p q := by
  have : (p.inst x a).occurs a := (Fm.occurs_inst x a a p).2 (Or.inr ⟨rfl, hx⟩)
  subst h
  simp [instWitnesses, hx, List.mem_filter]
  exact this

def instOK (x : Vr) (p q : Fm) : Bool :=
  if x ∈ p.fvs then !(instWitnesses x p q).isEmpty else decide (q = p)

def genOK (x : Vr) (p psi : Fm) (As : List Fm) : Bool :=
  if x ∈ p.fvs then
    (instWitnesses x p psi).any (fun a => !decide (p.occurs a) && arbitraryIn a As)
  else decide (psi = p)

def witOK (x : Vr) (p psi phi : Fm) (As : List Fm) : Bool :=
  if x ∈ p.fvs then
    (instWitnesses x p psi).any
      (fun b => !decide (p.occurs b) && !decide (phi.occurs b) && arbitraryIn b As)
  else decide (psi = p)

theorem arbitraryIn_antitone {a : Nm} {As Bs : List Fm} (h : ∀ p ∈ As, p ∈ Bs)
    (hb : arbitraryIn a Bs = true) : arbitraryIn a As = true := by
  simp only [arbitraryIn, List.all_eq_true] at *
  exact fun p hp => hb p (h p hp)

theorem genOK_antitone {x : Vr} {p psi : Fm} {As Bs : List Fm} (h : ∀ q ∈ As, q ∈ Bs)
    (hb : genOK x p psi Bs = true) : genOK x p psi As = true := by
  unfold genOK at *
  split at hb
  · rename_i hx
    simp only [hx, ite_true, List.any_eq_true, Bool.and_eq_true] at hb ⊢
    obtain ⟨a, ha, h1, h2⟩ := hb
    exact ⟨a, ha, h1, arbitraryIn_antitone h h2⟩
  · rename_i hx; simp only [hx, ite_false]; exact hb

theorem witOK_antitone {x : Vr} {p psi phi : Fm} {As Bs : List Fm} (h : ∀ q ∈ As, q ∈ Bs)
    (hb : witOK x p psi phi Bs = true) : witOK x p psi phi As = true := by
  unfold witOK at *
  split at hb
  · rename_i hx
    simp only [hx, ite_true, List.any_eq_true, Bool.and_eq_true] at hb ⊢
    obtain ⟨a, ha, ⟨h1, h2⟩, h3⟩ := hb
    exact ⟨a, ha, ⟨h1, h2⟩, arbitraryIn_antitone h h3⟩
  · rename_i hx; simp only [hx, ite_false]; exact hb

/-- `eqsub a b p q`: `q` comes from `p` by replacing some occurrences of `a` by `b`. -/
def eqsubT (a b : Nm) : Trm → Trm → Bool
  | .nm c, .nm d => decide (c = d) || (decide (c = a) && decide (d = b))
  | .vr x, .vr y => decide (x = y)
  | _, _ => false

def eqsubTs (a b : Nm) : List Trm → List Trm → Bool
  | [], [] => true
  | t :: ts, u :: us => eqsubT a b t u && eqsubTs a b ts us
  | _, _ => false

def eqsub (a b : Nm) : Fm → Fm → Bool
  | .atom P ts, .atom Q us => decide (P = Q) && eqsubTs a b ts us
  | .eqf t u, .eqf t' u' => eqsubT a b t t' && eqsubT a b u u'
  | .bot, .bot => true
  | .neg p, .neg p' => eqsub a b p p'
  | .conj p q, .conj p' q' | .disj p q, .disj p' q'
  | .impl p q, .impl p' q' | .iff p q, .iff p' q' => eqsub a b p p' && eqsub a b q q'
  | .uni x p, .uni y p' | .exi x p, .exi y p' => decide (x = y) && eqsub a b p p'
  | _, _ => false

/-! ## Assumptions of a line, and the rule check -/

def depFms (E : LemmonProof) (G : NSet) : List Fm :=
  (E.filter (fun l => decide (l.lineNumber ∈ G))).map PLine.formula

def isAssumptionLine (E : LemmonProof) (a : Nat) : Bool := justAt E a == some .assumption

/-- `ruleOK E φ As j`: line formula `φ` follows by `j` from the lines of `E`;
the eigenconstant side conditions range over the assumption formulas `As`. -/
def ruleOK (E : LemmonProof) (phi : Fm) (As : List Fm) : Just → Bool
  | .assumption => true
  | .mp i j =>
      match fmAt E i with
      | some (.impl p q) => fmAt E j == some p && phi == q
      | _ => false
  | .cp a c =>
      isAssumptionLine E a &&
      match fmAt E a, fmAt E c with
      | some p, some q => phi == .impl p q
      | _, _ => false
  | .raa a c =>
      isAssumptionLine E a && fmAt E c == some .bot &&
      match fmAt E a with
      | some p => phi == .neg p
      | _ => false
  | .dn i => fmAt E i == some (.neg (.neg phi))
  | .botI i j =>
      phi == .bot &&
      match fmAt E i with
      | some p => fmAt E j == some (.neg p)
      | _ => false
  | .andIntro i j =>
      match phi with
      | .conj p q => fmAt E i == some p && fmAt E j == some q
      | _ => false
  | .andElimL i =>
      match fmAt E i with
      | some (.conj p _) => phi == p
      | _ => false
  | .andElimR i =>
      match fmAt E i with
      | some (.conj _ q) => phi == q
      | _ => false
  | .orIntroL i =>
      match phi with
      | .disj p _ => fmAt E i == some p
      | _ => false
  | .orIntroR i =>
      match phi with
      | .disj _ q => fmAt E i == some q
      | _ => false
  | .orElim d a1 c1 a2 c2 =>
      isAssumptionLine E a1 && isAssumptionLine E a2 &&
      fmAt E c1 == some phi && fmAt E c2 == some phi &&
      match fmAt E d with
      | some (.disj p q) => fmAt E a1 == some p && fmAt E a2 == some q
      | _ => false
  | .iffIntro i j =>
      match phi with
      | .iff p q => fmAt E i == some (.impl p q) && fmAt E j == some (.impl q p)
      | _ => false
  | .iffElimL i =>
      match phi with
      | .impl p q => fmAt E i == some (.iff p q)
      | _ => false
  | .iffElimR i =>
      match phi with
      | .impl q p => fmAt E i == some (.iff p q)
      | _ => false
  | .forallElim i =>
      match fmAt E i with
      | some (.uni x p) => instOK x p phi
      | _ => false
  | .forallIntro i =>
      match phi, fmAt E i with
      | .uni x p, some psi => genOK x p psi As
      | _, _ => false
  | .existsIntro i =>
      match phi, fmAt E i with
      | .exi x p, some psi => instOK x p psi
      | _, _ => false
  | .existsElim m a c =>
      isAssumptionLine E a && fmAt E c == some phi &&
      match fmAt E m, fmAt E a with
      | some (.exi x p), some psi => witOK x p psi phi As
      | _, _ => false
  | .eqIntro =>
      match phi with
      | .eqf (.nm a) (.nm b) => a == b
      | _ => false
  | .eqElim i j =>
      match fmAt E i with
      | some (.eqf (.nm a) (.nm b)) =>
          match fmAt E j with
          | some psi => eqsub a b psi phi
          | _ => false
      | _ => false
  | .reit i => fmAt E i == some phi

/-- The side conditions are antitone in the assumption list (Section 6.2). -/
theorem ruleOK_antitone {E : LemmonProof} {phi : Fm} {As Bs : List Fm} {j : Just}
    (h : ∀ q ∈ As, q ∈ Bs) (hb : ruleOK E phi Bs j = true) : ruleOK E phi As j = true := by
  cases j with
  | forallIntro i =>
      simp only [ruleOK] at hb ⊢
      split at hb <;> first | exact genOK_antitone h hb | simp_all
  | existsElim m a c =>
      simp only [ruleOK, Bool.and_eq_true] at hb ⊢
      refine ⟨hb.1, ?_⟩
      split at hb <;> first | exact witOK_antitone h hb.2 | simp_all
  | _ => simp only [ruleOK] at hb ⊢; try exact hb

theorem ruleOK_indep {E : LemmonProof} {phi : Fm} {As Bs : List Fm} {j : Just}
    (h1 : ∀ i, j ≠ .forallIntro i) (h2 : ∀ m a c, j ≠ .existsElim m a c) :
    ruleOK E phi As j = ruleOK E phi Bs j := by
  cases j <;> simp_all [ruleOK]

/-! ## The checker -/

/-- Where side conditions get their assumptions: the prefix already checked,
the line number, and its dependency set. -/
abbrev AsmSrc := LemmonProof → Nat → NSet → List Fm

def lineOKGen (A : AsmSrc) (E : LemmonProof) (l : PLine) : Bool :=
  let G := depsOf (depsAt E) l.justification l.lineNumber
  decide (l.references = G) &&
  l.justification.citedLines.all (fun m => (lookupLine E m).isSome) &&
  ruleOK E l.formula (A E l.lineNumber G) l.justification

def checkFromGen (A : AsmSrc) : LemmonProof → LemmonProof → Bool
  | _, [] => true
  | E, l :: ls => lineOKGen A E l && checkFromGen A (E ++ [l]) ls

def depSrc : AsmSrc := fun E _ G => depFms E G

abbrev lineOK := lineOKGen depSrc
abbrev checkFrom := checkFromGen depSrc

def lemmonCorrect (P : LemmonProof) : Prop :=
  (P.map PLine.lineNumber).Pairwise (· < ·) ∧ checkFrom [] P = true

instance (P : LemmonProof) : Decidable (lemmonCorrect P) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem checkFromGen_antitone {A B : AsmSrc}
    (hAB : ∀ E n G, ∀ q ∈ A E n G, q ∈ B E n G) :
    ∀ {E P : LemmonProof}, checkFromGen B E P = true → checkFromGen A E P = true
  | _, [], _ => rfl
  | E, l :: ls, h => by
      simp only [checkFromGen, Bool.and_eq_true] at h ⊢
      refine ⟨?_, checkFromGen_antitone hAB h.2⟩
      have h1 := h.1
      simp only [lineOKGen, Bool.and_eq_true] at h1 ⊢
      exact ⟨h1.1, ruleOK_antitone (hAB _ _ _) h1.2⟩

/-! ## Conclusion and premises -/

def conclusion (P : LemmonProof) : Option Fm := P.getLast?.map PLine.formula

def openPremises (P : LemmonProof) : List Fm :=
  match P.getLast? with
  | none => []
  | some l => depFms P l.references

end LF
