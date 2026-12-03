/-
Port of LF_HLW_Rule_Transfer.thy: local transfer principles for all twenty-one authoritative HL
rules.  Isabelle's `int set`/`hl_name set` results are `ISet`/`List HlName` here; set inclusion
of name lists is stated by membership.
-/
import LemmonFitch.HL.Scope
import Lean

namespace LF
open HlLine

/-! ## The dependency component of rule checking -/

def hlExpectedReferences (P : HlProof) (n : Int) : HlJust → ISet
  | .assumption => ISet.single n
  | .cp a c | .raa a c => (hlRefsF P c).erase a
  | .orElim d a1 c1 a2 c2 => hlRefsF P d ∪ (hlRefsF P c1).erase a1 ∪
      (hlRefsF P c2).erase a2
  | .existsElim m a c => hlRefsF P m ∪ (hlRefsF P c).erase a
  | j => hlReferenceUnion P (hlCitedLines j)

def hlRuleDependenciesCorrect (P : HlProof) (l : HlLine) : Prop :=
  l.hlJustification = .lem ∨ l.hlReferences = hlExpectedReferences P l.hlLineNumber l.hlJustification

theorem hlRuleLookup_number {n : Int} {l : HlLine} : ∀ {P : HlProof}, hlLookupLine P n = some l →
    l.hlLineNumber = n
  | k :: P, h => by
      simp only [hlLookupLine] at h
      split at h
      · cases h; assumption
      · exact hlRuleLookup_number h

theorem hlRuleOKG_cited_exists {src : HlAsmSrc} {P : HlProof} {l : HlLine} {m : Int}
    (acc : hlRuleOKG src P l = true) (hm : m ∈ hlCitedLines l.hlJustification) :
    (hlLookupLine P m).isSome = true := by
  obtain ⟨n, f, j, G⟩ := l
  cases j with
  | propTaut ms =>
      simp only [hlRuleOKG, Bool.and_eq_true, List.all_eq_true] at acc
      exact acc.1.1 m hm
  | _ =>
      simp only [hlCitedLines, List.mem_cons, List.not_mem_nil, or_false] at hm <;>
      cases hk : hlLookupLine P m <;> simp only [Option.isSome_some, Option.isSome_none] <;>
      simp only [hlRuleOKG] at acc <;>
      rcases hm with rfl | rfl | rfl | rfl | rfl <;>
      (repeat' split at acc) <;> simp_all

@[simp] theorem hlRefsF_lookup {P : HlProof} {n : Int} {l : HlLine} (h : hlLookupLine P n = some l) :
    hlRefsF P n = l.hlReferences := by
  simp [hlRefsF, h]

theorem hlReferenceUnion_cons (P : HlProof) (n : Int) (ns : List Int) :
    hlReferenceUnion P (n :: ns) = hlRefsF P n ∪ hlReferenceUnion P ns := by
  ext x
  simp only [hlReferenceUnion, hlRefsF]
  cases h : hlLookupLine P n <;> simp [hlMapFilter, hlReferencesAt, h, ISet.sUnion]

open Lean Elab Tactic Meta in
/-- Adds `l.hlLineNumber = n` for every hypothesis `hlLookupLine P n = some l`. -/
elab "lookup_numbers" : tactic => withMainContext do
  let mut pfs : Array Expr := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let t ← instantiateMVars d.type
    if t.isAppOfArity ``Eq 3 && (t.getArg! 1).isAppOfArity ``LF.hlLookupLine 2 &&
        (t.getArg! 2).isAppOfArity ``Option.some 2 then
      pfs := pfs.push (← mkAppM ``LF.hlRuleLookup_number #[d.toExpr])
  for pf in pfs do
    liftMetaTactic fun g => do
      let g ← g.assert `num (← inferType pf) pf
      let (_, g) ← g.intro1P
      return [g]

@[simp] theorem hlReferenceUnion_nil (P : HlProof) : hlReferenceUnion P [] = ∅ := rfl

theorem hlRuleOKG_dependencies {src : HlAsmSrc} {P : HlProof} {l : HlLine} (acc : hlRuleOKG src P l = true) :
    hlRuleDependenciesCorrect P l := by
  obtain ⟨n, f, j, G⟩ := l
  unfold hlRuleDependenciesCorrect
  cases j with
  | lem => exact .inl rfl
  | propTaut ms =>
      right
      simp only [hlRuleOKG, Bool.and_eq_true, decide_eq_true_eq] at acc
      exact acc.2
  | _ =>
      right
      simp only [hlRuleOKG] at acc
      (repeat' split at acc) <;> (try simp at acc) <;>
        (lookup_numbers; ext x; simp_all [hlExpectedReferences, hlReferenceUnion_cons, hlCitedLines, or_assoc])

theorem hlRuleOK_expectedReferences {P : HlProof} {l : HlLine} (h : hlRuleOK P l = true)
    (ne : l.hlJustification ≠ .lem) :
    l.hlReferences = hlExpectedReferences P l.hlLineNumber l.hlJustification := by
  rw [← hlRuleOKG_hlDepSrc] at h
  exact (hlRuleOKG_dependencies h).resolve_left ne

/-! ## The exact sets inspected by the eigenconstant rules -/

def hlRuleEigenConstants (src : HlAsmSrc) (P : HlProof) (l : HlLine) : List HlName :=
  match l.hlJustification with
  | .forallIntro _ => hlAssumptionConstants P (src P l.hlLineNumber l.hlReferences)
  | .existsElim _ a c =>
      match hlLookupLine P a, hlLookupLine P c with
      | some la, some lc => hlReferencedConstants P ((src P lc.hlLineNumber lc.hlReferences).erase la.hlLineNumber)
      | _, _ => []
  | _ => []

theorem hlAssumptionConstants_mono {P : HlProof} {A B : ISet} (h : ∀ x ∈ A, x ∈ B) :
    ∀ c ∈ hlAssumptionConstants P A, c ∈ hlAssumptionConstants P B := by
  intro c hc
  simp only [hlAssumptionConstants, List.mem_flatMap, List.mem_filter, decide_eq_true_eq] at hc ⊢
  obtain ⟨l, ⟨hl, hA, hj⟩, hc⟩ := hc
  exact ⟨l, ⟨hl, h _ hA, hj⟩, hc⟩

theorem hlReferencedConstants_mono {P : HlProof} {A B : ISet} (h : ∀ x ∈ A, x ∈ B) :
    ∀ c ∈ hlReferencedConstants P A, c ∈ hlReferencedConstants P B := by
  intro c hc
  simp only [hlReferencedConstants, List.mem_flatMap, List.mem_filter, decide_eq_true_eq] at hc ⊢
  obtain ⟨l, ⟨hl, hA⟩, hc⟩ := hc
  exact ⟨l, ⟨hl, h _ hA⟩, hc⟩

theorem hlRuleOKG_eigen_antitone {src dst : HlAsmSrc} {P : HlProof} {l : HlLine}
    (acc : hlRuleOKG src P l = true)
    (sm : ∀ x ∈ hlRuleEigenConstants dst P l, x ∈ hlRuleEigenConstants src P l) :
    hlRuleOKG dst P l = true := by
  obtain ⟨n, f, j, G⟩ := l
  cases j with
  | forallIntro m =>
      simp only [hlRuleEigenConstants] at sm
      simp only [hlRuleOKG] at acc ⊢
      split
      · rename_i lm hlm
        simp only [hlm, Bool.and_eq_true] at acc
        rw [Bool.and_eq_true]
        refine ⟨acc.1, ?_⟩
        have acc := acc.2
        split
        · rename_i cs hcs
          simp only [hcs, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at acc ⊢
          exact ⟨⟨acc.1.1, fun xc hx h => acc.1.2 xc hx (sm _ h)⟩, acc.2⟩
        · rename_i hcs; simp [hcs] at acc
      · rename_i hlm; simp [hlm] at acc
  | existsElim m a c =>
      simp only [hlRuleOKG] at acc ⊢
      split
      · rename_i lm la lc hlm hla hlc
        simp only [hlm, hla, hlc, Bool.and_eq_true] at acc
        simp only [hlRuleEigenConstants, hla, hlc] at sm
        rw [Bool.and_eq_true]
        refine ⟨acc.1, ?_⟩
        have acc := acc.2
        split
        · rename_i k hk
          simp only [hk] at acc
          split
          · rename_i cs hcs
            simp only [hcs, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at acc ⊢
            exact ⟨⟨acc.1.1, fun w hw => ⟨(acc.1.2 w hw).1, fun h => (acc.1.2 w hw).2 (sm _ h)⟩⟩, acc.2⟩
          · rename_i hcs; simp [hcs] at acc
        · rename_i hk; simp [hk] at acc
      · rename_i hne
        split at acc
        · rename_i lm la lc hlm hla hlc; exact (hne lm la lc hlm hla hlc).elim
        · exact acc
  | _ => exact acc

theorem hlRuleOKG_assumption_antitone {src dst : HlAsmSrc} {P : HlProof} {l : HlLine}
    (acc : hlRuleOKG src P l = true) (sm : ∀ n G, ∀ x ∈ dst P n G, x ∈ src P n G) :
    hlRuleOKG dst P l = true := by
  refine hlRuleOKG_eigen_antitone acc ?_
  obtain ⟨n, f, j, G⟩ := l
  cases j with
  | forallIntro m => exact hlAssumptionConstants_mono (sm _ _)
  | existsElim m a c =>
      simp only [hlRuleEigenConstants]
      split
      · exact hlReferencedConstants_mono fun x hx => by
          rw [ISet.mem_erase] at hx ⊢; exact ⟨sm _ _ _ hx.1, hx.2⟩
      · intro x hx; simp at hx
  | _ => intro x hx; simp [hlRuleEigenConstants] at hx

theorem hlRuleOKG_non_eigen_independent {src dst : HlAsmSrc} {P : HlProof} {l : HlLine}
    (h1 : ∀ m, l.hlJustification ≠ .forallIntro m) (h2 : ∀ m a c, l.hlJustification ≠ .existsElim m a c) :
    hlRuleOKG src P l = hlRuleOKG dst P l := by
  obtain ⟨n, f, j, G⟩ := l
  cases j with
  | forallIntro m => exact absurd rfl (h1 m)
  | existsElim m a c => exact absurd rfl (h2 m a c)
  | _ => rfl

end LF
