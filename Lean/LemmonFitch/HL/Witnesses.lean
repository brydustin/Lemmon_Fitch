/-
Port of LF_HLW_Witnesses.thy: simultaneous constant instantiation; successful witness lists
are unique, so the inferred witnesses survive fresh renaming.
-/
import LemmonFitch.HL.Renaming
import LemmonFitch.HL.Semantics

namespace LF
open HlFormula HlTerm

/-! ## Simultaneous constant instantiation -/

def hlInstantiateNameTerm (rho : HlName → Option HlName) : HlTerm → HlTerm
  | var x => match rho x with
      | none => var x
      | some c => const c
  | const c => const c

def hlInstantiateNames (rho : HlName → Option HlName) : HlFormula → HlFormula
  | pred P ts => pred P (ts.map (hlInstantiateNameTerm rho))
  | tv b => tv b
  | neg p => neg (hlInstantiateNames rho p)
  | conj p q => conj (hlInstantiateNames rho p) (hlInstantiateNames rho q)
  | disj p q => disj (hlInstantiateNames rho p) (hlInstantiateNames rho q)
  | impl p q => impl (hlInstantiateNames rho p) (hlInstantiateNames rho q)
  | iff p q => iff (hlInstantiateNames rho p) (hlInstantiateNames rho q)
  | all x p => all x (hlInstantiateNames (hupd rho x none) p)
  | ex x p => ex x (hlInstantiateNames (hupd rho x none) p)

/-- Isabelle's `map_of (zip xs cs)`. -/
def hlMapOfZip : List HlName → List HlName → HlName → Option HlName
  | x :: xs, c :: cs => hupd (hlMapOfZip xs cs) x (some c)
  | _, _ => fun _ => none

theorem hlInstantiateNameTerm_cong {rho sigma : HlName → Option HlName} {t : HlTerm}
    (h : ∀ x ∈ hlVariablesInTerm t, rho x = sigma x) :
    hlInstantiateNameTerm rho t = hlInstantiateNameTerm sigma t := by
  cases t with
  | var x => simp only [hlInstantiateNameTerm, h x (by simp [hlVariablesInTerm])]
  | const => rfl

theorem hlInstantiateNames_cong (p : HlFormula) :
    ∀ {rho sigma : HlName → Option HlName}, (∀ x ∈ hlFreeVariables p, rho x = sigma x) →
      hlInstantiateNames rho p = hlInstantiateNames sigma p := by
  induction p with
  | pred P ts =>
      intro rho sigma h
      simp only [hlInstantiateNames, pred.injEq, true_and]
      apply List.map_congr_left; intro t ht
      exact hlInstantiateNameTerm_cong fun x hx => h x (by
        simp only [hlFreeVariables, List.mem_flatMap]; exact ⟨t, ht, hx⟩)
  | tv => intros; rfl
  | neg p ih => intro rho sigma h; simp only [hlInstantiateNames, ih h]
  | conj p q ihp ihq | disj p q ihp ihq | impl p q ihp ihq | iff p q ihp ihq =>
      intro rho sigma h
      simp only [hlFreeVariables, List.mem_append] at h
      simp only [hlInstantiateNames, ihp fun x hx => h x (.inl hx), ihq fun x hx => h x (.inr hx)]
  | all y p ih | ex y p ih =>
      intro rho sigma h
      simp only [hlInstantiateNames]
      congr 1
      apply ih; intro x hx
      simp only [hupd]; split
      · rfl
      · exact h x (by simp only [hlFreeVariables, List.mem_filter]; simp_all)

@[simp] theorem hlInstantiateNameTerm_empty (t : HlTerm) : hlInstantiateNameTerm (fun _ => none) t = t := by
  cases t <;> rfl

@[simp] theorem hlInstantiateNames_empty (p : HlFormula) : hlInstantiateNames (fun _ => none) p = p := by
  induction p with
  | pred P ts =>
      simp only [hlInstantiateNames, pred.injEq, true_and]
      exact (List.map_congr_left fun t _ => hlInstantiateNameTerm_empty t).trans (List.map_id _)
  | tv => rfl
  | neg p ih => simp only [hlInstantiateNames, ih]
  | conj p q ihp ihq | disj p q ihp ihq | impl p q ihp ihq | iff p q ihp ihq =>
      simp only [hlInstantiateNames, ihp, ihq]
  | all y p ih | ex y p ih =>
      have : hupd (fun _ : HlName => (none : Option HlName)) y none = fun _ => none := by
        funext z; simp [hupd]
      simp only [hlInstantiateNames, this, ih]

theorem hlInstantiateNames_unused {x : HlName} {p : HlFormula} (h : x ∉ hlFreeVariables p)
    (rho : HlName → Option HlName) (v : Option HlName) :
    hlInstantiateNames (hupd rho x v) p = hlInstantiateNames rho p :=
  hlInstantiateNames_cong p fun y hy => by
    simp only [hupd]; split
    · rename_i e; subst e; exact absurd hy h
    · rfl

theorem hlInstantiateNameTerm_after_substitute (rho : HlName → Option HlName) (x c : HlName) (t : HlTerm) :
    hlInstantiateNameTerm rho (hlSubstituteTerm x (const c) t) = hlInstantiateNameTerm (hupd rho x (some c)) t := by
  cases t with
  | var y => by_cases e : x = y <;> simp [hlSubstituteTerm, hlInstantiateNameTerm, hupd, e, eq_comm]
  | const => rfl

theorem hlInstantiateNames_after_substitute (x c : HlName) (p : HlFormula) :
    ∀ rho : HlName → Option HlName,
      hlInstantiateNames rho (hlSubstituteFree x (const c) p) = hlInstantiateNames (hupd rho x (some c)) p := by
  induction p with
  | pred P ts => intro rho; simp [hlSubstituteFree, hlInstantiateNames, hlInstantiateNameTerm_after_substitute]
  | tv => intro; rfl
  | neg p ih => intro rho; simp only [hlSubstituteFree, hlInstantiateNames, ih]
  | conj p q ihp ihq | disj p q ihp ihq | impl p q ihp ihq | iff p q ihp ihq =>
      intro rho; simp only [hlSubstituteFree, hlInstantiateNames, ihp, ihq]
  | all y p ih | ex y p ih =>
      intro rho
      simp only [hlSubstituteFree, hlInstantiateNames]
      by_cases e : x = y
      · subst e; simp only [ite_true, hupd_hupd_same]
      · simp only [e, ite_false, ih, hupd_comm _ (Ne.symm e)]

theorem hlInstantiateNameTerm_injective {rho sigma : HlName → Option HlName} {t : HlTerm} {x : HlName}
    (h : hlInstantiateNameTerm rho t = hlInstantiateNameTerm sigma t) (hx : x ∈ hlVariablesInTerm t) :
    rho x = sigma x := by
  cases t with
  | var y =>
      simp only [hlVariablesInTerm, List.mem_singleton] at hx; subst hx
      simp only [hlInstantiateNameTerm] at h
      cases h1 : rho x <;> cases h2 : sigma x <;> simp_all
  | const => simp [hlVariablesInTerm] at hx

theorem hlInstantiateNames_injective (p : HlFormula) :
    ∀ {rho sigma : HlName → Option HlName} {x : HlName},
      hlInstantiateNames rho p = hlInstantiateNames sigma p → x ∈ hlFreeVariables p → rho x = sigma x := by
  induction p with
  | pred P ts =>
      intro rho sigma x h hx
      simp only [hlInstantiateNames, pred.injEq, true_and, List.map_inj_left] at h
      simp only [hlFreeVariables, List.mem_flatMap] at hx
      obtain ⟨t, ht, hxt⟩ := hx
      exact hlInstantiateNameTerm_injective (h t ht) hxt
  | tv => intro _ _ _ _ hx; simp [hlFreeVariables] at hx
  | neg p ih => intro rho sigma x h hx; simp only [hlInstantiateNames, neg.injEq] at h; exact ih h hx
  | conj p q ihp ihq | disj p q ihp ihq | impl p q ihp ihq | iff p q ihp ihq =>
      intro rho sigma x h hx
      simp only [hlInstantiateNames, conj.injEq, disj.injEq, impl.injEq, iff.injEq] at h
      simp only [hlFreeVariables, List.mem_append] at hx
      rcases hx with hx | hx
      · exact ihp h.1 hx
      · exact ihq h.2 hx
  | all y p ih | ex y p ih =>
      intro rho sigma x h hx
      simp only [hlInstantiateNames, all.injEq, ex.injEq, true_and] at h
      simp only [hlFreeVariables, List.mem_filter, decide_eq_true_eq] at hx
      have := ih h hx.1
      simp only [hupd, hx.2, ite_false] at this
      exact this

/-! ## Successful witness lists are unique -/

theorem hlWitnessLists_instance :
    ∀ {xs : List HlName} {p q : HlFormula} {cs : List HlName}, cs ∈ hlWitnessLists xs p q →
      hlInstantiateNames (hlMapOfZip xs cs) p = q
  | [], p, q, cs, h => by
      simp only [hlWitnessLists] at h; split at h
      · rename_i e; subst e; simp at h; subst h; exact hlInstantiateNames_empty p
      · simp at h
  | x :: xs, p, q, cs, h => by
      simp only [hlWitnessLists] at h
      split at h
      · rename_i hx
        obtain ⟨ds, hds, rfl⟩ := List.mem_map.1 h
        simp only [hlMapOfZip]
        rw [hlInstantiateNames_unused hx]; exact hlWitnessLists_instance hds
      · obtain ⟨a, _, hm⟩ := List.mem_flatMap.1 h
        obtain ⟨ds, hds, rfl⟩ := List.mem_map.1 hm
        simp only [hlMapOfZip]
        rw [← hlInstantiateNames_after_substitute]; exact hlWitnessLists_instance hds

theorem hlWitnessLists_unique :
    ∀ {xs : List HlName} {p q : HlFormula} {cs ds : List HlName}, cs ∈ hlWitnessLists xs p q →
      ds ∈ hlWitnessLists xs p q → cs = ds
  | [], p, q, cs, ds, h1, h2 => by
      simp only [hlWitnessLists] at h1 h2; split at h1
      · simp at h1 h2; rw [h1, h2.2]
      · simp at h1
  | x :: xs, p, q, cs, ds, h1, h2 => by
      have i1 := hlWitnessLists_instance h1
      have i2 := hlWitnessLists_instance h2
      simp only [hlWitnessLists] at h1 h2
      split at h1
      · rename_i hx; rw [if_pos hx] at h2
        obtain ⟨as, has, rfl⟩ := List.mem_map.1 h1
        obtain ⟨bs, hbs, rfl⟩ := List.mem_map.1 h2
        rw [hlWitnessLists_unique has hbs]
      · rename_i hx; rw [if_neg hx] at h2
        obtain ⟨a, _, hm⟩ := List.mem_flatMap.1 h1
        obtain ⟨as, has, rfl⟩ := List.mem_map.1 hm
        obtain ⟨b, _, hm'⟩ := List.mem_flatMap.1 h2
        obtain ⟨bs, hbs, rfl⟩ := List.mem_map.1 hm'
        have ab := hlInstantiateNames_injective p (i1.trans i2.symm) (x := x) (Classical.not_not.1 hx)
        simp only [hlMapOfZip, hupd, ite_true, Option.some.injEq] at ab
        subst ab
        rw [hlWitnessLists_unique has hbs]

theorem hlInferWitnessConstsK_member {xs : List HlName} {p q : HlFormula} {k : Nat} {cs : List HlName}
    (h : cs ∈ hlWitnessLists (xs.take k) p q) : hlInferWitnessConstsK xs p k q = some cs := by
  have ne : hlWitnessLists (xs.take k) p q ≠ [] := List.ne_nil_of_mem h
  unfold hlInferWitnessConstsK
  simp only [ne, ite_false, Option.some.injEq]
  exact hlWitnessLists_unique (hl_getLast!_mem ne) h

theorem hlInferWitnessConstsK_rename {xs : List HlName} {p q : HlFormula} {k : Nat} {cs : List HlName}
    {old new : HlName} (inferred : hlInferWitnessConstsK xs p k q = some cs) (marker : old ≠ "")
    (fp : new ∉ hlConstantsInFormula p) (fq : new ∉ hlConstantsInFormula q) :
    hlInferWitnessConstsK xs (hlRenameFormula old new p) k (hlRenameFormula old new q) =
      some (cs.map (hlRenameName old new)) :=
  hlInferWitnessConstsK_member (hlWitnessLists_rename marker fp fq (hlInferWitnessConstsK_witness inferred))

end LF
