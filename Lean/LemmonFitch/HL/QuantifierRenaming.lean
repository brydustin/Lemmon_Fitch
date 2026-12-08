/-
Port of LF_HLW_Quantifier_Renaming.thy: the four quantifier side conditions survive fresh renaming.
-/
import LemmonFitch.HL.Derivation
import LemmonFitch.HL.Witnesses

namespace LF
open HlFormula HlTerm

theorem hlCollectForalls_constants (p : HlFormula) :
    hlConstantsInFormula (hlCollectForalls p).2 = hlConstantsInFormula p := by
  induction p <;> simp_all [hlCollectForalls, hlConstantsInFormula]

theorem hlCollectExists_constants (p : HlFormula) :
    hlConstantsInFormula (hlCollectExists p).2 = hlConstantsInFormula p := by
  induction p <;> simp_all [hlCollectExists, hlConstantsInFormula]

@[simp] theorem hlPrefixExists_constants (xs : List HlName) (p : HlFormula) :
    hlConstantsInFormula (hlPrefixExists xs p) = hlConstantsInFormula p := by
  induction xs <;> simp_all [hlPrefixExists, hlConstantsInFormula]

@[simp] theorem hlPrefixForalls_constants (xs : List HlName) (p : HlFormula) :
    hlConstantsInFormula (hlPrefixForalls xs p) = hlConstantsInFormula p := by
  induction xs <;> simp_all [hlPrefixForalls, hlConstantsInFormula]

theorem hlConstantsInScope_rename (old new : HlName) (G : List HlFormula) :
    hlConstantsInScope (G.map (hlRenameFormula old new)) = (hlConstantsInScope G).map (hlRenameName old new) := by
  simp [hlConstantsInScope, List.flatMap_map, hlRenameFormula_constants, List.map_flatMap]

theorem hlRenameName_fresh {old new c : HlName} {S : List HlName} (hc : c ∉ S) (hcn : c ≠ new) (hn : new ∉ S) :
    hlRenameName old new c ∉ S.map (hlRenameName old new) := by
  intro h
  obtain ⟨s, hs, e⟩ := List.mem_map.1 h
  unfold hlRenameName at e
  by_cases h1 : s = old <;> by_cases h2 : c = old <;> simp only [h1, h2, ite_true, ite_false] at e
  all_goals first
    | exact hc (h2 ▸ h1 ▸ hs)
    | exact hcn e.symm
    | exact hn (e ▸ hs)
    | exact hc (e ▸ hs)
    | (subst h1; exact hc (h2 ▸ hs))
    | simp_all

theorem hlRenameName_marker {old new c : HlName} (ho : old ≠ "") (hn : new ≠ "") :
    hlRenameName old new c = "" ↔ c = "" := by
  unfold hlRenameName; by_cases h : c = old
  · subst h; simp only [ite_true]; exact ⟨fun e => absurd e hn, fun e => absurd e ho⟩
  · simp only [h, ite_false]

theorem hlRenameWitnessPairs {old new : HlName} (ho : old ≠ "") (hn : new ≠ "") :
    ∀ (xs cs : List HlName),
      ((xs.zip (cs.map (hlRenameName old new))).filter fun xc => xc.2 ≠ "") =
        ((xs.zip cs).filter fun xc => xc.2 ≠ "").map fun xc => (xc.1, hlRenameName old new xc.2)
  | [], _ => rfl
  | _ :: _, [] => rfl
  | x :: xs, c :: cs => by
      have ih := hlRenameWitnessPairs ho hn xs cs
      by_cases hc : c = ""
      · simp [hc, hlRenameName_marker ho hn]; simpa using ih
      · have : hlRenameName old new c ≠ "" := fun e => hc ((hlRenameName_marker ho hn).1 e)
        simp [hc, this]; simpa using ih

theorem hlWitnessPairs_fresh {xs ys : List HlName} {p q : HlFormula} {k : Nat} {cs : List HlName} {new : HlName}
    (h : hlInferWitnessConstsK xs p k q = some cs) (fq : new ∉ hlConstantsInFormula q) (hn : new ≠ "") :
    ∀ xc ∈ (ys.zip cs).filter (fun xc => xc.2 ≠ ""), xc.2 ≠ new := by
  intro xc hxc e
  have hc := List.of_mem_zip (List.mem_filter.1 hxc).1
  rcases hlWitnessLists_constants (hlInferWitnessConstsK_witness h) xc.2 hc.2 with h1 | h1
  · exact hn (e ▸ h1)
  · exact fq (e ▸ h1)

theorem hlForallElimStep_rename {p q : HlFormula} {old new : HlName} (step : hlForallElimStep p q = true)
    (marker : old ≠ "") (fp : new ∉ hlConstantsInFormula p) (fq : new ∉ hlConstantsInFormula q) :
    hlForallElimStep (hlRenameFormula old new p) (hlRenameFormula old new q) = true := by
  unfold hlForallElimStep at step ⊢
  simp only [hlRenameFormula_collect_foralls] at step ⊢
  split at step
  · obtain ⟨cs, hcs⟩ := Option.isSome_iff_exists.1 step
    rw [hlInferWitnessConstsK_rename hcs marker (by rwa [hlCollectForalls_constants])
      (by rwa [hlCollectForalls_constants])]
    rfl
  · cases step

theorem hlExistsIntroStep_rename {p q : HlFormula} {old new : HlName} (step : hlExistsIntroStep p q = true)
    (marker : old ≠ "") (fp : new ∉ hlConstantsInFormula p) (fq : new ∉ hlConstantsInFormula q) :
    hlExistsIntroStep (hlRenameFormula old new p) (hlRenameFormula old new q) = true := by
  unfold hlExistsIntroStep at step ⊢
  simp only [hlRenameFormula_collect_exists, Bool.and_eq_true, List.any_eq_true] at step ⊢
  obtain ⟨ne, k, hk, inf⟩ := step
  refine ⟨ne, k, hk, ?_⟩
  obtain ⟨cs, hcs⟩ := Option.isSome_iff_exists.1 inf
  rw [← hlRenameFormula_prefix_exists, hlInferWitnessConstsK_rename hcs marker
    (by rw [hlPrefixExists_constants, hlCollectExists_constants]; exact fq) fp]
  rfl

theorem hlForallAttempt_rename {p core : HlFormula} {G : List HlFormula} {xs : List HlName} {t : Nat}
    {old new : HlName} (h : hlForallAttempt (hlConstantsInScope G) p xs core t = true)
    (ho : old ≠ "") (hn : new ≠ "") (fp : new ∉ hlConstantsInFormula p)
    (fcore : new ∉ hlConstantsInFormula core) (fG : new ∉ hlConstantsInScope G) :
    hlForallAttempt (hlConstantsInScope (G.map (hlRenameFormula old new))) (hlRenameFormula old new p) xs
      (hlRenameFormula old new core) t = true := by
  unfold hlForallAttempt at h ⊢
  dsimp only at h ⊢
  rw [← hlRenameFormula_prefix_foralls]
  split at h
  · rename_i cs hcs
    have ftail : new ∉ hlConstantsInFormula (hlPrefixForalls (xs.drop t) core) := by
      rwa [hlPrefixForalls_constants]
    rw [hlInferWitnessConstsK_rename hcs ho ftail fp]
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h ⊢
    have pf := hlWitnessPairs_fresh (ys := xs) hcs fp hn
    rw [hlRenameWitnessPairs ho hn, hlRenameFormula_abstract_many fp pf, h.1]
    refine ⟨rfl, ?_⟩
    intro xc hxc
    obtain ⟨yc, hyc, rfl⟩ := List.mem_map.1 hxc
    rw [hlConstantsInScope_rename]
    exact hlRenameName_fresh (h.2 yc hyc) (pf yc hyc) fG
  · cases h

theorem hlForallIntroStep_rename {p q : HlFormula} {G : List HlFormula} {old new : HlName}
    (step : hlForallIntroStep p q G = true) (ho : old ≠ "") (hn : new ≠ "")
    (fp : new ∉ hlConstantsInFormula p) (fq : new ∉ hlConstantsInFormula q) (fG : new ∉ hlConstantsInScope G) :
    hlForallIntroStep (hlRenameFormula old new p) (hlRenameFormula old new q) (G.map (hlRenameFormula old new))
      = true := by
  unfold hlForallIntroStep at step ⊢
  simp only [hlRenameFormula_collect_foralls, Bool.and_eq_true, List.any_eq_true] at step ⊢
  obtain ⟨ne, t, ht, ha⟩ := step
  exact ⟨ne, t, ht, hlForallAttempt_rename ha ho hn fp (by rwa [hlCollectForalls_constants]) fG⟩

theorem hlExistsElimStep_rename {p a q : HlFormula} {G : List HlFormula} {old new : HlName}
    (step : hlExistsElimStep p a q G = true) (ho : old ≠ "") (hn : new ≠ "")
    (fp : new ∉ hlConstantsInFormula p) (fa : new ∉ hlConstantsInFormula a)
    (fq : new ∉ hlConstantsInFormula q) (fG : new ∉ hlConstantsInScope G) :
    hlExistsElimStep (hlRenameFormula old new p) (hlRenameFormula old new a) (hlRenameFormula old new q)
      (G.map (hlRenameFormula old new)) = true := by
  unfold hlExistsElimStep at step ⊢
  simp only [hlRenameFormula_collect_exists, Bool.and_eq_true] at step ⊢
  obtain ⟨ne, rest⟩ := step
  refine ⟨ne, ?_⟩
  split at rest
  · rename_i k hk
    split at rest
    · rename_i cs hcs
      have fcore : new ∉ hlConstantsInFormula (hlPrefixExists (hlCollectExists a).1 (hlCollectExists p).2) := by
        rw [hlPrefixExists_constants, hlCollectExists_constants]; exact fp
      rw [← hlRenameFormula_prefix_exists, hlInferWitnessConstsK_rename hcs ho fcore fa]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at rest ⊢
      have pf := hlWitnessPairs_fresh (ys := (hlCollectExists p).1.take k) hcs fa hn
      rw [hlRenameWitnessPairs ho hn, hlRenameFormula_abstract_many fa pf, rest.1]
      refine ⟨rfl, ?_⟩
      intro xc hxc
      obtain ⟨yc, hyc, rfl⟩ := List.mem_map.1 hxc
      rw [hlConstantsInScope_rename, hlRenameFormula_constants]
      exact ⟨hlRenameName_fresh (rest.2 yc hyc).1 (pf yc hyc) fq,
        hlRenameName_fresh (rest.2 yc hyc).2 (pf yc hyc) fG⟩
    · cases rest
  · cases rest

end LF
