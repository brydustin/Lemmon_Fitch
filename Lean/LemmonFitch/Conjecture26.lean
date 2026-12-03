/-
Port of LF_Conjecture.thy: the corrected compact form of Conjecture 26, proved.

(L1) is `unfolding_terminates` (Unfold), (L2) and (L3) are `L2_L3` (WellFormed),
(L4) is `L4_derivation` (Check); Section 5.1 is `toDerivation_sound` (Faithful).
The construction proved here repairs existential elimination as well as
universal introduction.
-/
import LemmonFitch.Check

namespace LF
open Deriv

theorem labelsConsistent_fmAt {P : LemmonProof} {d : Deriv}
    (h : ∀ nf ∈ openAsms d, fmAt P nf.1 = some nf.2) : labelsConsistent d := by
  intro nf hnf mg hmg e
  have A := h nf hnf
  have B := h mg hmg
  rw [e, B] at A
  exact (Option.some.inj A).symm

/-- (L4) for the construction of Definition 21. -/
theorem L4 {d : Deriv} (ok : derivOK d = true) (lc : labelsConsistent d) :
    fitchCorrect (derivationToFitch d) := derivationToFitch_correct ok lc

/-- Conjecture 26 (corrected): every correct Lemmon proof unfolds to a derivation whose
Fitch image is correct and has the same conclusion. -/
theorem conjecture_26 {P : LemmonProof} (corr : lemmonCorrect P) (ne : P ≠ []) :
    ∃ d, toDerivation P = .inr d ∧ fitchCorrect (derivationToFitch d) ∧
      fitchConclusion (derivationToFitch d) = conclusion P := by
  obtain ⟨d, hd⟩ := unfolding_terminates corr ne
  obtain ⟨ok, c, -, fm⟩ := toDerivation_sound corr ne hd
  refine ⟨d, hd, L4 ok (labelsConsistent_fmAt fm), ?_⟩
  rw [derivationToFitch_conclusion, c]

/-- Section 7's totality, for the variant that checks the positional image first. -/
theorem translation_total {P : LemmonProof} (corr : lemmonCorrect P) (ne : P ≠ []) :
    ∃ r F, lemmonToFitchChecked P = .inr (r, F) ∧ fitchCorrect F ∧ fitchConclusion F = conclusion P := by
  obtain ⟨d, hd, ok, cc⟩ := conjecture_26 corr ne
  have vt : viaTree P = .inr (.viaTree, derivationToFitch d) := by simp [viaTree, hd]
  unfold lemmonToFitchChecked
  split
  · rename_i F hF
    split
    · rename_i hc; exact ⟨_, _, rfl, hc, lemmonToFitchDirect_conclusion hF⟩
    · exact ⟨_, _, vt, ok, cc⟩
  · exact ⟨_, _, vt, ok, cc⟩

/-! ## Conjecture 26 for the two turnstiles -/

/-- The undischarged leaves of the unfolded derivation carry exactly the formulas of the
source's dependency set. -/
theorem openFms_openPremises {P : LemmonProof} {d : Deriv} (corr : lemmonCorrect P) (ne : P ≠ [])
    (refs : ∀ x, x ∈ (openAsms d).map Prod.fst ↔ x ∈ (P.getLast ne).references)
    (fms : ∀ nf ∈ openAsms d, fmAt P nf.1 = some nf.2) (f : Fm) :
    f ∈ openFms d ↔ f ∈ openPremises P := by
  have nd : (P.map PLine.lineNumber).Nodup := corr.1.imp Nat.ne_of_lt
  have op : openPremises P = depFms P (P.getLast ne).references := by
    simp [openPremises, List.getLast?_eq_some_getLast ne]
  rw [op]
  simp only [openFms, depFms, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨nf, hnf, rfl⟩
    obtain ⟨l, hl⟩ := Option.map_eq_some_iff.1 (fms nf hnf)
    obtain ⟨⟨ln, lm⟩, lf⟩ := And.intro (lookupLine_some hl.1) hl.2
    refine ⟨l, ⟨lm, ?_⟩, lf⟩
    rw [ln]; exact (refs nf.1).1 (List.mem_map_of_mem hnf)
  · rintro ⟨l, ⟨lm, lr⟩, rfl⟩
    obtain ⟨nf, hnf, e⟩ := List.mem_map.1 ((refs _).2 lr)
    refine ⟨nf, hnf, ?_⟩
    have := fms nf hnf
    rw [e, fmAt, lookupLine_mem nd lm] at this
    exact (Option.some.inj this).symm

/-- Section 5.1 in sequent form. -/
theorem unfolding_sequent {P : LemmonProof} {ψ : Fm} (corr : lemmonCorrect P) (ne : P ≠ [])
    (c : conclusion P = some ψ) :
    ∃ d, toDerivation P = .inr d ∧ derivOf d (openPremises P) ψ := by
  obtain ⟨d, hd⟩ := unfolding_terminates corr ne
  obtain ⟨ok, c', refs, fm⟩ := toDerivation_sound corr ne hd
  rw [c] at c'
  exact ⟨d, hd, ok, openFms_openPremises corr ne refs fm, (Option.some.inj c').symm⟩

/-- Conjecture 26 as the containment of one turnstile in the other.  The witness is the image
of the very Lemmon proof one started from, and rests on the same assumptions. -/
theorem conjecture_26_sequent {Γ : List Fm} {ψ : Fm} (h : Γ ⊢L ψ) : Γ ⊢F ψ := by
  obtain ⟨P, corr, ne, pre, c⟩ := h
  obtain ⟨d, hd, ok, cc⟩ := conjecture_26 corr ne
  obtain ⟨-, -, refs, fm⟩ := toDerivation_sound corr ne hd
  refine ⟨derivationToFitch d, ok, fun q => ?_, by rw [cc, c]⟩
  rw [derivationToFitch_premises, openFms_openPremises corr ne refs fm, pre]

end LF
