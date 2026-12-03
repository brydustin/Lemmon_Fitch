/-
Port of LF_Faithful.thy: unfolding a correct Lemmon proof yields a correct
derivation, whose conclusion is the proof's and whose open assumptions are,
label for label, the dependency set of the last line (Section 5.1).
-/
import LemmonFitch.Unfold

namespace LF

open Deriv

/-! ## What the checker establishes, read off the whole proof -/

theorem fmAt_prefix {E F : LemmonProof} {m : Nat} (h : (lookupLine E m).isSome) :
    fmAt (E ++ F) m = fmAt E m := by
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 h
  simp [fmAt, hl, lookupLine_append_of_some hl]

theorem justAt_prefix {E F : LemmonProof} {m : Nat} (h : (lookupLine E m).isSome) :
    justAt (E ++ F) m = justAt E m := by
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 h
  simp [justAt, hl, lookupLine_append_of_some hl]

theorem depsAt_prefix {E F : LemmonProof} {m : Nat} (h : (lookupLine E m).isSome) :
    depsAt (E ++ F) m = depsAt E m := by
  obtain ⟨l, hl⟩ := Option.isSome_iff_exists.1 h
  simp [depsAt, hl, lookupLine_append_of_some hl]

theorem isAssumptionLine_prefix {E F : LemmonProof} {m : Nat} (h : (lookupLine E m).isSome) :
    isAssumptionLine (E ++ F) m = isAssumptionLine E m := by
  simp [isAssumptionLine, justAt_prefix h]

theorem depsOf_cong {look look' : Nat → NSet} {j : Just} {self : Nat}
    (h : ∀ m ∈ j.citedLines, look m = look' m) : depsOf look j self = depsOf look' j self := by
  cases j <;> simp_all [depsOf, Just.citedLines]

/-- A rule check inspects the proof only at the lines it cites. -/
theorem ruleOK_prefix {E F : LemmonProof} {φ : Fm} {As : List Fm} {j : Just}
    (h : ∀ m ∈ j.citedLines, (lookupLine E m).isSome) :
    ruleOK (E ++ F) φ As j = ruleOK E φ As j := by
  cases j <;> simp_all [ruleOK, Just.citedLines, fmAt_prefix, isAssumptionLine_prefix]

theorem depsOf_sub {look : Nat → NSet} {S : List Nat} {j : Just} {self : Nat}
    (hl : ∀ m, ∀ x ∈ look m, x ∈ S) (hs : self ∈ S) : ∀ x ∈ depsOf look j self, x ∈ S := by
  intro x hx
  cases j <;> simp only [depsOf, NSet.mem_union, NSet.mem_erase, NSet.mem_single, NSet.mem_sUnion,
    List.mem_map, NSet.not_mem_empty] at hx <;> grind

/-- Only universal introduction and existential elimination read the assumption list. -/
def usesAsms (j : Just) : Prop := (∃ i, j = .forallIntro i) ∨ ∃ m a c, j = .existsElim m a c

theorem depsOf_usesAsms_sub {look : Nat → NSet} {S : List Nat} {j : Just} {self : Nat}
    (hl : ∀ m, ∀ x ∈ look m, x ∈ S) (hu : usesAsms j) : ∀ x ∈ depsOf look j self, x ∈ S := by
  intro x hx
  rcases hu with ⟨i, rfl⟩ | ⟨m, a, c, rfl⟩
  · simp [depsOf, Just.citedLines] at hx; exact hl _ _ hx
  · simp only [depsOf, NSet.mem_union, NSet.mem_erase] at hx
    rcases hx with hx | hx
    · exact hl _ _ hx
    · exact hl _ _ hx.1

theorem ruleOK_notUsesAsms {E : LemmonProof} {φ : Fm} {As Bs : List Fm} {j : Just}
    (hu : ¬ usesAsms j) (h : ruleOK E φ As j = true) : ruleOK E φ Bs j = true := by
  rw [ruleOK_indep (Bs := As)]
  · exact h
  · intro i e; exact hu (.inl ⟨i, e⟩)
  · intro m a c e; exact hu (.inr ⟨m, a, c, e⟩)

/-- The facts a correct proof establishes at a line, stated against the whole proof. -/
def lineFacts (Q : LemmonProof) (l : PLine) : Prop :=
  (∀ m ∈ l.justification.citedLines, m < l.lineNumber ∧ (lookupLine Q m).isSome) ∧
  l.references = depsOf (depsAt Q) l.justification l.lineNumber ∧
  (∀ x ∈ l.references, x ∈ Q.map PLine.lineNumber) ∧
  ruleOK Q l.formula (depFms Q l.references) l.justification = true

theorem depFms_append_notin {E F : LemmonProof} {G : NSet} (h : ∀ l ∈ F, l.lineNumber ∉ G) :
    depFms (E ++ F) G = depFms E G := by
  have : F.filter (fun l => decide (l.lineNumber ∈ G)) = [] :=
    List.filter_eq_nil_iff.2 (fun l hl => by simpa using h l hl)
  simp only [depFms, List.filter_append, this, List.append_nil]

theorem depsAt_sub {E : LemmonProof} (h : ∀ l ∈ E, ∀ x ∈ l.references, x ∈ E.map PLine.lineNumber)
    (m : Nat) : ∀ x ∈ depsAt E m, x ∈ E.map PLine.lineNumber := by
  intro x hx
  unfold depsAt at hx
  split at hx
  · simp at hx
  · rename_i l hl; exact h l (lookupLine_some hl).2 x hx

theorem checkFrom_lineFacts :
    ∀ {E P : LemmonProof}, ((E ++ P).map PLine.lineNumber).Pairwise (· < ·) →
      checkFromGen depSrc E P = true →
      (∀ l ∈ E, ∀ x ∈ l.references, x ∈ E.map PLine.lineNumber) →
      ∀ l ∈ P, lineFacts (E ++ P) l
  | _, [], _, _, _ => by simp
  | E, l :: ls, srt, h, hE => by
      simp only [checkFromGen, Bool.and_eq_true] at h
      obtain ⟨lo, rest⟩ := h
      simp only [lineOKGen, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, depSrc] at lo
      obtain ⟨⟨refs, cited⟩, rok⟩ := lo
      rw [← refs] at rok
      have before : ∀ y ∈ E, ∀ x ∈ l :: ls, y.lineNumber < x.lineNumber := by
        intro y hy x hx
        rw [List.map_append, List.pairwise_append] at srt
        exact srt.2.2 _ (List.mem_map_of_mem hy) _ (List.mem_map_of_mem hx)
      have below : ∀ x ∈ E, x.lineNumber < l.lineNumber := fun x hx => before x hx l (by simp)
      have subE := depsAt_sub hE
      have S : ∀ x ∈ l.references, x ∈ (E ++ [l]).map PLine.lineNumber := by
        rw [refs]
        exact depsOf_sub (fun m x hx => by simpa using Or.inl (subE m x hx)) (by simp)
      have F1 : lineFacts (E ++ l :: ls) l := by
        refine ⟨fun m hm => ?_, ?_, ?_, ?_⟩
        · obtain ⟨l'', hl''⟩ := Option.isSome_iff_exists.1 (cited m hm)
          obtain ⟨e1, e2⟩ := lookupLine_some hl''
          refine ⟨e1 ▸ below _ e2, ?_⟩
          rw [lookupLine_append_of_some hl'']; rfl
        · rw [refs]; exact depsOf_cong (fun m hm => (depsAt_prefix (cited m hm)).symm)
        · intro x hx
          have := S x hx
          simp only [List.map_append, List.mem_append, List.map_cons, List.mem_cons] at this ⊢
          rcases this with h | h
          · exact .inl h
          · simp at h; exact .inr (.inl h)
        · rw [ruleOK_prefix cited]
          by_cases hu : usesAsms l.justification
          · have sub : ∀ x ∈ l.references, x ∈ E.map PLine.lineNumber := by
              rw [refs]; exact depsOf_usesAsms_sub subE hu
            have nin : ∀ x ∈ l :: ls, x.lineNumber ∉ l.references := by
              intro x hx hin
              obtain ⟨y, hy, e⟩ := List.mem_map.1 (sub _ hin)
              have := before y hy x hx; omega
            rw [depFms_append_notin nin]; exact rok
          · exact ruleOK_notUsesAsms hu rok
      have s' : (((E ++ [l]) ++ ls).map PLine.lineNumber).Pairwise (· < ·) := by simpa using srt
      have e' : ∀ x ∈ E ++ [l], ∀ y ∈ x.references, y ∈ (E ++ [l]).map PLine.lineNumber := by
        intro x hx y hy
        rcases List.mem_append.1 hx with hx | hx
        · have := hE x hx y hy; simp only [List.map_append, List.mem_append]; exact .inl this
        · simp at hx; subst hx; exact S y hy
      have IH := checkFrom_lineFacts s' rest e'
      intro l' hl'
      rcases List.mem_cons.1 hl' with rfl | hl'
      · exact F1
      · simpa using IH l' hl'

theorem lemmonCorrect_lineFacts {P : LemmonProof} {l : PLine} (corr : lemmonCorrect P) (hl : l ∈ P) :
    lineFacts P l := by
  have := checkFrom_lineFacts (E := []) (by simpa using corr.1) corr.2 (by simp) l hl
  simpa using this

/-! ## Unfolding is faithful -/

/-- The invariant: the derivation proves the line's formula, is correct, its open
assumptions carry exactly the labels of the line's dependency set, and each label
carries the formula the source wrote there. -/
def unfoldInv (P : LemmonProof) (n : Nat) (d : Deriv) : Prop :=
  fmAt P n = some d.form ∧ derivOK d = true ∧
  (∀ x, x ∈ (openAsms d).map Prod.fst ↔ x ∈ depsAt P n) ∧
  ∀ nf ∈ openAsms d, fmAt P nf.1 = some nf.2

theorem mem_map_fst_dropLabel {k x : Nat} {Γ : List (Nat × Fm)} :
    x ∈ (dropLabel k Γ).map Prod.fst ↔ x ∈ Γ.map Prod.fst ∧ x ≠ k := by
  simp only [dropLabel, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨nf, ⟨h1, h2⟩, rfl⟩; exact ⟨⟨nf, h1, rfl⟩, h2⟩
  · rintro ⟨⟨nf, h1, rfl⟩, h2⟩; exact ⟨nf, ⟨h1, h2⟩, rfl⟩

theorem depFms_mem {P : LemmonProof} {m : Nat} {f : Fm} {G : NSet} (h : fmAt P m = some f)
    (hm : m ∈ G) : f ∈ depFms P G := by
  simp only [fmAt, Option.map_eq_some_iff] at h
  obtain ⟨l, hl, rfl⟩ := h
  obtain ⟨e1, e2⟩ := lookupLine_some hl
  simp only [depFms, List.mem_map, List.mem_filter, decide_eq_true_eq]
  exact ⟨l, ⟨e2, e1 ▸ hm⟩, rfl⟩

theorem dischargeOK_fmAt {P : LemmonProof} {e : Deriv} {a : Nat} {fa : Fm}
    (h : ∀ nf ∈ openAsms e, fmAt P nf.1 = some nf.2) (ha : fmAt P a = some fa) :
    dischargeOK a fa e = true := by
  simp only [dischargeOK, List.all_eq_true, decide_eq_true_eq]
  intro nf hnf e'
  have := h nf hnf; rw [e', ha] at this; exact (Option.some.inj this).symm

theorem unfoldD_sound {P : LemmonProof} (corr : lemmonCorrect P) :
    ∀ k n d, unfoldD k P n = some d → unfoldInv P n d
  | 0, n, d, u => by simp [unfoldD] at u
  | k + 1, n, d, u => by
    simp only [unfoldD, Option.bind_eq_some_iff] at u
    obtain ⟨l, hl, u⟩ := u
    obtain ⟨ln, lp⟩ := lookupLine_some hl
    subst ln
    have fmn : fmAt P l.lineNumber = some l.formula := by simp [fmAt, hl]
    have dn : depsAt P l.lineNumber = l.references := by simp [depsAt, hl]
    obtain ⟨-, Fref, -, Frok⟩ := lemmonCorrect_lineFacts corr lp
    have IH : ∀ m e, unfoldD k P m = some e → unfoldInv P m e := unfoldD_sound corr k
    unfold unfoldInv; rw [dn, Fref]
    unfold mkNode at u
    cases hj : l.justification with
    | assumption =>
        simp only [hj] at u Frok Fref
        simp only [Option.some.injEq] at u; subst u
        split <;> refine ⟨by rw [fmn]; rfl, rfl, by simp [openAsms, depsOf], by simp [openAsms, fmn]⟩
    | eqIntro =>
        simp only [hj, Option.some.injEq] at u Frok Fref; subst u
        refine ⟨by rw [fmn]; rfl, ?_, by simp [openAsms, depsOf], by simp [openAsms]⟩
        simp only [ruleOK] at Frok; simp only [derivOK]
        split at Frok <;> simp_all
    | forallIntro i =>
        simp only [hj] at Frok Fref; simp [hj, Option.bind_eq_some_iff] at u
        obtain ⟨e0, s0, rfl⟩ := u
        obtain ⟨f0, ok0, as0, fm0⟩ := IH _ _ s0
        have sub : ∀ q ∈ openFms e0, q ∈ depFms P l.references := by
          intro q hq
          simp only [openFms, List.mem_map] at hq
          obtain ⟨nf, hnf, rfl⟩ := hq
          refine depFms_mem (fm0 nf hnf) ?_
          rw [Fref]; simp only [depsOf, Just.citedLines, List.map_cons, List.map_nil, NSet.mem_sUnion,
            List.mem_singleton, exists_eq_left]
          exact (as0 nf.1).1 (List.mem_map_of_mem hnf)
        refine ⟨by rw [fmn]; rfl, ?_, ?_, ?_⟩
        · simp only [ruleOK, f0] at Frok
          simp only [derivOK, ok0, Bool.true_and]
          generalize l.formula = φ at Frok ⊢
          cases φ with
          | uni x p => exact genOK_antitone sub Frok
          | _ => simp at Frok
        · intro x; simp [openAsms, depsOf, Just.citedLines, as0]
        · intro nf hnf; simp only [openAsms] at hnf; exact fm0 nf hnf
    | dn i =>
        simp only [hj] at Frok Fref; simp [hj, Option.bind_eq_some_iff] at u
        obtain ⟨e0, s0, rfl⟩ := u
        obtain ⟨f0, ok0, as0, fm0⟩ := IH _ _ s0
        refine ⟨by rw [fmn]; rfl, ?_, ?_, ?_⟩
        · simp only [ruleOK] at Frok; simp only [derivOK]; simp_all <;> (try split at Frok) <;> simp_all
        · intro x; simp [openAsms, depsOf, Just.citedLines, mem_map_fst_dropLabel, as0]
        · intro nf hnf; simp only [openAsms, dropLabel, List.mem_append, List.mem_filter] at hnf; grind
    | andElimL i =>
        simp only [hj] at Frok Fref; simp [hj, Option.bind_eq_some_iff] at u
        obtain ⟨e0, s0, rfl⟩ := u
        obtain ⟨f0, ok0, as0, fm0⟩ := IH _ _ s0
        refine ⟨by rw [fmn]; rfl, ?_, ?_, ?_⟩
        · simp only [ruleOK] at Frok; simp only [derivOK]; simp_all <;> (try split at Frok) <;> simp_all
        · intro x; simp [openAsms, depsOf, Just.citedLines, mem_map_fst_dropLabel, as0]
        · intro nf hnf; simp only [openAsms, dropLabel, List.mem_append, List.mem_filter] at hnf; grind
    | andElimR i =>
        simp only [hj] at Frok Fref; simp [hj, Option.bind_eq_some_iff] at u
        obtain ⟨e0, s0, rfl⟩ := u
        obtain ⟨f0, ok0, as0, fm0⟩ := IH _ _ s0
        refine ⟨by rw [fmn]; rfl, ?_, ?_, ?_⟩
        · simp only [ruleOK] at Frok; simp only [derivOK]; simp_all <;> (try split at Frok) <;> simp_all
        · intro x; simp [openAsms, depsOf, Just.citedLines, mem_map_fst_dropLabel, as0]
        · intro nf hnf; simp only [openAsms, dropLabel, List.mem_append, List.mem_filter] at hnf; grind
    | orIntroL i =>
        simp only [hj] at Frok Fref; simp [hj, Option.bind_eq_some_iff] at u
        obtain ⟨e0, s0, rfl⟩ := u
        obtain ⟨f0, ok0, as0, fm0⟩ := IH _ _ s0
        refine ⟨by rw [fmn]; rfl, ?_, ?_, ?_⟩
        · simp only [ruleOK] at Frok; simp only [derivOK]; simp_all <;> (try split at Frok) <;> simp_all
        · intro x; simp [openAsms, depsOf, Just.citedLines, mem_map_fst_dropLabel, as0]
        · intro nf hnf; simp only [openAsms, dropLabel, List.mem_append, List.mem_filter] at hnf; grind
    | orIntroR i =>
        simp only [hj] at Frok Fref; simp [hj, Option.bind_eq_some_iff] at u
        obtain ⟨e0, s0, rfl⟩ := u
        obtain ⟨f0, ok0, as0, fm0⟩ := IH _ _ s0
        refine ⟨by rw [fmn]; rfl, ?_, ?_, ?_⟩
        · simp only [ruleOK] at Frok; simp only [derivOK]; simp_all <;> (try split at Frok) <;> simp_all
        · intro x; simp [openAsms, depsOf, Just.citedLines, mem_map_fst_dropLabel, as0]
        · intro nf hnf; simp only [openAsms, dropLabel, List.mem_append, List.mem_filter] at hnf; grind
    | iffElimL i =>
        simp only [hj] at Frok Fref; simp [hj, Option.bind_eq_some_iff] at u
        obtain ⟨e0, s0, rfl⟩ := u
        obtain ⟨f0, ok0, as0, fm0⟩ := IH _ _ s0
        refine ⟨by rw [fmn]; rfl, ?_, ?_, ?_⟩
        · simp only [ruleOK] at Frok; simp only [derivOK]; simp_all <;> (try split at Frok) <;> simp_all
        · intro x; simp [openAsms, depsOf, Just.citedLines, mem_map_fst_dropLabel, as0]
        · intro nf hnf; simp only [openAsms, dropLabel, List.mem_append, List.mem_filter] at hnf; grind
    | iffElimR i =>
        simp only [hj] at Frok Fref; simp [hj, Option.bind_eq_some_iff] at u
        obtain ⟨e0, s0, rfl⟩ := u
        obtain ⟨f0, ok0, as0, fm0⟩ := IH _ _ s0
        refine ⟨by rw [fmn]; rfl, ?_, ?_, ?_⟩
        · simp only [ruleOK] at Frok; simp only [derivOK]; simp_all <;> (try split at Frok) <;> simp_all
        · intro x; simp [openAsms, depsOf, Just.citedLines, mem_map_fst_dropLabel, as0]
        · intro nf hnf; simp only [openAsms, dropLabel, List.mem_append, List.mem_filter] at hnf; grind
    | forallElim i =>
        simp only [hj] at Frok Fref; simp [hj, Option.bind_eq_some_iff] at u
        obtain ⟨e0, s0, rfl⟩ := u
        obtain ⟨f0, ok0, as0, fm0⟩ := IH _ _ s0
        refine ⟨by rw [fmn]; rfl, ?_, ?_, ?_⟩
        · simp only [ruleOK] at Frok; simp only [derivOK]; simp_all <;> (try split at Frok) <;> simp_all
        · intro x; simp [openAsms, depsOf, Just.citedLines, mem_map_fst_dropLabel, as0]
        · intro nf hnf; simp only [openAsms, dropLabel, List.mem_append, List.mem_filter] at hnf; grind
    | existsIntro i =>
        simp only [hj] at Frok Fref; simp [hj, Option.bind_eq_some_iff] at u
        obtain ⟨e0, s0, rfl⟩ := u
        obtain ⟨f0, ok0, as0, fm0⟩ := IH _ _ s0
        refine ⟨by rw [fmn]; rfl, ?_, ?_, ?_⟩
        · simp only [ruleOK] at Frok; simp only [derivOK]; simp_all <;> (try split at Frok) <;> simp_all
        · intro x; simp [openAsms, depsOf, Just.citedLines, mem_map_fst_dropLabel, as0]
        · intro nf hnf; simp only [openAsms, dropLabel, List.mem_append, List.mem_filter] at hnf; grind
    | reit i =>
        simp only [hj] at Frok Fref; simp [hj, Option.bind_eq_some_iff] at u
        obtain ⟨e0, s0, rfl⟩ := u
        obtain ⟨f0, ok0, as0, fm0⟩ := IH _ _ s0
        refine ⟨by rw [fmn]; rfl, ?_, ?_, ?_⟩
        · simp only [ruleOK] at Frok; simp only [derivOK]; simp_all <;> (try split at Frok) <;> simp_all
        · intro x; simp [openAsms, depsOf, Just.citedLines, mem_map_fst_dropLabel, as0]
        · intro nf hnf; simp only [openAsms, dropLabel, List.mem_append, List.mem_filter] at hnf; grind
    | mp i j =>
        simp only [hj] at Frok Fref; simp [hj, Option.bind_eq_some_iff] at u
        obtain ⟨e0, s0, e1, s1, rfl⟩ := u
        obtain ⟨f0, ok0, as0, fm0⟩ := IH _ _ s0
        obtain ⟨f1, ok1, as1, fm1⟩ := IH _ _ s1
        refine ⟨by rw [fmn]; rfl, ?_, ?_, ?_⟩
        · simp only [ruleOK] at Frok; simp only [derivOK]; simp_all <;> (try split at Frok) <;> simp_all
        · intro x; simp [openAsms, depsOf, Just.citedLines, mem_map_fst_dropLabel, as0, as1]
        · intro nf hnf; simp only [openAsms, dropLabel, List.mem_append, List.mem_filter] at hnf; grind
    | botI i j =>
        simp only [hj] at Frok Fref; simp [hj, Option.bind_eq_some_iff] at u
        obtain ⟨e0, s0, e1, s1, rfl⟩ := u
        obtain ⟨f0, ok0, as0, fm0⟩ := IH _ _ s0
        obtain ⟨f1, ok1, as1, fm1⟩ := IH _ _ s1
        refine ⟨by rw [fmn]; rfl, ?_, ?_, ?_⟩
        · simp only [ruleOK] at Frok; simp only [derivOK]; simp_all <;> (try split at Frok) <;> simp_all
        · intro x; simp [openAsms, depsOf, Just.citedLines, mem_map_fst_dropLabel, as0, as1]
        · intro nf hnf; simp only [openAsms, dropLabel, List.mem_append, List.mem_filter] at hnf; grind
    | andIntro i j =>
        simp only [hj] at Frok Fref; simp [hj, Option.bind_eq_some_iff] at u
        obtain ⟨e0, s0, e1, s1, rfl⟩ := u
        obtain ⟨f0, ok0, as0, fm0⟩ := IH _ _ s0
        obtain ⟨f1, ok1, as1, fm1⟩ := IH _ _ s1
        refine ⟨by rw [fmn]; rfl, ?_, ?_, ?_⟩
        · simp only [ruleOK] at Frok; simp only [derivOK]; simp_all <;> (try split at Frok) <;> simp_all
        · intro x; simp [openAsms, depsOf, Just.citedLines, mem_map_fst_dropLabel, as0, as1]
        · intro nf hnf; simp only [openAsms, dropLabel, List.mem_append, List.mem_filter] at hnf; grind
    | iffIntro i j =>
        simp only [hj] at Frok Fref; simp [hj, Option.bind_eq_some_iff] at u
        obtain ⟨e0, s0, e1, s1, rfl⟩ := u
        obtain ⟨f0, ok0, as0, fm0⟩ := IH _ _ s0
        obtain ⟨f1, ok1, as1, fm1⟩ := IH _ _ s1
        refine ⟨by rw [fmn]; rfl, ?_, ?_, ?_⟩
        · simp only [ruleOK] at Frok; simp only [derivOK]; simp_all <;> (try split at Frok) <;> simp_all
        · intro x; simp [openAsms, depsOf, Just.citedLines, mem_map_fst_dropLabel, as0, as1]
        · intro nf hnf; simp only [openAsms, dropLabel, List.mem_append, List.mem_filter] at hnf; grind
    | eqElim i j =>
        simp only [hj] at Frok Fref; simp [hj, Option.bind_eq_some_iff] at u
        obtain ⟨e0, s0, e1, s1, rfl⟩ := u
        obtain ⟨f0, ok0, as0, fm0⟩ := IH _ _ s0
        obtain ⟨f1, ok1, as1, fm1⟩ := IH _ _ s1
        refine ⟨by rw [fmn]; rfl, ?_, ?_, ?_⟩
        · simp only [ruleOK] at Frok; simp only [derivOK]; simp_all <;> (try split at Frok) <;> simp_all
        · intro x; simp [openAsms, depsOf, Just.citedLines, mem_map_fst_dropLabel, as0, as1]
        · intro nf hnf; simp only [openAsms, dropLabel, List.mem_append, List.mem_filter] at hnf; grind
    | cp a c =>
        simp only [hj] at Frok Fref; simp [hj, Option.bind_eq_some_iff] at u
        obtain ⟨g0, fa0, e0, s0, rfl⟩ := u
        obtain ⟨f0, ok0, as0, fm0⟩ := IH _ _ s0
        have dc0 := dischargeOK_fmAt fm0 fa0
        refine ⟨by rw [fmn]; rfl, ?_, ?_, ?_⟩
        · simp only [ruleOK] at Frok; simp only [derivOK]; simp_all <;> (try split at Frok) <;> simp_all
        · intro x; simp [openAsms, depsOf, Just.citedLines, mem_map_fst_dropLabel, as0]
        · intro nf hnf; simp only [openAsms, dropLabel, List.mem_append, List.mem_filter] at hnf; grind
    | raa a c =>
        simp only [hj] at Frok Fref; simp [hj, Option.bind_eq_some_iff] at u
        obtain ⟨g0, fa0, e0, s0, rfl⟩ := u
        obtain ⟨f0, ok0, as0, fm0⟩ := IH _ _ s0
        have dc0 := dischargeOK_fmAt fm0 fa0
        refine ⟨by rw [fmn]; rfl, ?_, ?_, ?_⟩
        · simp only [ruleOK] at Frok; simp only [derivOK]; simp_all <;> (try split at Frok) <;> simp_all
        · intro x; simp [openAsms, depsOf, Just.citedLines, mem_map_fst_dropLabel, as0]
        · intro nf hnf; simp only [openAsms, dropLabel, List.mem_append, List.mem_filter] at hnf; grind
    | orElim d a1 c1 a2 c2 =>
        simp only [hj] at Frok Fref; simp [hj, Option.bind_eq_some_iff] at u
        obtain ⟨e0, s0, g1, fa1, e1, s1, g2, fa2, e2, s2, rfl⟩ := u
        obtain ⟨f0, ok0, as0, fm0⟩ := IH _ _ s0
        obtain ⟨f1, ok1, as1, fm1⟩ := IH _ _ s1
        obtain ⟨f2, ok2, as2, fm2⟩ := IH _ _ s2
        have dc1 := dischargeOK_fmAt fm1 fa1
        have dc2 := dischargeOK_fmAt fm2 fa2
        refine ⟨by rw [fmn]; rfl, ?_, ?_, ?_⟩
        · simp only [ruleOK] at Frok; simp only [derivOK]; simp_all <;> (try split at Frok) <;> simp_all
        · intro x; simp [openAsms, depsOf, Just.citedLines, mem_map_fst_dropLabel, as0, as1, as2, or_assoc]
        · intro nf hnf; simp only [openAsms, dropLabel, List.mem_append, List.mem_filter] at hnf; grind
    | existsElim m a c =>
        simp only [hj] at Frok Fref; simp [hj, Option.bind_eq_some_iff] at u
        obtain ⟨e0, s0, g1, fa1, e1, s1, rfl⟩ := u
        obtain ⟨f0, ok0, as0, fm0⟩ := IH _ _ s0
        obtain ⟨f1, ok1, as1, fm1⟩ := IH _ _ s1
        have dc1 := dischargeOK_fmAt fm1 fa1
        have sub : ∀ q ∈ openFms e0 ++ (dropLabel a (openAsms e1)).map Prod.snd,
            q ∈ depFms P l.references := by
          intro q hq
          simp only [openFms, List.mem_append, List.mem_map, dropLabel, List.mem_filter,
            decide_eq_true_eq] at hq
          rcases hq with ⟨nf, hnf, rfl⟩ | ⟨nf, ⟨hnf, hne⟩, rfl⟩
          · refine depFms_mem (fm0 nf hnf) ?_
            rw [Fref]; simp only [depsOf, NSet.mem_union, NSet.mem_erase]
            exact .inl ((as0 nf.1).1 (List.mem_map_of_mem hnf))
          · refine depFms_mem (fm1 nf hnf) ?_
            rw [Fref]; simp only [depsOf, NSet.mem_union, NSet.mem_erase]
            exact .inr ⟨(as1 nf.1).1 (List.mem_map_of_mem hnf), hne⟩
        refine ⟨by rw [fmn]; rfl, ?_, ?_, ?_⟩
        · simp only [ruleOK, f0, fa1, f1, Bool.and_eq_true, beq_iff_eq, Option.some.injEq] at Frok
          simp only [derivOK, ok0, ok1, dc1, Bool.true_and, Bool.and_true, Bool.and_eq_true,
            decide_eq_true_eq]
          refine ⟨Frok.1.2, ?_⟩
          have h2 := Frok.2
          generalize e0.form = F at h2 ⊢
          cases F with
          | exi x p => exact witOK_antitone sub h2
          | _ => simp at h2
        · intro x; simp [openAsms, depsOf, mem_map_fst_dropLabel, as0, as1]
        · intro nf hnf; simp only [openAsms, dropLabel, List.mem_append, List.mem_filter] at hnf; grind

/-! ## The first half of Definition 21 -/

/-- Unfolding a correct Lemmon proof yields a correct derivation of its conclusion whose
open assumptions are labelled by the last line's dependency set and carry the formulas
the source wrote at those lines. -/
theorem toDerivation_sound {P : LemmonProof} {d : Deriv} (corr : lemmonCorrect P) (ne : P ≠ [])
    (h : toDerivation P = .inr d) :
    derivOK d = true ∧ conclusion P = some d.form ∧
    (∀ x, x ∈ (openAsms d).map Prod.fst ↔ x ∈ (P.getLast ne).references) ∧
    ∀ nf ∈ openAsms d, fmAt P nf.1 = some nf.2 := by
  have uf : unfoldD (rootLine P + 1) P (rootLine P) = some d := by
    unfold toDerivation at h
    simp only [ne, corr, not_true_eq_false, or_self, ite_false] at h
    split at h
    · simp at h
    · rename_i d' e; simp at h; rw [← h]; exact e
  obtain ⟨I1, I2, I3, I4⟩ := unfoldD_sound corr _ _ _ uf
  have nd : (P.map PLine.lineNumber).Nodup := corr.1.imp Nat.ne_of_lt
  have hlast := List.getLast?_eq_some_getLast ne
  have hroot : rootLine P = (P.getLast ne).lineNumber := by simp [rootLine, hlast]
  have lk : lookupLine P (rootLine P) = some (P.getLast ne) := by
    rw [hroot]; exact lookupLine_mem nd (List.getLast_mem ne)
  refine ⟨I2, ?_, fun x => by rw [I3, depsAt, lk], I4⟩
  rw [fmAt, lk] at I1
  simp only [Option.map_some, Option.some.injEq] at I1
  simp [conclusion, hlast, I1]

theorem unfolding_yields_correct_derivation {P : LemmonProof} (corr : lemmonCorrect P) (ne : P ≠ []) :
    ∃ d, toDerivation P = .inr d ∧ derivOK d = true ∧ conclusion P = some d.form := by
  obtain ⟨d, hd⟩ := unfolding_terminates corr ne
  obtain ⟨h1, h2, -⟩ := toDerivation_sound corr ne hd
  exact ⟨d, hd, h1, h2⟩

end LF
