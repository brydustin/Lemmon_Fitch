/-
Port of LF_Check.thy: the reduction of (L4) to one line at a time, and (L4)
for the traversal of Definition 21.
-/
import LemmonFitch.WellFormed

namespace LF
open Deriv
set_option linter.unusedSimpArgs false

/-! ## δ as a running check -/

def deltaLine (acc : LemmonProof) (fl : FLine) : PLine :=
  ⟨fl.flNum, fl.flFm, fl.flRule.toLemmon, depsOf (depsAt acc) fl.flRule.toLemmon fl.flNum⟩

def deltaFrom : LemmonProof → List FLine → LemmonProof
  | _, [] => []
  | acc, fl :: fls => deltaLine acc fl :: deltaFrom (acc ++ [deltaLine acc fl]) fls

theorem deltaAux_eq : ∀ (acc : LemmonProof) (fls : List FLine),
    deltaAux acc fls = acc ++ deltaFrom acc fls
  | acc, [] => by simp [deltaAux, deltaFrom]
  | acc, fl :: fls => by
      simp only [deltaAux, deltaFrom]
      rw [deltaAux_eq]; simp [deltaLine]

theorem lookupLine_nums {m : Nat} : ∀ {E : LemmonProof}, m ∈ E.map PLine.lineNumber →
    (lookupLine E m).isSome
  | [], h => by simp at h
  | l :: ls, h => by
      unfold lookupLine; split
      · rfl
      · rename_i hne
        simp only [List.map_cons, List.mem_cons] at h
        exact lookupLine_nums (h.resolve_left (Ne.symm hne))

theorem depFms_append (E E' : LemmonProof) (S : NSet) : depFms (E ++ E') S = depFms E S ++ depFms E' S := by
  simp [depFms, List.filter_append]

/-- The reduction: sorted numbers, backward citations, and each line's rule checking against
the whole image make the running check succeed. -/
theorem deltaFrom_check (S : Nat → NSet) (E : LemmonProof) :
    ∀ (fls : List FLine) (acc : LemmonProof), E = acc ++ deltaFrom acc fls →
      (acc.map PLine.lineNumber ++ fls.map FLine.flNum).Pairwise (· < ·) →
      (∀ fl ∈ fls, ∀ m ∈ fl.flRule.toLemmon.citedLines,
        m < fl.flNum ∧ m ∈ acc.map PLine.lineNumber ++ fls.map FLine.flNum) →
      (∀ fl ∈ fls, ruleOK E fl.flFm (depFms E (S fl.flNum)) fl.flRule.toLemmon = true) →
      checkFromGen (fun E n _ => depFms E (S n)) acc (deltaFrom acc fls) = true
  | [], _, _, _, _, _ => by simp [deltaFrom, checkFromGen]
  | fl :: fls, acc, hE, srt, cited, rules => by
      simp only [deltaFrom, checkFromGen, Bool.and_eq_true]
      have hl : (deltaLine acc fl).lineNumber = fl.flNum := rfl
      have cit : ∀ m ∈ fl.flRule.toLemmon.citedLines, (lookupLine acc m).isSome := by
        intro m hm
        obtain ⟨lt, mem⟩ := cited fl (List.mem_cons_self ..) m hm
        apply lookupLine_nums
        rw [List.map_cons, List.mem_append, List.mem_cons] at mem
        rcases mem with h | rfl | h
        · exact h
        · omega
        · rw [List.map_cons, List.pairwise_append, List.pairwise_cons] at srt
          obtain ⟨fl', hfl', rfl⟩ := List.mem_map.1 h
          have := srt.2.1.1 _ (List.mem_map_of_mem hfl'); omega
      refine ⟨?_, ?_⟩
      · simp only [lineOKGen, deltaLine, decide_true, Bool.true_and, Bool.and_eq_true, List.all_eq_true]
        refine ⟨cit, ?_⟩
        have r := rules fl (List.mem_cons_self ..)
        rw [hE, deltaFrom, depFms_append] at r
        have r' := ruleOK_antitone (fun q hq => List.mem_append_left _ hq) r
        rw [ruleOK_prefix cit] at r'
        exact r'
      · refine deltaFrom_check S E fls (acc ++ [deltaLine acc fl]) ?_ ?_ ?_ ?_
        · rw [hE, deltaFrom, List.append_assoc]; rfl
        · simpa [hl] using srt
        · intro fl' hfl' m hm
          obtain ⟨u, v⟩ := cited fl' (List.mem_cons_of_mem _ hfl') m hm
          exact ⟨u, by simpa [hl] using v⟩
        · exact fun fl' hfl' => rules fl' (List.mem_cons_of_mem _ hfl')

/-! ## Citations of the image reach backwards -/

theorem toLemmon_citedLines {r : FRule} {m : Nat} (h : m ∈ r.toLemmon.citedLines) :
    m ∈ r.citedLines ∨ ∃ s ∈ r.citedSubs, m = s.1 ∨ m = s.2 := by
  cases r with
  | cp s => obtain ⟨a, c⟩ := s; simp_all [FRule.toLemmon, Just.citedLines, FRule.citedSubs]
  | raa s => obtain ⟨a, c⟩ := s; simp_all [FRule.toLemmon, Just.citedLines, FRule.citedSubs]
  | orElim d s1 s2 =>
      obtain ⟨a1, c1⟩ := s1; obtain ⟨a2, c2⟩ := s2
      simp only [FRule.toLemmon, Just.citedLines, List.mem_cons, List.not_mem_nil, or_false] at h
      simp only [FRule.citedLines, FRule.citedSubs, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_or_imp, exists_eq_left]
      omega
  | existsElim m s =>
      obtain ⟨a, c⟩ := s
      simp only [FRule.toLemmon, Just.citedLines, List.mem_cons, List.not_mem_nil, or_false] at h
      simp only [FRule.citedLines, FRule.citedSubs, List.mem_cons, List.not_mem_nil, or_false,
        exists_eq_left]
      omega
  | _ => simp_all [FRule.toLemmon, Just.citedLines, FRule.citedLines]

theorem subrefs_le {F : FitchProof} (wf : fitchWF F) {a c : Nat} {P : List Nat}
    (h : ((a, c), P) ∈ subrefs F) : a ≤ c := by
  obtain ⟨s, hs, rfl, rfl⟩ := subrefs_subs_proof h
  obtain ⟨as, bs, e⟩ := subs_block_proof hs
  have lil : lastIsLineItem s.item = true := subs_lastIsLine_items F [] hs wf.2.2.2.2.1
  obtain ⟨f, r, hl⟩ := subLastLine_last P lil
  have srt := wf.1
  rw [e, List.map_append, List.map_append, List.pairwise_append, List.pairwise_append] at srt
  have s2 := srt.1.2.1
  rw [flatSub_eq, List.map_cons, List.pairwise_cons] at s2
  have hm := List.mem_of_getLast? hl
  simp only [flatItem, List.mem_cons] at hm
  rcases hm with e' | hm
  · simp only [FLine.mk.injEq] at e'; simp [Sub.last, e'.1]
  · have := s2.1 _ (List.mem_map_of_mem hm); simp only at this
    exact Nat.le_of_lt this

theorem fitchWF_cited {F : FitchProof} (wf : fitchWF F) {fl : FLine} (hfl : fl ∈ flatten F) {m : Nat}
    (hm : m ∈ fl.flRule.toLemmon.citedLines) :
    m < fl.flNum ∧ m ∈ (flatten F).map FLine.flNum := by
  have cok : citationOK F fl = true := List.all_eq_true.1 wf.2.2.2.2.2.2 fl hfl
  simp only [citationOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at cok
  rcases toLemmon_citedLines hm with h | ⟨s, hs, h⟩
  · obtain ⟨lt, f⟩ := cok.1 m h
    split at f
    · simp at f
    · rename_i fl' e
      obtain ⟨rfl, mem⟩ := findFL_some e
      exact ⟨lt, List.mem_map_of_mem mem⟩
  · obtain ⟨lt, sr⟩ := cok.2 s hs
    obtain ⟨a, c⟩ := s
    have sr' : ((a, c), fl.flScope) ∈ subrefs F := by simpa using sr
    have le := subrefs_le wf sr'
    obtain ⟨⟨f, A⟩, ⟨f', r', C⟩⟩ := subrefs_lines wf sr'
    simp only at lt h
    rcases h with rfl | rfl
    · exact ⟨by omega, List.mem_map_of_mem A⟩
    · exact ⟨lt, List.mem_map_of_mem C⟩

/-- (L4) for a well-formed Fitch proof is a statement about one line at a time. -/
theorem fitchCorrect_lines {F : FitchProof} (wf : fitchWF F)
    (rules : ∀ fl ∈ flatten F,
      ruleOK (δ F) fl.flFm (depFms (δ F) (scopeOf F fl.flNum)) fl.flRule.toLemmon = true) :
    fitchCorrect F := by
  refine ⟨wf, ?_⟩
  have := deltaFrom_check (scopeOf F) (δ F) (flatten F) [] (by rw [delta, deltaAux_eq])
    (by simpa using wf.1) (fun fl hfl m hm => by simpa using fitchWF_cited wf hfl hm) rules
  rw [delta, deltaAux_eq, List.nil_append]
  exact this

/-! ## Reading the image at a line -/

theorem deltaAux_triples : ∀ (acc : LemmonProof) (fls : List FLine),
    (deltaAux acc fls).map (fun l => (l.lineNumber, l.formula, l.justification)) =
      acc.map (fun l => (l.lineNumber, l.formula, l.justification)) ++
        fls.map (fun fl => (fl.flNum, fl.flFm, fl.flRule.toLemmon))
  | acc, [] => by simp [deltaAux]
  | acc, fl :: fls => by simp [deltaAux, deltaAux_triples _ fls]

theorem delta_lookup {F : FitchProof} (wf : fitchWF F) {fl : FLine} (hfl : fl ∈ flatten F) :
    fmAt (δ F) fl.flNum = some fl.flFm ∧ justAt (δ F) fl.flNum = some fl.flRule.toLemmon := by
  have h : (fl.flNum, fl.flFm, fl.flRule.toLemmon) ∈
      (δ F).map (fun l => (l.lineNumber, l.formula, l.justification)) := by
    rw [delta, deltaAux_triples]; simp only [List.map_nil, List.nil_append]
    exact List.mem_map_of_mem (f := fun fl => (fl.flNum, fl.flFm, fl.flRule.toLemmon)) hfl
  obtain ⟨l, hl, e⟩ := List.mem_map.1 h
  simp only [Prod.mk.injEq] at e
  have nd : ((δ F).map PLine.lineNumber).Nodup := by rw [delta_nums]; exact fitchWF_nodup wf
  have lk := lookupLine_mem nd hl
  rw [e.1] at lk
  simp [fmAt, justAt, lk, e.2.1, e.2.2]

/-- The premise and assumption lines need no checking, so (L4) is about the rule lines. -/
theorem fitchCorrect_ruleLines {F : FitchProof} (wf : fitchWF F)
    (rules : ∀ fl ∈ flatten F, fl.flRule ≠ .assume → fl.flRule ≠ .premise →
      ruleOK (δ F) fl.flFm (depFms (δ F) (scopeOf F fl.flNum)) fl.flRule.toLemmon = true) :
    fitchCorrect F := by
  refine fitchCorrect_lines wf (fun fl hfl => ?_)
  by_cases ha : fl.flRule = .assume
  · rw [ha]; rfl
  by_cases hp : fl.flRule = .premise
  · rw [hp]; rfl
  exact rules fl hfl ha hp

/-! ## The renaming repair preserves what the traversal relies on -/

theorem maxlen_le {k : Nat} : ∀ {used : List Nm}, (∀ a ∈ used, a.length ≤ k) → maxlen used ≤ k
  | [], _ => by simp [maxlen]
  | b :: bs, h => by
      have := maxlen_le (used := bs) (fun a ha => h a (List.mem_cons_of_mem _ ha))
      have hb := h b (List.mem_cons_self ..)
      simp only [maxlen, List.foldr_cons] at this ⊢; omega

/-- Every name in the derivation is shorter than the next repair's name. -/
def namesBelow (base cnt : Nat) (d : Deriv) : Prop := maxlen (namesD d) < base + cnt

def envNames (G : Env) : List Nm := (envFms G).flatMap Fm.names

def envNamesBelow (base cnt : Nat) (G : Env) : Prop := maxlen (envNames G) < base + cnt

theorem namesBelow_mono {base cnt cnt' : Nat} {d : Deriv} (h : namesBelow base cnt d) (le : cnt ≤ cnt') :
    namesBelow base cnt' d := by unfold namesBelow at *; omega

theorem namesBelow_sub {base cnt : Nat} {d e : Deriv} (h : namesBelow base cnt d)
    (sub : ∀ c ∈ namesD e, c ∈ namesD d) : namesBelow base cnt e := by
  have := maxlen_le (used := namesD e) (k := maxlen (namesD d)) (fun a ha => maxlen_ge (sub a ha))
  unfold namesBelow at *; omega

theorem namesBelow_fresh {base cnt : Nat} {d : Deriv} (h : namesBelow base cnt d) :
    freshIdx base cnt ∉ namesD d := freshIdx_fresh h

theorem envNamesBelow_fresh {base cnt : Nat} {G : Env} (h : envNamesBelow base cnt G) :
    arbitraryIn (freshIdx base cnt) (envFms G) = true := by
  simp only [arbitraryIn, List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  intro g hg hocc
  exact freshIdx_fresh h (List.mem_flatMap.2 ⟨g, hg, hocc⟩)

theorem namesBelow_rnD {base cnt : Nat} {a : Nm} {d : Deriv} (h : namesBelow base cnt d) :
    namesBelow base (cnt + 1) (rnD a (freshIdx base cnt) d) := by
  have : maxlen (namesD (rnD a (freshIdx base cnt) d)) ≤ base + cnt := by
    apply maxlen_le; intro c hc
    obtain ⟨c', hc', rfl⟩ := (namesD_rnD _ _ _ _).1 hc
    unfold rnn; split
    · simp [freshIdx_length]
    · have := maxlen_ge hc'; unfold namesBelow at h; omega
  unfold namesBelow; omega

/-! ### Universal introduction -/

theorem uniRepair_some {G : Env} {φ : Fm} {d : Deriv} {a : Nm} (h : uniRepair G φ d = some a) :
    ∃ x p, φ = .uni x p ∧ eigenOf x p d = some a ∧ arbitraryIn a (envFms G) = false := by
  unfold uniRepair at h
  split at h
  · rename_i x p
    split at h
    · simp at h
    · rename_i a' e
      split at h
      · simp at h
      · rename_i hn; simp at h; subst h; exact ⟨x, p, rfl, e, by simpa using hn⟩
  · simp at h

theorem uniD_openAsms (base cnt : Nat) (G : Env) (φ : Fm) (d : Deriv) :
    openAsms (uniD base cnt G φ d) = openAsms d := by
  unfold uniD; split
  · rfl
  · rename_i a h
    obtain ⟨x, p, -, e, -⟩ := uniRepair_some h
    have arb := (eigenOf_some e).2.2
    rw [openAsms_rnD]
    conv => rhs; rw [← List.map_id (openAsms d)]
    apply List.map_congr_left
    intro nf hnf
    simp only [arbitraryIn, openFms, List.all_eq_true, List.mem_map] at arb
    have := arb nf.2 ⟨nf, hnf, rfl⟩
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this
    simp [Fm.rn_id this]

theorem derivOK_uniD {base cnt : Nat} {G : Env} {φ : Fm} {d : Deriv} (ok : derivOK d = true)
    (nb : namesBelow base cnt d) : derivOK (uniD base cnt G φ d) = true := by
  unfold uniD; split
  · exact ok
  · exact renaming_lemma ok (namesBelow_fresh nb)

theorem namesBelow_uniD {base cnt : Nat} {G : Env} {φ : Fm} {d : Deriv} (nb : namesBelow base cnt d) :
    namesBelow base (uniCnt cnt G φ d) (uniD base cnt G φ d) := by
  unfold uniD uniCnt; split
  · exact nb
  · exact namesBelow_rnD nb

/-- After the repair, the eigenvariable condition holds against the environment. -/
theorem uniD_genOK {base cnt : Nat} {G : Env} {x : Vr} {p : Fm} {d1 : Deriv}
    (ok : derivOK (.forallIntro (.uni x p) d1) = true)
    (nb : namesBelow base cnt (.forallIntro (.uni x p) d1)) (en : envNamesBelow base cnt G) :
    genOK x p (uniD base cnt G (.uni x p) d1).form (envFms G) = true := by
  simp only [derivOK, Bool.and_eq_true] at ok
  obtain ⟨-, g⟩ := ok
  by_cases hx : x ∈ p.fvs
  · cases hr : uniRepair G (.uni x p) d1 with
    | none =>
        have hu : uniD base cnt G (.uni x p) d1 = d1 := by simp [uniD, hr]
        rw [hu]
        obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.1 ((genOK_eigenOf hx).1 g)
        have arbG : arbitraryIn a (envFms G) = true := by
          simp only [uniRepair, ha] at hr; split at hr
          · assumption
          · simp at hr
        obtain ⟨inst, nap, -⟩ := eigenOf_some ha
        simp only [genOK, hx, ite_true, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not]
        exact ⟨a, instWitnesses_complete hx inst, nap, arbG⟩
    | some a =>
        have hu : uniD base cnt G (.uni x p) d1 = rnD a (freshIdx base cnt) d1 := by simp [uniD, hr]
        rw [hu, form_rnD]
        obtain ⟨x', p', e, ha, -⟩ := uniRepair_some hr
        cases e
        obtain ⟨inst, nap, -⟩ := eigenOf_some ha
        have fr := namesBelow_fresh nb
        have nbp : ¬ p.occurs (freshIdx base cnt) := by
          intro h; apply fr; simp [namesD, Fm.names, Fm.occurs] at h ⊢; exact .inl h
        have iw : p.inst x (freshIdx base cnt) = d1.form.rn a (freshIdx base cnt) := by
          rw [← inst, Fm.rn_inst, Fm.rn_id nap]; simp [rnn]
        simp only [genOK, hx, ite_true, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not]
        exact ⟨_, instWitnesses_complete hx iw, nbp, envNamesBelow_fresh en⟩
  · have hu : uniD base cnt G (.uni x p) d1 = d1 := by
      have : eigenOf x p d1 = none := by
        rw [eigenOf_none_iff]; rintro ⟨a, ha, -⟩; simp [instWitnesses, hx] at ha
      simp [uniD, uniRepair, this]
    rw [hu]; simpa [genOK, hx] using g

/-! ### Existential elimination -/

theorem witnessOf_some {x : Vr} {p f ψ : Fm} {As : List Fm} {b : Nm}
    (h : witnessOf (.exi x p) f ψ As = some b) :
    b ∈ instWitnesses x p f ∧ ¬ p.occurs b ∧ ¬ ψ.occurs b ∧ arbitraryIn b As = true := by
  simp only [witnessOf] at h
  split at h
  · simp at h
  · rename_i b' bs e
    simp at h; subst h
    have := List.mem_filter.1 (e ▸ List.mem_cons_self ..)
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at this
    exact ⟨this.1, this.2.1.1, this.2.1.2, this.2.2⟩

theorem exRepair_some {G : Env} {ex f ψ : Fm} {a : Nat} {d0 d1 : Deriv} {b : Nm}
    (h : exRepair G ex f ψ a d0 d1 = some b) :
    witnessOf ex f ψ (openFms d0 ++ (dropLabel a (openAsms d1)).map Prod.snd) = some b ∧
      arbitraryIn b (envFms G) = false := by
  unfold exRepair at h
  split at h
  · simp at h
  · rename_i b' e
    split at h
    · simp at h
    · rename_i hn; simp at h; subst h; exact ⟨e, by simpa using hn⟩

theorem witnessOf_exi {ex f ψ : Fm} {As : List Fm} {b : Nm} (h : witnessOf ex f ψ As = some b) :
    ∃ x p, ex = .exi x p := by
  unfold witnessOf at h; split at h
  · exact ⟨_, _, rfl⟩
  · simp at h

theorem exD_other (base cnt : Nat) (G : Env) (ex f ψ : Fm) (a : Nat) (d0 d1 : Deriv) :
    dropLabel a (openAsms (exD base cnt G ex f ψ a d0 d1)) = dropLabel a (openAsms d1) := by
  unfold exD; split
  · rfl
  · rename_i b h
    obtain ⟨w, -⟩ := exRepair_some h
    obtain ⟨x, p, rfl⟩ := witnessOf_exi w
    have arb := (witnessOf_some w).2.2.2
    rw [openAsms_rnD]
    simp only [dropLabel, List.filter_map]
    conv => rhs; rw [← List.map_id (List.filter _ (openAsms d1))]
    apply List.map_congr_left
    intro nf hnf
    simp only [arbitraryIn, List.all_eq_true, List.mem_append, List.mem_map] at arb
    have := arb nf.2 (.inr ⟨nf, by simpa [dropLabel] using hnf, rfl⟩)
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this
    simp [Fm.rn_id this]

theorem dischargeOK_exD {base cnt : Nat} {G : Env} {ex f ψ : Fm} {a : Nat} {d0 d1 : Deriv}
    (h : dischargeOK a f d1 = true) :
    dischargeOK a (exF base cnt G ex f ψ a d0 d1) (exD base cnt G ex f ψ a d0 d1) = true := by
  unfold exF exD; split
  · exact h
  · exact dischargeOK_rnD h

theorem derivOK_exD {base cnt : Nat} {G : Env} {ex f ψ : Fm} {a : Nat} {d0 d1 : Deriv}
    (ok : derivOK d1 = true) (nb : namesBelow base cnt d1) :
    derivOK (exD base cnt G ex f ψ a d0 d1) = true := by
  unfold exD; split
  · exact ok
  · exact renaming_lemma ok (namesBelow_fresh nb)

theorem namesBelow_exD {base cnt : Nat} {G : Env} {ex f ψ : Fm} {a : Nat} {d0 d1 : Deriv}
    (nb : namesBelow base cnt d1) :
    namesBelow base (exCnt cnt G ex f ψ a d0 d1) (exD base cnt G ex f ψ a d0 d1) := by
  unfold exD exCnt; split
  · exact nb
  · exact namesBelow_rnD nb

theorem exD_witOK {base cnt : Nat} {G : Env} {x : Vr} {p φ f : Fm} {a : Nat} {d0 d1 : Deriv}
    (ok : derivOK (.existsElim φ d0 a f d1) = true) (dd : d0.form = .exi x p)
    (nb : namesBelow base cnt (.existsElim φ d0 a f d1)) (en : envNamesBelow base cnt G) :
    witOK x p (exF base cnt G d0.form f φ a d0 d1) φ (envFms G) = true := by
  simp only [derivOK, Bool.and_eq_true, dd] at ok
  have w0 := ok.2
  by_cases hx : x ∈ p.fvs
  · cases hr : exRepair G d0.form f φ a d0 d1 with
    | none =>
        have hf : exF base cnt G d0.form f φ a d0 d1 = f := by simp [exF, hr]
        rw [hf]
        simp only [witOK, hx, ite_true, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not] at w0
        obtain ⟨b0, hb0, ⟨n1, n2⟩, n3⟩ := w0
        cases hw : witnessOf (.exi x p) f φ (openFms d0 ++ (dropLabel a (openAsms d1)).map Prod.snd) with
        | none =>
            simp only [witnessOf] at hw; split at hw
            · rename_i e
              rw [List.filter_eq_nil_iff] at e
              have := e b0 hb0; simp [n1, n2, n3] at this
            · simp at hw
        | some b =>
            have arbG : arbitraryIn b (envFms G) = true := by
              simp only [exRepair, dd, hw] at hr; split at hr
              · assumption
              · simp at hr
            obtain ⟨hb, m1, m2, -⟩ := witnessOf_some hw
            simp only [witOK, hx, ite_true, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
              decide_eq_false_iff_not]
            exact ⟨b, hb, ⟨m1, m2⟩, arbG⟩
    | some b =>
        have hf : exF base cnt G d0.form f φ a d0 d1 = f.rn b (freshIdx base cnt) := by simp [exF, hr]
        rw [hf]
        obtain ⟨w, -⟩ := exRepair_some hr
        rw [dd] at w
        obtain ⟨hb, nbp, -, -⟩ := witnessOf_some w
        have inst := instWitnesses_sound hb
        have fr := namesBelow_fresh nb
        have nfphi : ¬ φ.occurs (freshIdx base cnt) := by
          intro h; apply fr; simp only [namesD, List.mem_append]; exact .inl (.inl (.inl h))
        have nfp : ¬ p.occurs (freshIdx base cnt) := by
          intro h; apply fr
          have := names_form d0 (c := freshIdx base cnt) (by rw [dd]; simpa [Fm.names] using h)
          simp only [namesD, List.mem_append]; exact .inl (.inr this)
        have iw : p.inst x (freshIdx base cnt) = f.rn b (freshIdx base cnt) := by
          rw [← inst, Fm.rn_inst, Fm.rn_id nbp]; simp [rnn]
        simp only [witOK, hx, ite_true, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
          decide_eq_false_iff_not]
        exact ⟨_, instWitnesses_complete hx iw, ⟨nfp, nfphi⟩, envNamesBelow_fresh en⟩
  · have hf : exF base cnt G d0.form f φ a d0 d1 = f := by
      have : witnessOf d0.form f φ (openFms d0 ++ (dropLabel a (openAsms d1)).map Prod.snd) = none := by
        rw [dd]; unfold witnessOf; simp [instWitnesses, hx]
      simp [exF, exRepair, this]
    rw [hf]; simpa [witOK, hx] using w0

theorem form_exD {base cnt : Nat} {G : Env} {ex f φ : Fm} {a : Nat} {d0 d1 : Deriv}
    (h : d1.form = φ) : (exD base cnt G ex f φ a d0 d1).form = φ := by
  unfold exD; split
  · exact h
  · rename_i b hr
    obtain ⟨w, -⟩ := exRepair_some hr
    obtain ⟨x, p, rfl⟩ := witnessOf_exi w
    have := (witnessOf_some w).2.2.1
    rw [form_rnD, h, Fm.rn_id this]

/-! ## The repair counter only goes up -/

theorem le_uniCnt (cnt : Nat) (G : Env) (φ : Fm) (d : Deriv) : cnt ≤ uniCnt cnt G φ d := by
  unfold uniCnt; split <;> omega

theorem le_exCnt (cnt : Nat) (G : Env) (ex f ψ : Fm) (a : Nat) (d0 d1 : Deriv) :
    cnt ≤ exCnt cnt G ex f ψ a d0 d1 := by
  unfold exCnt; split <;> omega

theorem emit_cnt (base : Nat) (G : Env) (nx cnt : Nat) (d : Deriv) :
    cnt ≤ (emit base G nx cnt d).2.2.2 := by
  induction G, nx, cnt, d using emit.induct base
  all_goals first
    | (simp_all [emit]; done)
    | (simp_all [emit]; omega)
    | skip
  next G nx cnt φ d1 i1 c1 nx1 cnt1 e1 ih1 =>
    simp only [emit, e1]; rw [e1] at ih1; exact Nat.le_trans (le_uniCnt _ _ _ _) ih1
  next G nx cnt φ d0 k f d1 i0 c0 nx0 cnt0 e0 f' b1 cc1 nx1 cnt1 e1 b1' l1 nx2 cs ih0 ih1 =>
    simp only [f'] at e1 ih1 cs
    simp only [emit, e0, e1, cs]; rw [e0] at ih0; rw [e1] at ih1
    exact Nat.le_trans ih0 (Nat.le_trans (le_exCnt _ _ _ _ _ _ _ _) ih1)

/-! ## The environment carries the right formulas, and is the scope -/

/-- The entry `envLine` finds for each open label carries that leaf's formula. -/
def envMatches (G : Env) (d : Deriv) : Prop :=
  ∀ nf ∈ openAsms d, ∃ e, G.find? (fun e => e.1 == nf.1) = some e ∧ e.2.2 = nf.2

theorem envMatches.mono {G : Env} {d e : Deriv} (h : envMatches G d)
    (sub : ∀ nf ∈ openAsms e, nf ∈ openAsms d) : envMatches G e := fun nf hnf => h nf (sub nf hnf)

theorem envMatches.discharge {G : Env} {d e : Deriv} {k n : Nat} {fa : Fm} (h : envMatches G d)
    (sub : ∀ nf ∈ dropLabel k (openAsms e), nf ∈ openAsms d) (dis : dischargeOK k fa e = true) :
    envMatches ((k, n, fa) :: G) e := by
  intro nf hnf
  by_cases hk : nf.1 = k
  · refine ⟨(k, n, fa), by simp [List.find?, hk], ?_⟩
    simp only [dischargeOK, List.all_eq_true, decide_eq_true_eq] at dis
    exact (dis nf hnf hk).symm
  · obtain ⟨g, hg, hg2⟩ := h nf (sub nf (by simp [dropLabel, hnf, hk]))
    refine ⟨g, ?_, hg2⟩
    simp only [List.find?]
    have : ((k, n, fa).1 == nf.1) = false := by simpa using Ne.symm hk
    rw [this]; exact hg

/-- The environment binds exactly the lines in scope at `path`, with their formulas. -/
def envIsScope (F : FitchProof) (G : Env) (path : List Nat) : Prop :=
  (∀ n, n ∈ envNums G ↔ n ∈ premiseLines F ∨ n ∈ path) ∧ ∀ e ∈ G, fmAt (δ F) e.2.1 = some e.2.2

theorem envIsScope.cons {F : FitchProof} {G : Env} {path : List Nat} {k n : Nat} {fa : Fm}
    (h : envIsScope F G path) (fm : fmAt (δ F) n = some fa) :
    envIsScope F ((k, n, fa) :: G) (path ++ [n]) := by
  refine ⟨fun m => ?_, fun e he => ?_⟩
  · have := h.1 m
    simp only [envNums, List.map_cons, List.mem_cons, List.mem_append] at this ⊢
    rw [this]; grind
  · rcases List.mem_cons.1 he with rfl | he
    · exact fm
    · exact h.2 e he

/-- The obligation at one emitted line. -/
def flineOK (F : FitchProof) (fl : FLine) : Prop :=
  fl.flRule ≠ .assume → fl.flRule ≠ .premise →
    ruleOK (δ F) fl.flFm (depFms (δ F) (scopeOf F fl.flNum)) fl.flRule.toLemmon = true

/-- To discharge a line, check its rule against the environment: the environment is the scope. -/
theorem flineOK_I {F : FitchProof} (wf : fitchWF F) {G : Env} {path : List Nat}
    (eis : envIsScope F G path) {n : Nat} {φ : Fm} {r : FRule}
    (mem : ⟨n, φ, r, path⟩ ∈ flatten F) (ok : ruleOK (δ F) φ (envFms G) r.toLemmon = true) :
    flineOK F ⟨n, φ, r, path⟩ := by
  intro _ _
  refine ruleOK_antitone (fun q hq => ?_) ok
  simp only [depFms, List.mem_map, List.mem_filter, decide_eq_true_eq] at hq
  obtain ⟨l, ⟨hl, hs⟩, rfl⟩ := hq
  rw [mem_scopeOf, scopePath_eq wf mem] at hs
  obtain ⟨e, he, en⟩ := List.mem_map.1 ((eis.1 _).2 hs)
  have nd : ((δ F).map PLine.lineNumber).Nodup := by rw [delta_nums]; exact fitchWF_nodup wf
  have f1 := eis.2 e he
  rw [en] at f1
  simp only [fmAt, lookupLine_mem nd hl, Option.map_some, Option.some.injEq] at f1
  rw [f1]; exact List.mem_map_of_mem he

/-! ## Combinators -/

/-- What the induction proves for one `emit` call. -/
def RulesOK (F : FitchProof) (path : List Nat) (r : List FItem × Nat × Nat × Nat) (φ : Fm) : Prop :=
  (∀ fl ∈ flatItems r.1 path, fl ∈ flatten F) →
    (∀ fl ∈ flatItems r.1 path, flineOK F fl) ∧ fmAt (δ F) r.2.1 = some φ

theorem rules_line {F : FitchProof} (wf : fitchWF F) {G : Env} {path : List Nat}
    (eis : envIsScope F G path) {pre : List FItem} {n cnt : Nat} {φ : Fm} {R : FRule}
    (body : (∀ fl ∈ flatItems pre path, fl ∈ flatten F) → ∀ fl ∈ flatItems pre path, flineOK F fl)
    (ok : ruleOK (δ F) φ (envFms G) R.toLemmon = true) :
    RulesOK F path (pre ++ [.line n φ R], n, n + 1, cnt) φ := by
  intro sub
  simp only [flatItems_append, flatItems, flatItem, List.append_nil, List.mem_append,
    List.mem_singleton] at sub ⊢
  have mem := sub _ (.inr rfl)
  refine ⟨fun fl hfl => ?_, (delta_lookup wf mem).1⟩
  rcases hfl with hfl | rfl
  · exact body (fun fl h => sub fl (.inl h)) fl hfl
  · exact flineOK_I wf eis mem ok

theorem RulesOK.sub_left {F : FitchProof} {path : List Nat} {r : List FItem × Nat × Nat × Nat}
    {φ : Fm} (h : RulesOK F path r φ) {ys : List FItem}
    (sub : ∀ fl ∈ flatItems (r.1 ++ ys) path, fl ∈ flatten F) :
    (∀ fl ∈ flatItems r.1 path, flineOK F fl) ∧ fmAt (δ F) r.2.1 = some φ :=
  h (fun fl hfl => sub fl (by rw [flatItems_append]; exact List.mem_append_left _ hfl))

/-- Everything emitted for one discharge: the assumption, the body, and the reiteration
`closeSub` may add; the line it reports as last carries the body's conclusion. -/
theorem rules_sub {F : FitchProof} (wf : fitchWF F) {G : Env} {path : List Nat}
    (eis : envIsScope F G path) {k nx cnt1 cc1 nx1 l1 nx2 : Nat} {fa ψ : Fm} {b1 b1' : List FItem}
    (ih : envIsScope F ((k, nx, fa) :: G) (path ++ [nx]) → RulesOK F (path ++ [nx]) (b1, cc1, nx1, cnt1) ψ)
    (cs : closeSub nx ψ b1 cc1 nx1 = (b1', l1, nx2))
    (sub : ∀ fl ∈ flatItems [.sub nx fa b1'] path, fl ∈ flatten F) :
    (∀ fl ∈ flatItems [.sub nx fa b1'] path, flineOK F fl) ∧ fmAt (δ F) nx = some fa ∧
      isAssumptionLine (δ F) nx = true ∧ fmAt (δ F) l1 = some ψ := by
  simp only [flatItems, flatItem, List.append_nil, List.mem_cons] at sub ⊢
  have memA := sub _ (.inl rfl)
  obtain ⟨fmA, jA⟩ := delta_lookup wf memA
  have eis1 := eis.cons (k := k) fmA
  have sub1 : ∀ fl ∈ flatItems b1' (path ++ [nx]), fl ∈ flatten F := fun fl h => sub fl (.inr h)
  unfold closeSub at cs
  split at cs
  · simp only [Prod.mk.injEq] at cs
    obtain ⟨rfl, rfl, rfl⟩ := cs
    obtain ⟨B, C⟩ := ih eis1 sub1
    refine ⟨fun fl hfl => ?_, fmA, by simp [isAssumptionLine, jA, FRule.toLemmon], C⟩
    rcases hfl with rfl | hfl
    · intro h; exact absurd rfl h
    · exact B fl hfl
  · simp only [Prod.mk.injEq] at cs
    obtain ⟨rfl, rfl, rfl⟩ := cs
    have C : fmAt (δ F) cc1 = some ψ :=
      (ih eis1 (fun fl hfl => sub1 fl (by rw [flatItems_append]; exact List.mem_append_left _ hfl))).2
    have R := rules_line (cnt := cnt1) (n := nx1) (pre := b1) (R := .reit cc1) (φ := ψ) wf eis1
      (fun s => (ih eis1 s).1) (by simp [FRule.toLemmon, ruleOK, C])
    obtain ⟨B, C'⟩ := R sub1
    refine ⟨fun fl hfl => ?_, fmA, by simp [isAssumptionLine, jA, FRule.toLemmon], C'⟩
    rcases hfl with rfl | hfl
    · intro h; exact absurd rfl h
    · exact B fl hfl

/-! ## (L4) for the traversal -/

theorem envNamesBelow_mono {base cnt cnt' : Nat} {G : Env} (h : envNamesBelow base cnt G)
    (le : cnt ≤ cnt') : envNamesBelow base cnt' G := by unfold envNamesBelow at *; omega

theorem namesBelow.names {base cnt : Nat} {d : Deriv} {f : Fm} (nb : namesBelow base cnt d)
    (sub : ∀ c ∈ f.names, c ∈ namesD d) : maxlen f.names < base + cnt := by
  have := maxlen_le (used := f.names) (k := maxlen (namesD d)) (fun a ha => maxlen_ge (sub a ha))
  unfold namesBelow at nb; omega

theorem envNamesBelow.cons {base cnt : Nat} {G : Env} {k n : Nat} {fa : Fm}
    (h : envNamesBelow base cnt G) (hf : maxlen fa.names < base + cnt) :
    envNamesBelow base cnt ((k, n, fa) :: G) := by
  have : maxlen (envNames ((k, n, fa) :: G)) ≤ max (maxlen fa.names) (maxlen (envNames G)) := by
    apply maxlen_le; intro c hc
    simp only [envNames, envFms, List.map_cons, List.flatMap_cons, List.mem_append] at hc
    rcases hc with hc | hc
    · have := maxlen_ge hc; omega
    · have := maxlen_ge (used := envNames G) (by simpa [envNames, envFms] using hc); omega
  unfold envNamesBelow at *; omega

theorem exF_names {base cnt cnt' : Nat} {G : Env} {ex f ψ : Fm} {a : Nat} {d0 d1 : Deriv}
    (hf : maxlen f.names < base + cnt') (le : cnt' ≤ cnt) :
    maxlen (exF base cnt G ex f ψ a d0 d1).names < base + exCnt cnt G ex f ψ a d0 d1 := by
  unfold exF exCnt; split
  · omega
  · rename_i b _
    have : maxlen (f.rn b (freshIdx base cnt)).names ≤ base + cnt := by
      apply maxlen_le; intro c hc
      obtain ⟨c', hc', rfl⟩ := (Fm.names_rn f).1 hc
      unfold rnn; split
      · simp [freshIdx_length]
      · have := maxlen_ge hc'; omega
    omega

def LinesOK (F : FitchProof) (path : List Nat) (its : List FItem) : Prop :=
  (∀ fl ∈ flatItems its path, fl ∈ flatten F) → ∀ fl ∈ flatItems its path, flineOK F fl

theorem LinesOK.append {F : FitchProof} {path : List Nat} {xs ys : List FItem}
    (h1 : LinesOK F path xs) (h2 : LinesOK F path ys) : LinesOK F path (xs ++ ys) := by
  intro sub fl hfl
  rw [flatItems_append] at sub hfl
  rcases List.mem_append.1 hfl with h | h
  · exact h1 (fun fl h => sub fl (List.mem_append_left _ h)) fl h
  · exact h2 (fun fl h => sub fl (List.mem_append_right _ h)) fl h

theorem RulesOK.lines {F : FitchProof} {path : List Nat} {r : List FItem × Nat × Nat × Nat} {φ : Fm}
    (h : RulesOK F path r φ) : LinesOK F path r.1 := fun sub => (h sub).1

theorem rules_one {F : FitchProof} (wf : fitchWF F) {G : Env} {path : List Nat}
    (eis : envIsScope F G path) {i1 : List FItem} {c1 nx1 cnt1 cnt : Nat} {f1 φ : Fm} {R : FRule}
    (R1 : RulesOK F path (i1, c1, nx1, cnt1) f1)
    (ok : fmAt (δ F) c1 = some f1 → ruleOK (δ F) φ (envFms G) R.toLemmon = true) :
    RulesOK F path (i1 ++ [.line nx1 φ R], nx1, nx1 + 1, cnt) φ := by
  intro sub
  exact rules_line wf eis R1.lines (ok (R1.sub_left sub).2) sub

theorem rules_two {F : FitchProof} (wf : fitchWF F) {G : Env} {path : List Nat}
    (eis : envIsScope F G path) {i1 i2 : List FItem} {c1 nx1 cnt1 c2 nx2 cnt2 cnt : Nat}
    {f1 f2 φ : Fm} {R : FRule}
    (R1 : RulesOK F path (i1, c1, nx1, cnt1) f1) (R2 : RulesOK F path (i2, c2, nx2, cnt2) f2)
    (ok : fmAt (δ F) c1 = some f1 → fmAt (δ F) c2 = some f2 →
      ruleOK (δ F) φ (envFms G) R.toLemmon = true) :
    RulesOK F path (i1 ++ i2 ++ [.line nx2 φ R], nx2, nx2 + 1, cnt) φ := by
  intro sub
  have s12 : ∀ fl ∈ flatItems (i1 ++ i2) path, fl ∈ flatten F := fun fl h =>
    sub fl (by rw [flatItems_append]; exact List.mem_append_left _ h)
  have F1 := (R1 (fun fl h => s12 fl (by rw [flatItems_append]; exact List.mem_append_left _ h))).2
  have F2 := (R2 (fun fl h => s12 fl (by rw [flatItems_append]; exact List.mem_append_right _ h))).2
  exact rules_line wf eis (R1.lines.append R2.lines) (ok F1 F2) sub

theorem rules_disch {F : FitchProof} (wf : fitchWF F) {G : Env} {path : List Nat}
    (eis : envIsScope F G path) {k nx cnt1 cc1 nx1 l1 nx2 : Nat} {fa ψ φ : Fm}
    {b1 b1' : List FItem} {R : FRule}
    (ih : envIsScope F ((k, nx, fa) :: G) (path ++ [nx]) → RulesOK F (path ++ [nx]) (b1, cc1, nx1, cnt1) ψ)
    (cs : closeSub nx ψ b1 cc1 nx1 = (b1', l1, nx2))
    (ok : fmAt (δ F) nx = some fa → isAssumptionLine (δ F) nx = true → fmAt (δ F) l1 = some ψ →
      ruleOK (δ F) φ (envFms G) R.toLemmon = true) :
    RulesOK F path ([.sub nx fa b1', .line nx2 φ R], nx2, nx2 + 1, cnt1) φ := by
  intro sub
  have subS : ∀ fl ∈ flatItems [.sub nx fa b1'] path, fl ∈ flatten F := fun fl h =>
    sub fl (by rw [show [FItem.sub nx fa b1', .line nx2 φ R] = [.sub nx fa b1'] ++ [.line nx2 φ R] from rfl,
      flatItems_append]; exact List.mem_append_left _ h)
  obtain ⟨B, fmA, asl, fml⟩ := rules_sub wf eis ih cs subS
  exact rules_line (pre := [.sub nx fa b1']) wf eis (fun _ => B) (ok fmA asl fml) sub

theorem rules_ee {F : FitchProof} (wf : fitchWF F) {G : Env} {path : List Nat}
    (eis : envIsScope F G path) {i0 : List FItem} {c0 nx0 cnt0 k cnt1 cc1 nx1 l1 nx2 : Nat}
    {f0 fa ψ φ : Fm} {b1 b1' : List FItem} {R : FRule}
    (R0 : RulesOK F path (i0, c0, nx0, cnt0) f0)
    (ih : envIsScope F ((k, nx0, fa) :: G) (path ++ [nx0]) →
      RulesOK F (path ++ [nx0]) (b1, cc1, nx1, cnt1) ψ)
    (cs : closeSub nx0 ψ b1 cc1 nx1 = (b1', l1, nx2))
    (ok : fmAt (δ F) c0 = some f0 → isAssumptionLine (δ F) nx0 = true → fmAt (δ F) nx0 = some fa →
      fmAt (δ F) l1 = some ψ → ruleOK (δ F) φ (envFms G) R.toLemmon = true) :
    RulesOK F path (i0 ++ [.sub nx0 fa b1', .line nx2 φ R], nx2, nx2 + 1, cnt1) φ := by
  rw [show i0 ++ [FItem.sub nx0 fa b1', .line nx2 φ R] = (i0 ++ [.sub nx0 fa b1']) ++ [.line nx2 φ R]
    by simp]
  intro sub
  have s0S : ∀ fl ∈ flatItems (i0 ++ [.sub nx0 fa b1']) path, fl ∈ flatten F := fun fl h =>
    sub fl (by rw [flatItems_append]; exact List.mem_append_left _ h)
  have subS : ∀ fl ∈ flatItems [.sub nx0 fa b1'] path, fl ∈ flatten F := fun fl h =>
    s0S fl (by rw [flatItems_append]; exact List.mem_append_right _ h)
  have F0 := (R0 (fun fl h => s0S fl (by rw [flatItems_append]; exact List.mem_append_left _ h))).2
  obtain ⟨B, fmA, asl, fml⟩ := rules_sub wf eis ih cs subS
  exact rules_line wf eis (R0.lines.append (fun _ => B)) (ok F0 asl fmA fml) sub

theorem rules_oe {F : FitchProof} (wf : fitchWF F) {G : Env} {path : List Nat}
    (eis : envIsScope F G path) {i0 : List FItem}
    {c0 nx0 cnt0 k1 k2 cnt1 cc1 nx1 l1 nx1' cnt2 cc2 nx2 l2 nx2' : Nat}
    {f0 f1 f2 ψ1 ψ2 φ : Fm} {b1 b1' b2 b2' : List FItem} {R : FRule}
    (R0 : RulesOK F path (i0, c0, nx0, cnt0) f0)
    (ih1 : envIsScope F ((k1, nx0, f1) :: G) (path ++ [nx0]) →
      RulesOK F (path ++ [nx0]) (b1, cc1, nx1, cnt1) ψ1)
    (cs1 : closeSub nx0 ψ1 b1 cc1 nx1 = (b1', l1, nx1'))
    (ih2 : envIsScope F ((k2, nx1', f2) :: G) (path ++ [nx1']) →
      RulesOK F (path ++ [nx1']) (b2, cc2, nx2, cnt2) ψ2)
    (cs2 : closeSub nx1' ψ2 b2 cc2 nx2 = (b2', l2, nx2'))
    (ok : fmAt (δ F) c0 = some f0 →
      isAssumptionLine (δ F) nx0 = true → fmAt (δ F) nx0 = some f1 → fmAt (δ F) l1 = some ψ1 →
      isAssumptionLine (δ F) nx1' = true → fmAt (δ F) nx1' = some f2 → fmAt (δ F) l2 = some ψ2 →
      ruleOK (δ F) φ (envFms G) R.toLemmon = true) :
    RulesOK F path (i0 ++ [.sub nx0 f1 b1', .sub nx1' f2 b2', .line nx2' φ R], nx2', nx2' + 1, cnt2) φ := by
  rw [show i0 ++ [FItem.sub nx0 f1 b1', .sub nx1' f2 b2', .line nx2' φ R] =
    ((i0 ++ [.sub nx0 f1 b1']) ++ [.sub nx1' f2 b2']) ++ [.line nx2' φ R] by simp]
  intro sub
  have sA : ∀ fl ∈ flatItems ((i0 ++ [.sub nx0 f1 b1']) ++ [.sub nx1' f2 b2']) path, fl ∈ flatten F :=
    fun fl h => sub fl (by rw [flatItems_append]; exact List.mem_append_left _ h)
  have sB : ∀ fl ∈ flatItems (i0 ++ [.sub nx0 f1 b1']) path, fl ∈ flatten F :=
    fun fl h => sA fl (by rw [flatItems_append]; exact List.mem_append_left _ h)
  have s2 : ∀ fl ∈ flatItems [.sub nx1' f2 b2'] path, fl ∈ flatten F :=
    fun fl h => sA fl (by rw [flatItems_append]; exact List.mem_append_right _ h)
  have s1 : ∀ fl ∈ flatItems [.sub nx0 f1 b1'] path, fl ∈ flatten F :=
    fun fl h => sB fl (by rw [flatItems_append]; exact List.mem_append_right _ h)
  have F0 := (R0 (fun fl h => sB fl (by rw [flatItems_append]; exact List.mem_append_left _ h))).2
  obtain ⟨B1, fmA1, asl1, fml1⟩ := rules_sub wf eis ih1 cs1 s1
  obtain ⟨B2, fmA2, asl2, fml2⟩ := rules_sub wf eis ih2 cs2 s2
  exact rules_line wf eis ((R0.lines.append (fun _ => B1)).append (fun _ => B2))
    (ok F0 asl1 fmA1 fml1 asl2 fmA2 fml2) sub

/-- The rule check at a line, read off `derivOK`. -/
macro "ruletac" : tactic => `(tactic| first
  | (simp_all; done)
  | (simp_all <;> split <;> simp_all <;> done)
  | (simp_all <;> split at * <;> simp_all <;> done))

theorem emit_rules {F : FitchProof} (wf : fitchWF F) (base : Nat) (G : Env) (nx cnt : Nat) (d : Deriv) :
    ∀ path, derivOK d = true → envMatches G d → namesBelow base cnt d → envNamesBelow base cnt G →
      envIsScope F G path → RulesOK F path (emit base G nx cnt d) d.form := by
  induction G, nx, cnt, d using emit.induct base
  next G nx cnt φ a =>
    intro path _ em _ _ eis
    rw [emit]; intro _
    refine ⟨fun fl h => by simp [flatItems] at h, ?_⟩
    obtain ⟨e, he, ef⟩ := em (a, φ) (by simp [openAsms])
    have hl : envLine G a = e.2.1 := by simp [envLine, he]
    rw [hl, eis.2 e (List.mem_of_find?_eq_some he), ef]; rfl
  next G nx cnt φ a =>
    intro path _ em _ _ eis
    rw [emit]; intro _
    refine ⟨fun fl h => by simp [flatItems] at h, ?_⟩
    obtain ⟨e, he, ef⟩ := em (a, φ) (by simp [openAsms])
    have hl : envLine G a = e.2.1 := by simp [envLine, he]
    rw [hl, eis.2 e (List.mem_of_find?_eq_some he), ef]; rfl
  next G nx cnt φ d1 d2 i1 c1 nx1 cnt1 e1 i2 c2 nx2 cnt2 e2 ih1 ih2 =>
    intro path ok em nb en eis
    have ok' := ok
    simp only [derivOK, Bool.and_eq_true] at ok'
    have cle : cnt ≤ cnt1 := by have := emit_cnt base G nx cnt d1; rwa [e1] at this
    have R1 := ih1 path (by simp only [derivOK, Bool.and_eq_true, decide_eq_true_eq] at ok; grind) (em.mono (by simp [openAsms]; grind))
      (namesBelow_sub nb (by simp [namesD]; grind)) en eis
    have R2 := ih2 path (by simp only [derivOK, Bool.and_eq_true, decide_eq_true_eq] at ok; grind) (em.mono (by simp [openAsms]; grind))
      (namesBelow_mono (namesBelow_sub nb (by simp [namesD]; grind)) cle) (envNamesBelow_mono en cle) eis
    rw [e1] at R1; rw [e2] at R2
    simp only [emit, e1, e2]
    exact rules_two wf eis R1 R2 (fun f1 f2 => by simp only [derivOK, Bool.and_eq_true] at ok; simp only [FRule.toLemmon, ruleOK, f1, f2]; ruletac)
  next G nx cnt φ d1 d2 i1 c1 nx1 cnt1 e1 i2 c2 nx2 cnt2 e2 ih1 ih2 =>
    intro path ok em nb en eis
    have ok' := ok
    simp only [derivOK, Bool.and_eq_true] at ok'
    have cle : cnt ≤ cnt1 := by have := emit_cnt base G nx cnt d1; rwa [e1] at this
    have R1 := ih1 path (by simp only [derivOK, Bool.and_eq_true, decide_eq_true_eq] at ok; grind) (em.mono (by simp [openAsms]; grind))
      (namesBelow_sub nb (by simp [namesD]; grind)) en eis
    have R2 := ih2 path (by simp only [derivOK, Bool.and_eq_true, decide_eq_true_eq] at ok; grind) (em.mono (by simp [openAsms]; grind))
      (namesBelow_mono (namesBelow_sub nb (by simp [namesD]; grind)) cle) (envNamesBelow_mono en cle) eis
    rw [e1] at R1; rw [e2] at R2
    simp only [emit, e1, e2]
    exact rules_two wf eis R1 R2 (fun f1 f2 => by simp only [derivOK, Bool.and_eq_true] at ok; simp only [FRule.toLemmon, ruleOK, f1, f2]; ruletac)
  next G nx cnt φ d1 d2 i1 c1 nx1 cnt1 e1 i2 c2 nx2 cnt2 e2 ih1 ih2 =>
    intro path ok em nb en eis
    have ok' := ok
    simp only [derivOK, Bool.and_eq_true] at ok'
    have cle : cnt ≤ cnt1 := by have := emit_cnt base G nx cnt d1; rwa [e1] at this
    have R1 := ih1 path (by simp only [derivOK, Bool.and_eq_true, decide_eq_true_eq] at ok; grind) (em.mono (by simp [openAsms]; grind))
      (namesBelow_sub nb (by simp [namesD]; grind)) en eis
    have R2 := ih2 path (by simp only [derivOK, Bool.and_eq_true, decide_eq_true_eq] at ok; grind) (em.mono (by simp [openAsms]; grind))
      (namesBelow_mono (namesBelow_sub nb (by simp [namesD]; grind)) cle) (envNamesBelow_mono en cle) eis
    rw [e1] at R1; rw [e2] at R2
    simp only [emit, e1, e2]
    exact rules_two wf eis R1 R2 (fun f1 f2 => by simp only [derivOK, Bool.and_eq_true] at ok; simp only [FRule.toLemmon, ruleOK, f1, f2]; ruletac)
  next G nx cnt φ d1 d2 i1 c1 nx1 cnt1 e1 i2 c2 nx2 cnt2 e2 ih1 ih2 =>
    intro path ok em nb en eis
    have ok' := ok
    simp only [derivOK, Bool.and_eq_true] at ok'
    have cle : cnt ≤ cnt1 := by have := emit_cnt base G nx cnt d1; rwa [e1] at this
    have R1 := ih1 path (by simp only [derivOK, Bool.and_eq_true, decide_eq_true_eq] at ok; grind) (em.mono (by simp [openAsms]; grind))
      (namesBelow_sub nb (by simp [namesD]; grind)) en eis
    have R2 := ih2 path (by simp only [derivOK, Bool.and_eq_true, decide_eq_true_eq] at ok; grind) (em.mono (by simp [openAsms]; grind))
      (namesBelow_mono (namesBelow_sub nb (by simp [namesD]; grind)) cle) (envNamesBelow_mono en cle) eis
    rw [e1] at R1; rw [e2] at R2
    simp only [emit, e1, e2]
    exact rules_two wf eis R1 R2 (fun f1 f2 => by simp only [derivOK, Bool.and_eq_true] at ok; simp only [FRule.toLemmon, ruleOK, f1, f2]; ruletac)
  next G nx cnt φ d1 d2 i1 c1 nx1 cnt1 e1 i2 c2 nx2 cnt2 e2 ih1 ih2 =>
    intro path ok em nb en eis
    have ok' := ok
    simp only [derivOK, Bool.and_eq_true] at ok'
    have cle : cnt ≤ cnt1 := by have := emit_cnt base G nx cnt d1; rwa [e1] at this
    have R1 := ih1 path (by simp only [derivOK, Bool.and_eq_true, decide_eq_true_eq] at ok; grind) (em.mono (by simp [openAsms]; grind))
      (namesBelow_sub nb (by simp [namesD]; grind)) en eis
    have R2 := ih2 path (by simp only [derivOK, Bool.and_eq_true, decide_eq_true_eq] at ok; grind) (em.mono (by simp [openAsms]; grind))
      (namesBelow_mono (namesBelow_sub nb (by simp [namesD]; grind)) cle) (envNamesBelow_mono en cle) eis
    rw [e1] at R1; rw [e2] at R2
    simp only [emit, e1, e2]
    exact rules_two wf eis R1 R2 (fun f1 f2 => by simp only [derivOK, Bool.and_eq_true] at ok; simp only [FRule.toLemmon, ruleOK, f1, f2]; ruletac)
  next G nx cnt φ d1 i1 c1 nx1 cnt1 e1 ih1 =>
    intro path ok em nb en eis
    have ok' := ok
    simp only [derivOK, Bool.and_eq_true] at ok'
    have R1 := ih1 path (by simp only [derivOK, Bool.and_eq_true, decide_eq_true_eq] at ok; grind) (em.mono (by simp [openAsms])) (namesBelow_sub nb (by simp [namesD]; grind)) en eis
    rw [e1] at R1
    simp only [emit, e1]
    exact rules_one wf eis R1 (fun f1 => by simp only [derivOK, Bool.and_eq_true] at ok; simp only [FRule.toLemmon, ruleOK, f1]; ruletac)
  next G nx cnt φ d1 i1 c1 nx1 cnt1 e1 ih1 =>
    intro path ok em nb en eis
    have ok' := ok
    simp only [derivOK, Bool.and_eq_true] at ok'
    have R1 := ih1 path (by simp only [derivOK, Bool.and_eq_true, decide_eq_true_eq] at ok; grind) (em.mono (by simp [openAsms])) (namesBelow_sub nb (by simp [namesD]; grind)) en eis
    rw [e1] at R1
    simp only [emit, e1]
    exact rules_one wf eis R1 (fun f1 => by simp only [derivOK, Bool.and_eq_true] at ok; simp only [FRule.toLemmon, ruleOK, f1]; ruletac)
  next G nx cnt φ d1 i1 c1 nx1 cnt1 e1 ih1 =>
    intro path ok em nb en eis
    have ok' := ok
    simp only [derivOK, Bool.and_eq_true] at ok'
    have R1 := ih1 path (by simp only [derivOK, Bool.and_eq_true, decide_eq_true_eq] at ok; grind) (em.mono (by simp [openAsms])) (namesBelow_sub nb (by simp [namesD]; grind)) en eis
    rw [e1] at R1
    simp only [emit, e1]
    exact rules_one wf eis R1 (fun f1 => by simp only [derivOK, Bool.and_eq_true] at ok; simp only [FRule.toLemmon, ruleOK, f1]; ruletac)
  next G nx cnt φ d1 i1 c1 nx1 cnt1 e1 ih1 =>
    intro path ok em nb en eis
    have ok' := ok
    simp only [derivOK, Bool.and_eq_true] at ok'
    have R1 := ih1 path (by simp only [derivOK, Bool.and_eq_true, decide_eq_true_eq] at ok; grind) (em.mono (by simp [openAsms])) (namesBelow_sub nb (by simp [namesD]; grind)) en eis
    rw [e1] at R1
    simp only [emit, e1]
    exact rules_one wf eis R1 (fun f1 => by simp only [derivOK, Bool.and_eq_true] at ok; simp only [FRule.toLemmon, ruleOK, f1]; ruletac)
  next G nx cnt φ d1 i1 c1 nx1 cnt1 e1 ih1 =>
    intro path ok em nb en eis
    have ok' := ok
    simp only [derivOK, Bool.and_eq_true] at ok'
    have R1 := ih1 path (by simp only [derivOK, Bool.and_eq_true, decide_eq_true_eq] at ok; grind) (em.mono (by simp [openAsms])) (namesBelow_sub nb (by simp [namesD]; grind)) en eis
    rw [e1] at R1
    simp only [emit, e1]
    exact rules_one wf eis R1 (fun f1 => by simp only [derivOK, Bool.and_eq_true] at ok; simp only [FRule.toLemmon, ruleOK, f1]; ruletac)
  next G nx cnt φ d1 i1 c1 nx1 cnt1 e1 ih1 =>
    intro path ok em nb en eis
    have ok' := ok
    simp only [derivOK, Bool.and_eq_true] at ok'
    have R1 := ih1 path (by simp only [derivOK, Bool.and_eq_true, decide_eq_true_eq] at ok; grind) (em.mono (by simp [openAsms])) (namesBelow_sub nb (by simp [namesD]; grind)) en eis
    rw [e1] at R1
    simp only [emit, e1]
    exact rules_one wf eis R1 (fun f1 => by simp only [derivOK, Bool.and_eq_true] at ok; simp only [FRule.toLemmon, ruleOK, f1]; ruletac)
  next G nx cnt φ d1 i1 c1 nx1 cnt1 e1 ih1 =>
    intro path ok em nb en eis
    have ok' := ok
    simp only [derivOK, Bool.and_eq_true] at ok'
    have R1 := ih1 path (by simp only [derivOK, Bool.and_eq_true, decide_eq_true_eq] at ok; grind) (em.mono (by simp [openAsms])) (namesBelow_sub nb (by simp [namesD]; grind)) en eis
    rw [e1] at R1
    simp only [emit, e1]
    exact rules_one wf eis R1 (fun f1 => by simp only [derivOK, Bool.and_eq_true] at ok; simp only [FRule.toLemmon, ruleOK, f1]; ruletac)
  next G nx cnt φ d1 i1 c1 nx1 cnt1 e1 ih1 =>
    intro path ok em nb en eis
    have ok' := ok
    simp only [derivOK, Bool.and_eq_true] at ok'
    have R1 := ih1 path (by simp only [derivOK, Bool.and_eq_true, decide_eq_true_eq] at ok; grind) (em.mono (by simp [openAsms])) (namesBelow_sub nb (by simp [namesD]; grind)) en eis
    rw [e1] at R1
    simp only [emit, e1]
    exact rules_one wf eis R1 (fun f1 => by simp only [derivOK, Bool.and_eq_true] at ok; simp only [FRule.toLemmon, ruleOK, f1]; ruletac)
  next G nx cnt φ d1 i1 c1 nx1 cnt1 e1 ih1 =>
    intro path ok em nb en eis
    have ok' := ok
    simp only [derivOK, Bool.and_eq_true] at ok'
    have R1 := ih1 path (by simp only [derivOK, Bool.and_eq_true, decide_eq_true_eq] at ok; grind) (em.mono (by simp [openAsms])) (namesBelow_sub nb (by simp [namesD]; grind)) en eis
    rw [e1] at R1
    simp only [emit, e1]
    exact rules_one wf eis R1 (fun f1 => by simp only [derivOK, Bool.and_eq_true] at ok; simp only [FRule.toLemmon, ruleOK, f1]; ruletac)
  next G nx cnt φ d1 i1 c1 nx1 cnt1 e1 ih1 =>
    intro path ok em nb en eis
    have ok' := ok
    simp only [derivOK, Bool.and_eq_true] at ok'
    have R1 := ih1 path (by simp only [derivOK, Bool.and_eq_true, decide_eq_true_eq] at ok; grind) (em.mono (by simp [openAsms])) (namesBelow_sub nb (by simp [namesD]; grind)) en eis
    rw [e1] at R1
    simp only [emit, e1]
    exact rules_one wf eis R1 (fun f1 => by simp only [derivOK, Bool.and_eq_true] at ok; simp only [FRule.toLemmon, ruleOK, f1]; ruletac)
  next G nx cnt φ k fa d1 b1 cc1 nx1 cnt1 e1 b1' l1 nx2 cs ih1 =>
    intro path ok em nb en eis
    have ok' := ok
    simp only [derivOK, Bool.and_eq_true] at ok'
    have ih : envIsScope F ((k, nx, fa) :: G) (path ++ [nx]) →
        RulesOK F (path ++ [nx]) (b1, cc1, nx1, cnt1) d1.form := fun eis1 => by
      have := ih1 (path ++ [nx]) (by simp only [derivOK, Bool.and_eq_true, decide_eq_true_eq] at ok; grind) (em.discharge (by simp [openAsms]) (by simp only [derivOK, Bool.and_eq_true, decide_eq_true_eq] at ok; grind))
        (namesBelow_sub nb (by simp [namesD]; grind)) (en.cons (nb.names (by simp [namesD]; grind))) eis1
      rwa [e1] at this
    simp only [emit, e1, cs]
    exact rules_disch wf eis ih cs (fun fmA asl fml => by simp only [FRule.toLemmon, ruleOK, fmA, asl, fml]; ruletac)
  next G nx cnt φ k fa d1 b1 cc1 nx1 cnt1 e1 b1' l1 nx2 cs ih1 =>
    intro path ok em nb en eis
    have ok' := ok
    simp only [derivOK, Bool.and_eq_true] at ok'
    have ih : envIsScope F ((k, nx, fa) :: G) (path ++ [nx]) →
        RulesOK F (path ++ [nx]) (b1, cc1, nx1, cnt1) d1.form := fun eis1 => by
      have := ih1 (path ++ [nx]) (by simp only [derivOK, Bool.and_eq_true, decide_eq_true_eq] at ok; grind) (em.discharge (by simp [openAsms]) (by simp only [derivOK, Bool.and_eq_true, decide_eq_true_eq] at ok; grind))
        (namesBelow_sub nb (by simp [namesD]; grind)) (en.cons (nb.names (by simp [namesD]; grind))) eis1
      rwa [e1] at this
    simp only [emit, e1, cs]
    exact rules_disch wf eis ih cs (fun fmA asl fml => by simp only [FRule.toLemmon, ruleOK, fmA, asl, fml]; ruletac)
  next G nx cnt φ d0 k1 f1 d1 k2 f2 d2 i0 c0 nx0 cnt0 e0 b1 cc1 nx1 cnt1 e1 b1' l1 nx1' cs1
      b2 cc2 nx2 cnt2 e2 b2' l2 nx2' cs2 ih0 ih1 ih2 =>
    intro path ok em nb en eis
    have ok' := ok
    simp only [derivOK, Bool.and_eq_true] at ok'
    have c0le : cnt ≤ cnt0 := by have := emit_cnt base G nx cnt d0; rwa [e0] at this
    have c1le : cnt0 ≤ cnt1 := by have := emit_cnt base ((k1, nx0, f1) :: G) (nx0 + 1) cnt0 d1; rwa [e1] at this
    have R0 := ih0 path (by simp only [derivOK, Bool.and_eq_true, decide_eq_true_eq] at ok; grind) (em.mono (by simp [openAsms]; grind))
      (namesBelow_sub nb (by simp [namesD]; grind)) en eis
    rw [e0] at R0
    have ih1' : envIsScope F ((k1, nx0, f1) :: G) (path ++ [nx0]) →
        RulesOK F (path ++ [nx0]) (b1, cc1, nx1, cnt1) d1.form := fun eis1 => by
      have := ih1 (path ++ [nx0]) (by simp only [derivOK, Bool.and_eq_true, decide_eq_true_eq] at ok; grind) (em.discharge (by simp [openAsms]; grind) (by simp only [derivOK, Bool.and_eq_true, decide_eq_true_eq] at ok; grind))
        (namesBelow_mono (namesBelow_sub nb (by simp [namesD]; grind)) c0le)
        (envNamesBelow_mono (en.cons (nb.names (by simp [namesD]; grind))) c0le) eis1
      rwa [e1] at this
    have ih2' : envIsScope F ((k2, nx1', f2) :: G) (path ++ [nx1']) →
        RulesOK F (path ++ [nx1']) (b2, cc2, nx2, cnt2) d2.form := fun eis1 => by
      have := ih2 (path ++ [nx1']) (by simp only [derivOK, Bool.and_eq_true, decide_eq_true_eq] at ok; grind) (em.discharge (by simp [openAsms]; grind) (by simp only [derivOK, Bool.and_eq_true, decide_eq_true_eq] at ok; grind))
        (namesBelow_mono (namesBelow_sub nb (by simp [namesD]; grind)) (Nat.le_trans c0le c1le))
        (envNamesBelow_mono (en.cons (nb.names (by simp [namesD]; grind))) (Nat.le_trans c0le c1le)) eis1
      rwa [e2] at this
    simp only [emit, e0, e1, cs1, e2, cs2]
    exact rules_oe wf eis R0 ih1' cs1 ih2' cs2
      (fun fm0 asl1 fmA1 fml1 asl2 fmA2 fml2 => by
        simp only [FRule.toLemmon, ruleOK, fm0, asl1, fmA1, fml1, asl2, fmA2, fml2]; ruletac)
  next G nx cnt φ d1 i1 c1 nx1 cnt1 e1 ih1 =>
    intro path ok em nb en eis
    have ok' := ok
    simp only [derivOK, Bool.and_eq_true] at ok'
    have nb1 : namesBelow base cnt d1 := namesBelow_sub nb (fun c hc => by simp [namesD, hc])
    have R1 := ih1 path (derivOK_uniD (by simp only [derivOK, Bool.and_eq_true, decide_eq_true_eq] at ok; grind) nb1) (em.mono (by simp [uniD_openAsms, openAsms]))
      (namesBelow_uniD nb1) (envNamesBelow_mono en (le_uniCnt _ _ _ _)) eis
    rw [e1] at R1
    simp only [emit, e1]
    refine rules_one wf eis R1 (fun f1 => ?_)
    cases φ with
    | uni x p =>
        simp only [FRule.toLemmon, ruleOK, f1]
        exact uniD_genOK ok nb en
    | _ => simp at ok' 
  next G nx cnt φ d0 k f d1 i0 c0 nx0 cnt0 e0 f' b1 cc1 nx1 cnt1 e1 b1' l1 nx2 cs ih0 ih1 =>
    simp only [f'] at e1 ih1 cs
    intro path ok em nb en eis
    have ok' := ok
    simp only [derivOK, Bool.and_eq_true, decide_eq_true_eq] at ok'
    have c0le : cnt ≤ cnt0 := by have := emit_cnt base G nx cnt d0; rwa [e0] at this
    have R0 := ih0 path (by simp only [derivOK, Bool.and_eq_true, decide_eq_true_eq] at ok; grind) (em.mono (by simp [openAsms]; grind))
      (namesBelow_sub nb (by simp [namesD]; grind)) en eis
    rw [e0] at R0
    have nb1 : namesBelow base cnt0 d1 := namesBelow_mono (namesBelow_sub nb (by simp [namesD]; grind)) c0le
    have ih : envIsScope F ((k, nx0, exF base cnt0 G d0.form f φ k d0 d1) :: G) (path ++ [nx0]) →
        RulesOK F (path ++ [nx0]) (b1, cc1, nx1, cnt1) φ := fun eis1 => by
      have := ih1 (path ++ [nx0]) (derivOK_exD (by simp only [derivOK, Bool.and_eq_true, decide_eq_true_eq] at ok; grind) nb1)
        (em.discharge (by rw [exD_other]; simp [openAsms]; grind) (dischargeOK_exD (by simp only [derivOK, Bool.and_eq_true, decide_eq_true_eq] at ok; grind)))
        (namesBelow_exD nb1)
        ((envNamesBelow_mono en (Nat.le_trans c0le (le_exCnt _ _ _ _ _ _ _ _))).cons
          (exF_names (nb.names (by simp [namesD]; grind)) c0le)) eis1
      rwa [e1, form_exD (by simp only [derivOK, Bool.and_eq_true, decide_eq_true_eq] at ok; grind)] at this
    simp only [emit, e0, e1, cs]
    refine rules_ee wf eis R0 ih cs (fun fm0 asl fmA fml => ?_)
    generalize hd : d0.form = ex at fm0
    cases ex with
    | exi x p =>
        simp only [FRule.toLemmon, ruleOK, fm0, asl, fmA, fml, beq_self_eq_true, Bool.true_and]
        exact exD_witOK ok hd (namesBelow_mono nb c0le) (envNamesBelow_mono en c0le)
    | _ => simp [hd] at ok' 
  next G nx cnt φ =>
    intro path ok _ _ _ eis
    rw [emit]
    have := rules_line (pre := []) (n := nx) (cnt := cnt) (φ := φ) (R := .eqIntro) wf eis
      (fun _ fl h => by simp [flatItems] at h)
      (by simp only [derivOK] at ok; simp only [FRule.toLemmon, ruleOK]; split <;> simp_all)
    simpa [Deriv.form] using this

/-! ## (L4) -/

/-- Leaves sharing a label carry one formula.  Unfolding never produces anything else: the
formula at a label is the one the source wrote at that line. -/
def labelsConsistent (d : Deriv) : Prop :=
  ∀ nf ∈ openAsms d, ∀ mg ∈ openAsms d, nf.1 = mg.1 → nf.2 = mg.2

theorem mem_premEnv {d : Deriv} {g : Nat × Nat × Fm} (h : g ∈ premEnv d) : (g.1, g.2.2) ∈ openAsms d := by
  rw [premEnv_eq] at h
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 h
  exact mem_premList.1 (List.fst_mem_of_mem_zipIdx hq)

theorem envMatches_premEnv {d : Deriv} (lc : labelsConsistent d) : envMatches (premEnv d) d := by
  intro nf hnf
  have hl : nf.1 ∈ labels (premEnv d) := by
    rw [labels_premEnv]; exact List.mem_map_of_mem (mem_premList.2 hnf)
  obtain ⟨g, hg, hg1⟩ := List.mem_map.1 hl
  cases hf : (premEnv d).find? (fun e => e.1 == nf.1) with
  | none => have := List.find?_eq_none.1 hf g hg; simp [hg1] at this
  | some e =>
      refine ⟨e, rfl, ?_⟩
      have he := List.mem_of_find?_eq_some hf
      have e1 : e.1 = nf.1 := by simpa using List.find?_some hf
      exact lc _ (mem_premEnv he) _ hnf e1

/-- (L4) for the image of a correct derivation: every line's rule checks against Fitch's scope. -/
theorem L4_derivation {d : Deriv} (ok : derivOK d = true) (lc : labelsConsistent d) :
    ∀ fl ∈ flatten (derivationToFitch d), flineOK (derivationToFitch d) fl := by
  let G := premEnv d
  let base := maxlen (namesD d) + 1
  let its := (emit base G (G.length + 1) 0 d).1
  have F : derivationToFitch d = premLines G ++ its := rfl
  have wf := L2_L3 d
  have E : emitInv G (G.length + 1) its _ _ := emit_inv (base := base) (cnt := 0)
    (boundIn_premEnv d) (envBelow_premEnv d)
  obtain ⟨-, rng⟩ := E.1.2.2.2 []
  have flat : flatten (derivationToFitch d) = flatItems (premLines G) [] ++ flatItems its [] := by
    rw [F, flatten, flatItems_append]
  have prem : premiseLines (derivationToFitch d) = envNums G := by
    have p2 : (flatItems its []).filter (fun fl => fl.flRule == .premise) = [] := by
      rw [List.filter_eq_nil_iff]; intro fl hfl; simp [(rng fl hfl).2.2]
    have p1 : (flatItems (premLines G) []).filter (fun fl => fl.flRule == .premise) =
        flatItems (premLines G) [] := by
      rw [List.filter_eq_self]; intro fl hfl
      rw [flatItems_premLines] at hfl; obtain ⟨e, -, rfl⟩ := List.mem_map.1 hfl; rfl
    rw [premiseLines, flat, List.filter_append, p1, p2, List.append_nil, flatItems_premLines,
      List.map_map]
    rfl
  have eis : envIsScope (derivationToFitch d) G [] := by
    refine ⟨fun n => by rw [prem]; simp, fun e he => ?_⟩
    have : (⟨e.2.1, e.2.2, .premise, []⟩ : FLine) ∈ flatten (derivationToFitch d) := by
      rw [flat]; apply List.mem_append_left
      rw [flatItems_premLines]; exact List.mem_map_of_mem he
    exact (delta_lookup wf this).1
  have nb : namesBelow base 0 d := by unfold namesBelow; omega
  have en : envNamesBelow base 0 G := by
    have : maxlen (envNames G) ≤ maxlen (namesD d) := by
      apply maxlen_le; intro c hc
      simp only [envNames, envFms, List.mem_flatMap, List.mem_map] at hc
      obtain ⟨_, ⟨g, hg, rfl⟩, hc⟩ := hc
      exact maxlen_ge (names_openAsms (mem_premEnv hg) hc)
    unfold envNamesBelow; omega
  have R := emit_rules wf base G (G.length + 1) 0 d [] ok (envMatches_premEnv lc) nb en eis
  have body := (R (fun fl h => by rw [flat]; exact List.mem_append_right _ h)).1
  intro fl hfl
  rw [flat] at hfl
  rcases List.mem_append.1 hfl with h | h
  · rw [flatItems_premLines] at h
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 h
    intro _ hp; exact absurd rfl hp
  · exact body fl h

/-- The image of a correct, label-consistent derivation is a correct Fitch proof. -/
theorem derivationToFitch_correct {d : Deriv} (ok : derivOK d = true) (lc : labelsConsistent d) :
    fitchCorrect (derivationToFitch d) :=
  fitchCorrect_ruleLines (L2_L3 d) (fun fl hfl ha hp => L4_derivation ok lc fl hfl ha hp)

end LF
