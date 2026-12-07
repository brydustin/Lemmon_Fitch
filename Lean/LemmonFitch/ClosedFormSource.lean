/-
Port of LF_Closed_Form_Source.thy: what a correct source supplies.
-/
import LemmonFitch.ClosedFormFresh

namespace LF
set_option linter.unusedSimpArgs false

/-! ## What a correct source supplies -/

theorem src_distinct {P : LemmonProof} (c : lemmonCorrect P) : (P.map PLine.lineNumber).Nodup :=
  c.1.imp (fun h => Nat.ne_of_lt h)

theorem src_lookup {P : LemmonProof} (c : lemmonCorrect P) {l : PLine} (hl : l ∈ P) :
    lookupLine P l.lineNumber = some l :=
  lookupLine_mem (src_distinct c) hl

theorem src_fmAt {P : LemmonProof} (c : lemmonCorrect P) {l : PLine} (hl : l ∈ P) :
    fmAt P l.lineNumber = some l.formula := by
  simp [fmAt, src_lookup c hl]

theorem src_cfFm {P : LemmonProof} (c : lemmonCorrect P) {l : PLine} (hl : l ∈ P) :
    (mkCtx P).cfFm l.lineNumber = l.formula := by
  simp [CFCtx.cfFm, mkCtx, src_fmAt c hl]

theorem src_srcLine {P : LemmonProof} (c : lemmonCorrect P) {l : PLine} (hl : l ∈ P) :
    (mkCtx P).srcLine l.lineNumber = l := by
  simp [CFCtx.srcLine, mkCtx, src_lookup c hl]

theorem src_depsAt {P : LemmonProof} (c : lemmonCorrect P) {l : PLine} (hl : l ∈ P) :
    depsAt P l.lineNumber = l.references := by
  simp [depsAt, src_lookup c hl]

theorem src_isAsm {P : LemmonProof} (c : lemmonCorrect P) {l : PLine} (hl : l ∈ P) :
    (mkCtx P).isAsm l.lineNumber = true ↔ l.justification = .assumption := by
  simp [CFCtx.isAsm, mkCtx, isAssumptionLine, justAt, src_lookup c hl]

theorem src_facts {P : LemmonProof} (c : lemmonCorrect P) {l : PLine} (hl : l ∈ P) :
    lineFacts P l :=
  lemmonCorrect_lineFacts c hl

theorem src_ruleOK {P : LemmonProof} (c : lemmonCorrect P) {l : PLine} (hl : l ∈ P) :
    ruleOK P l.formula (depFms P l.references) l.justification = true :=
  (src_facts c hl).2.2.2

theorem src_refs {P : LemmonProof} (c : lemmonCorrect P) {l : PLine} (hl : l ∈ P) :
    l.references = depsOf (depsAt P) l.justification l.lineNumber :=
  (src_facts c hl).2.1

theorem src_cited {P : LemmonProof} (c : lemmonCorrect P) {l : PLine} (hl : l ∈ P) {m : Nat}
    (hm : m ∈ l.justification.citedLines) : m < l.lineNumber ∧ (lookupLine P m).isSome :=
  (src_facts c hl).1 m hm

theorem mem_cfDeps {C : CFCtx} {k x : Nat} : x ∈ C.cfDeps k ↔ x ∈ depsAt C.cfP k := Iff.rfl

theorem depsOf_cited {look : Nat → NSet} {j : Just} {n x : Nat} (hj : j ≠ .assumption)
    (h : x ∈ depsOf look j n) : ∃ m ∈ j.citedLines, x ∈ look m := by
  cases j with
  | assumption => exact absurd rfl hj
  | eqIntro => simp [depsOf] at h
  | cp a c | raa a c =>
      simp only [depsOf, NSet.mem_erase] at h
      exact ⟨c, by simp [Just.citedLines], h.1⟩
  | orElim d a1 c1 a2 c2 =>
      simp only [depsOf, NSet.mem_union, NSet.mem_erase] at h
      rcases h with (h | h) | h
      · exact ⟨d, by simp [Just.citedLines], h⟩
      · exact ⟨c1, by simp [Just.citedLines], h.1⟩
      · exact ⟨c2, by simp [Just.citedLines], h.1⟩
  | existsElim m a c =>
      simp only [depsOf, NSet.mem_union, NSet.mem_erase] at h
      rcases h with h | h
      · exact ⟨m, by simp [Just.citedLines], h⟩
      · exact ⟨c, by simp [Just.citedLines], h.1⟩
  | _ =>
      simp only [depsOf, NSet.mem_sUnion, List.mem_map] at h
      obtain ⟨_, ⟨m, hm, rfl⟩, hx⟩ := h
      exact ⟨m, hm, hx⟩

/-- A line rests only on assumption lines, none later than itself. -/
theorem src_refs_asm {P : LemmonProof} (c : lemmonCorrect P) : ∀ (n : Nat) {l : PLine},
    l.lineNumber < n → l ∈ P → ∀ {a : Nat}, a ∈ l.references →
      ∃ la ∈ P, la.lineNumber = a ∧ la.justification = .assumption ∧
        la.references = NSet.single a ∧ a ≤ l.lineNumber ∧
        (l.justification ≠ .assumption → a < l.lineNumber)
  | 0, _, h, _, _, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, l, hn, hl, a, ha => by
      have refs := src_refs c hl
      by_cases hj : l.justification = .assumption
      · rw [refs, hj] at ha
        simp only [depsOf, NSet.mem_single] at ha
        subst ha
        refine ⟨l, hl, rfl, hj, ?_, Nat.le_refl _, fun h => absurd hj h⟩
        rw [refs, hj]; rfl
      · rw [refs] at ha
        obtain ⟨m, hm, am⟩ := depsOf_cited hj ha
        obtain ⟨lt, ex⟩ := src_cited c hl hm
        obtain ⟨lm, hlm⟩ := Option.isSome_iff_exists.1 ex
        obtain ⟨nm, lmP⟩ := lookupLine_some hlm
        have : a ∈ lm.references := by simpa [depsAt, hlm] using am
        obtain ⟨la, laP, h1, h2, h3, h4, _⟩ := src_refs_asm c n (by omega) lmP this
        exact ⟨la, laP, h1, h2, h3, by omega, fun _ => by omega⟩

theorem src_ref_isAsm {P : LemmonProof} (c : lemmonCorrect P) {l : PLine} (hl : l ∈ P) {a : Nat}
    (ha : a ∈ l.references) :
    (mkCtx P).isAsm a = true ∧ depsAt P a = NSet.single a ∧ (lookupLine P a).isSome := by
  obtain ⟨la, laP, rfl, hj, hr, _⟩ := src_refs_asm c (l.lineNumber + 1) (Nat.lt_succ_self _) hl ha
  exact ⟨(src_isAsm c laP).2 hj, by rw [src_depsAt c laP, hr], by simp [src_lookup c laP]⟩

theorem src_ref_fm {P : LemmonProof} (c : lemmonCorrect P) {l : PLine} (hl : l ∈ P) {a : Nat}
    (ha : a ∈ l.references) : (mkCtx P).cfFm a ∈ depFms P l.references := by
  obtain ⟨la, laP, rfl, _⟩ := src_refs_asm c (l.lineNumber + 1) (Nat.lt_succ_self _) hl ha
  rw [src_cfFm c laP]
  simp only [depFms, List.mem_map, List.mem_filter, decide_eq_true_eq]
  exact ⟨la, ⟨laP, ha⟩, rfl⟩

/-! ## Eigenvariables -/

theorem src_eigen {P : LemmonProof} (c : lemmonCorrect P) {l : PLine} (hl : l ∈ P) {x : Nm}
    (e : lineEigen P l.formula l.justification = some x) :
    x ∈ (mkCtx P).cfE ∧ ¬ l.formula.occurs x ∧
      ∀ a ∈ l.references, ¬ ((mkCtx P).cfFm a).occurs x := by
  have inE : x ∈ (mkCtx P).cfE := by
    simp only [mkCtx, mem_remdups, List.mem_filterMap]
    exact ⟨l, hl, e⟩
  have ok := src_ruleOK c hl
  have key : ¬ l.formula.occurs x ∧ arbitraryIn x (depFms P l.references) = true := by
    generalize l.formula = phi at ok e
    generalize l.justification = j at ok e
    cases j with
    | forallIntro i =>
        cases phi <;> try (simp [lineEigen] at e; done)
        rename_i v p
        cases hf : fmAt P i with
        | none => simp [lineEigen, hf] at e
        | some psi =>
            simp only [lineEigen, hf, List.head?_eq_some_iff] at e
            obtain ⟨ws, hws⟩ := e
            simp only [ruleOK, hf] at ok
            unfold genOK at ok
            have hv : v ∈ p.fvs := instWitnesses_fvs (by rw [hws]; exact List.mem_cons_self)
            simp only [hv, ite_true, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
              decide_eq_false_iff_not] at ok
            obtain ⟨b, hb, hnb, harb⟩ := ok
            have : b = x := instWitnesses_unique hb (by rw [hws]; exact List.mem_cons_self)
            subst this
            exact ⟨hnb, harb⟩
    | existsElim m a k =>
        cases hm : fmAt P m with
        | none => simp [lineEigen, hm] at e
        | some f =>
            cases f <;> try (simp [lineEigen, hm] at e; done)
            rename_i v p
            cases ha : fmAt P a with
            | none => simp [lineEigen, hm, ha] at e
            | some psi =>
                simp only [lineEigen, hm, ha, List.head?_eq_some_iff] at e
                obtain ⟨ws, hws⟩ := e
                simp only [ruleOK, hm, ha, Bool.and_eq_true] at ok
                have w := ok.2
                unfold witOK at w
                have hv : v ∈ p.fvs := instWitnesses_fvs (by rw [hws]; exact List.mem_cons_self)
                simp only [hv, ite_true, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
                  decide_eq_false_iff_not] at w
                obtain ⟨b, hb, ⟨_, hnf⟩, harb⟩ := w
                have : b = x := instWitnesses_unique hb (by rw [hws]; exact List.mem_cons_self)
                subst this
                exact ⟨hnf, harb⟩
    | _ => simp [lineEigen] at e
  refine ⟨inE, key.1, fun a ha ho => ?_⟩
  have := key.2
  simp only [arbitraryIn, List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at this
  exact this _ (src_ref_fm c hl ha) ho

/-! ## The parts of a rule -/

theorem partsOf_cite {j : Just} {i : Nat} (h : Part.cite i ∈ partsOf j) (hj : j ≠ .assumption)
    {look : Nat → NSet} {n : Nat} :
    i ∈ j.citedLines ∧ ∀ x ∈ look i, x ∈ depsOf look j n := by
  cases j with
  | assumption => exact absurd rfl hj
  | cp _ _ | raa _ _ => simp [partsOf] at h
  | orElim d a1 c1 a2 c2 =>
      simp only [partsOf, List.mem_cons, Part.cite.injEq, reduceCtorEq, List.mem_nil_iff,
        or_false, false_or] at h
      subst h
      exact ⟨by simp [Just.citedLines], fun x hx => by simp [depsOf, hx]⟩
  | existsElim m a c =>
      simp only [partsOf, List.mem_cons, Part.cite.injEq, reduceCtorEq, List.mem_nil_iff,
        or_false] at h
      subst h
      exact ⟨by simp [Just.citedLines], fun x hx => by simp [depsOf, hx]⟩
  | eqIntro => simp [partsOf, Just.citedLines] at h
  | _ =>
      simp only [partsOf, List.mem_map, Part.cite.injEq] at h
      obtain ⟨i', hi', rfl⟩ := h
      refine ⟨hi', fun x hx => ?_⟩
      simp only [depsOf, NSet.mem_sUnion, List.mem_map]
      exact ⟨_, ⟨i', hi', rfl⟩, hx⟩

theorem partsOf_sub {j : Just} {a k : Nat} (h : Part.sub a k ∈ partsOf j)
    {look : Nat → NSet} {n : Nat} {E : LemmonProof} {phi : Fm} {As : List Fm}
    (ok : ruleOK E phi As j = true) :
    k ∈ j.citedLines ∧ (∀ x ∈ look k, x ≠ a → x ∈ depsOf look j n) ∧
      isAssumptionLine E a = true := by
  cases j with
  | cp a' c | raa a' c =>
      simp only [partsOf, List.mem_singleton, Part.sub.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [ruleOK, Bool.and_eq_true] at ok
      refine ⟨by simp [Just.citedLines], fun x hx hne => by simp [depsOf, hx, hne], ?_⟩
      first | exact ok.1 | exact ok.1.1
  | orElim d a1 c1 a2 c2 =>
      simp only [ruleOK, Bool.and_eq_true] at ok
      simp only [partsOf, List.mem_cons, Part.sub.injEq, reduceCtorEq, List.mem_nil_iff,
        or_false, false_or] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨by simp [Just.citedLines], fun x hx hne => by simp [depsOf, hx, hne],
          ok.1.1.1.1⟩
      · exact ⟨by simp [Just.citedLines], fun x hx hne => by simp [depsOf, hx, hne],
          ok.1.1.1.2⟩
  | existsElim m a' c =>
      simp only [ruleOK, Bool.and_eq_true] at ok
      simp only [partsOf, List.mem_cons, Part.sub.injEq, reduceCtorEq, List.mem_nil_iff,
        or_false, false_or] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by simp [Just.citedLines], fun x hx hne => by simp [depsOf, hx, hne], ok.1.1⟩
  | _ => simp [partsOf] at h

end LF
