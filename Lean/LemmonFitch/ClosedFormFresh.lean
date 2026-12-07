/-
Port of LF_Closed_Form_Fresh.thy: the context read off a source, fresh names and
variables, renamings of eigenvariables, and the instance of a generalised closed
form.
-/
import LemmonFitch.ClosedFormScope

namespace LF
set_option linter.unusedSimpArgs false

/-! ## The context read off a source -/

def srcNames (P : LemmonProof) (a : Nm) : Prop := a ∈ P.flatMap (fun l => l.formula.names)

def srcVars (P : LemmonProof) (v : Vr) : Prop := v ∈ P.flatMap (fun l => l.formula.allVars)

theorem mem_remdups {α : Type _} [DecidableEq α] {a : α} :
    ∀ {xs : List α}, a ∈ remdups xs ↔ a ∈ xs
  | [] => by simp [remdups]
  | x :: xs => by
      unfold remdups
      split
      · rename_i h
        rw [mem_remdups, List.mem_cons]
        constructor
        · exact Or.inr
        · rintro (rfl | h')
          · exact h
          · exact h'
      · simp [mem_remdups]

theorem nodup_remdups {α : Type _} [DecidableEq α] : ∀ xs : List α, (remdups xs).Nodup
  | [] => by simp [remdups]
  | x :: xs => by
      unfold remdups
      split
      · exact nodup_remdups xs
      · rename_i h
        exact List.nodup_cons.2 ⟨fun m => h (mem_remdups.1 m), nodup_remdups xs⟩

theorem length_remdups_le {α : Type _} [DecidableEq α] : ∀ xs : List α, (remdups xs).length ≤ xs.length
  | [] => by simp [remdups]
  | x :: xs => by
      have := length_remdups_le xs
      unfold remdups; split <;> simp <;> omega

theorem fmAt_some_mem {P : LemmonProof} {k : Nat} {f : Fm} (h : fmAt P k = some f) :
    ∃ l ∈ P, l.formula = f ∧ l.lineNumber = k := by
  simp only [fmAt, Option.map_eq_some_iff] at h
  obtain ⟨l, hl, rfl⟩ := h
  obtain ⟨e, m⟩ := lookupLine_some hl
  exact ⟨l, m, rfl, e⟩

theorem names_fmAt {P : LemmonProof} {k : Nat} {f : Fm} {a : Nm} (h : fmAt P k = some f)
    (ha : f.occurs a) : srcNames P a := by
  obtain ⟨l, hl, rfl, _⟩ := fmAt_some_mem h
  exact List.mem_flatMap.2 ⟨l, hl, ha⟩

theorem names_cfFm {P : LemmonProof} {k : Nat} {a : Nm} (h : ((mkCtx P).cfFm k).occurs a) :
    srcNames P a := by
  simp only [CFCtx.cfFm, mkCtx] at h
  cases hf : fmAt P k with
  | none => simp [hf, Fm.occurs, Fm.names] at h
  | some f => rw [hf] at h; exact names_fmAt hf h

theorem allVars_cfFm {P : LemmonProof} {k : Nat} {v : Vr} (h : v ∈ ((mkCtx P).cfFm k).allVars) :
    srcVars P v := by
  simp only [CFCtx.cfFm, mkCtx] at h
  cases hf : fmAt P k with
  | none => simp [hf, Fm.allVars] at h
  | some f =>
      rw [hf] at h
      obtain ⟨l, hl, rfl, _⟩ := fmAt_some_mem hf
      exact List.mem_flatMap.2 ⟨l, hl, h⟩

theorem instWitnesses_names {x : Vr} {p q : Fm} {a : Nm} (h : a ∈ instWitnesses x p q) :
    q.occurs a := by
  unfold instWitnesses at h
  split at h
  · exact (List.mem_filter.1 h).1
  · simp at h

theorem lineEigen_names {P : LemmonProof} {phi : Fm} {j : Just} {c : Nm}
    (h : lineEigen P phi j = some c) : srcNames P c := by
  cases j with
  | forallIntro i =>
      cases phi <;> try (simp [lineEigen] at h; done)
      cases hf : fmAt P i with
      | none => simp [lineEigen, hf] at h
      | some psi =>
          simp only [lineEigen, hf, List.head?_eq_some_iff] at h
          obtain ⟨cs, e⟩ := h
          exact names_fmAt hf (instWitnesses_names (by rw [e]; exact List.mem_cons_self))
  | existsElim m a k =>
      cases hm : fmAt P m with
      | none => simp [lineEigen, hm] at h
      | some f =>
          cases f <;> try (simp [lineEigen, hm] at h; done)
          cases hf : fmAt P a with
          | none => simp [lineEigen, hm, hf] at h
          | some psi =>
              simp only [lineEigen, hm, hf, List.head?_eq_some_iff] at h
              obtain ⟨cs, e⟩ := h
              exact names_fmAt hf (instWitnesses_names (by rw [e]; exact List.mem_cons_self))
  | _ => simp [lineEigen] at h

theorem cfE_names {P : LemmonProof} {c : Nm} (h : c ∈ (mkCtx P).cfE) : srcNames P c := by
  simp only [mkCtx, mem_remdups, List.mem_filterMap] at h
  obtain ⟨l, _, e⟩ := h
  exact lineEigen_names e

/-! ## Fresh names and variables -/

theorem pre_long {P : LemmonProof} {b : Nm} (h : srcNames P b) :
    b.length < (mkCtx P).cfPre.length := by
  have := maxlen_ge h
  simp only [mkCtx, freshFor, String.length_ofList, List.length_replicate]
  omega

theorem sig_fresh {P : LemmonProof} {e : Nm} (he : e ∈ (mkCtx P).cfE) :
    ¬ srcNames P ((mkCtx P).sig e) := by
  intro h
  have := pre_long h
  simp only [CFCtx.sig, he, ite_true, String.length_append] at this
  omega

theorem sig_inj {P : LemmonProof} {b e : Nm} (hb : srcNames P b) (he : e ∈ (mkCtx P).cfE)
    (eq : (mkCtx P).sig b = (mkCtx P).sig e) : b = e := by
  by_cases hbE : b ∈ (mkCtx P).cfE
  · simp only [CFCtx.sig, hbE, he, ite_true, String.append_right_inj] at eq
    exact eq
  · simp only [CFCtx.sig, hbE, he, ite_true, ite_false] at eq
    exact absurd (eq ▸ hb) (by simpa [CFCtx.sig, he] using sig_fresh he)

theorem zv_length (C : CFCtx) (i : Nat) : (C.zv i).length = C.cfVb + 1 + i := by
  simp [CFCtx.zv, String.length_ofList]

theorem zv_inj (C : CFCtx) {i i' : Nat} (h : C.zv i = C.zv i') : i = i' := by
  have := congrArg String.length h
  rw [zv_length, zv_length] at this
  omega

theorem zv_fresh {P : LemmonProof} {x : Vr} (hx : srcVars P x) (i : Nat) : (mkCtx P).zv i ≠ x := by
  intro e
  have h1 := maxlen_ge hx
  have h2 := zv_length (mkCtx P) i
  rw [e] at h2
  simp only [mkCtx] at h2
  omega

/-! ## Renamings of eigenvariables -/

/-- A renaming that sends each eigenvariable to itself or to its fresh copy, and fixes
every other name. -/
def worldOK (C : CFCtx) (τ : Nm → Nm) : Prop :=
  ∀ b, τ b = b ∨ (b ∈ C.cfE ∧ τ b = C.sig b)

theorem worldOK_id (C : CFCtx) : worldOK C id := fun _ => Or.inl rfl

theorem worldOK_sig (C : CFCtx) : worldOK C C.sig := by
  intro b
  by_cases h : b ∈ C.cfE
  · exact Or.inr ⟨h, rfl⟩
  · exact Or.inl (by simp [CFCtx.sig, h])

theorem worldOK_upd {C : CFCtx} {τ : Nm → Nm} {c : Nm} (w : worldOK C τ) (hc : c ∈ C.cfE) :
    worldOK C (fun b => if b = c then C.sig c else τ b) := by
  intro b
  by_cases h : b = c
  · subst h; exact Or.inr ⟨hc, by simp⟩
  · simp only [h, ite_false]; exact w b

theorem worldOK_sep {P : LemmonProof} {τ : Nm → Nm} (w : worldOK (mkCtx P) τ) {b e : Nm}
    (hb : srcNames P b) (he : e ∈ (mkCtx P).cfE) (eq : τ b = (mkCtx P).sig e) : b = e := by
  rcases w b with h | ⟨_, h⟩
  · rw [h] at eq; subst eq; exact absurd hb (sig_fresh he)
  · rw [h] at eq; exact sig_inj hb he eq

theorem worldOK_inj {P : LemmonProof} {τ : Nm → Nm} (w : worldOK (mkCtx P) τ) :
    ∀ a b, srcNames P a → srcNames P b → τ a = τ b → a = b := by
  intro a b ha hb eq
  rcases w a with h | ⟨haE, h⟩
  · rcases w b with h' | ⟨hbE, h'⟩
    · rw [h, h'] at eq; exact eq
    · rw [h, h'] at eq; subst eq; exact absurd ha (sig_fresh hbE)
  · rw [h] at eq; exact (worldOK_sep w hb haE eq.symm).symm

theorem worldOK_fix {C : CFCtx} {τ : Nm → Nm} (w : worldOK C τ) {b : Nm} (hb : b ∉ C.cfE) :
    τ b = b := by
  rcases w b with h | ⟨h, _⟩
  · exact h
  · exact absurd h hb

/-! ## Instantiating the generalised closed form -/

theorem fold_genStep_uniDepth (C : CFCtx) : ∀ (L : List (Nat × Nm)) (f : Fm),
    uniDepth (L.foldl (fun g ie => C.genStep ie g) f) = L.length + uniDepth f
  | [], _ => by simp
  | ie :: L, f => by
      rw [List.foldl_cons, fold_genStep_uniDepth C L]
      simp only [CFCtx.genStep, uniDepth, uniDepth_abst, List.length_cons]
      omega

theorem length_enumerate {α : Type _} (n : Nat) (xs : List α) : (enumerate n xs).length = xs.length := by
  simp [enumerate]

theorem map_snd_enumerate {α : Type _} (n : Nat) (xs : List α) : (enumerate n xs).map Prod.snd = xs :=
  List.map_snd_zip (by simp)

theorem map_fst_enumerate {α : Type _} (n : Nat) (xs : List α) :
    (enumerate n xs).map Prod.fst = List.range' n xs.length :=
  List.map_fst_zip (by simp)

theorem closedGen_uniDepth (C : CFCtx) (k : Nat) : C.cfE.length ≤ uniDepth (C.closedGen k) := by
  simp only [CFCtx.closedGen, fold_genStep_uniDepth, length_enumerate]
  omega

theorem foldr_rn_imps (s t : Nm → Nm) (As : List Fm) (B : Fm) : ∀ L : List (Nat × Nm),
    L.foldr (fun (ie : Nat × Nm) (h : Fm) => h.rn (s ie.2) (t ie.2)) (imps As B) =
      imps (As.map (fun A => L.foldr (fun (ie : Nat × Nm) (h : Fm) => h.rn (s ie.2) (t ie.2)) A))
        (L.foldr (fun (ie : Nat × Nm) (h : Fm) => h.rn (s ie.2) (t ie.2)) B)
  | [] => by simp
  | ie :: L => by
      rw [List.foldr_cons, foldr_rn_imps s t As B L, rn_imps]
      simp [List.map_map, Function.comp_def]

theorem closedGen_inst {P : LemmonProof} {τ : Nm → Nm} (w : worldOK (mkCtx P) τ) (k : Nat) :
    instAll ((mkCtx P).closedGen k) ((mkCtx P).cfE.reverse.map τ) =
      imps (((mkCtx P).cfDeps k).map (fun a => ((mkCtx P).cfFm a).mapn τ))
        (((mkCtx P).cfFm k).mapn τ) := by
  have sndL := map_snd_enumerate 0 (mkCtx P).cfE
  have fstL := map_fst_enumerate 0 (mkCtx P).cfE
  have distE : (mkCtx P).cfE.Nodup := nodup_remdups _
  have zf : ∀ ie ∈ enumerate 0 (mkCtx P).cfE,
      (mkCtx P).zv ie.1 ∉ ((mkCtx P).closedCopy k).allVars := by
    intro ie _ hv
    simp only [CFCtx.closedCopy, allVars_imps, List.mem_map, Fm.allVars_mapn] at hv
    rcases hv with ⟨_, ⟨a, _, rfl⟩, hv⟩ | hv
    · rw [Fm.allVars_mapn] at hv; exact zv_fresh (allVars_cfFm hv) ie.1 rfl
    · exact zv_fresh (allVars_cfFm hv) ie.1 rfl
  have comm : ∀ e ∈ (enumerate 0 (mkCtx P).cfE).map Prod.snd,
      ∀ e' ∈ (enumerate 0 (mkCtx P).cfE).map Prod.snd, e ≠ e' →
        (mkCtx P).sig e' ≠ (mkCtx P).sig e ∧ τ e' ≠ (mkCtx P).sig e := by
    rw [sndL]
    intro e he e' he' ne
    have e'N := cfE_names he'
    exact ⟨fun h => ne (sig_inj e'N he h).symm, fun h => ne (worldOK_sep w e'N he h).symm⟩
  have step1 := instAll_fold_abst (zs := (mkCtx P).zv) (s := (mkCtx P).sig) (t := τ)
    (fun _ _ h => zv_inj _ h) zf (by rw [fstL]; exact List.nodup_range' ..)
    (by rw [sndL]; exact distE) comm
  rw [sndL] at step1
  have one : ∀ phi : Fm, (∀ a, phi.occurs a → srcNames P a) →
      (enumerate 0 (mkCtx P).cfE).foldr
          (fun (ie : Nat × Nm) (h : Fm) => h.rn ((mkCtx P).sig ie.2) (τ ie.2))
          (phi.mapn (mkCtx P).sig) = phi.mapn τ := by
    intro phi phiN
    rw [foldr_rn_mapn phiN (by rw [sndL]; exact fun e he => cfE_names he) (by rw [sndL]; exact distE)
      (by rw [sndL]; exact fun b e hb he h => sig_inj hb he h)
      (by rw [sndL]; exact fun b e hb he h => worldOK_sep w hb he h)]
    apply Fm.mapn_cong
    intro b _
    rw [sndL]
    by_cases hb : b ∈ (mkCtx P).cfE
    · simp [hb]
    · simp [hb, CFCtx.sig, worldOK_fix w hb]
  have cg : (mkCtx P).closedGen k = (enumerate 0 (mkCtx P).cfE).foldl
      (fun g ie => Fm.uni ((mkCtx P).zv ie.1) (g.abst ((mkCtx P).sig ie.2) ((mkCtx P).zv ie.1)))
      ((mkCtx P).closedCopy k) := rfl
  rw [cg, step1, CFCtx.closedCopy, foldr_rn_imps, one _ (fun a h => names_cfFm h), List.map_map]
  congr 1
  apply List.map_congr_left
  intro a _
  exact one _ (fun b h => names_cfFm h)

end LF
