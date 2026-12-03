/-
Port of LF_Delta.thy: Section 3.  Definition 3 (δ), Proposition 5 (the
dependency set lies inside the scope), Theorem 4 (the direction that holds),
Proposition 7 (the dependency column is recoverable), and the two turnstiles.
-/
import LemmonFitch.Fitch

namespace LF

/-! ## Definition 3 -/

def deltaAux : LemmonProof → List FLine → LemmonProof
  | acc, [] => acc
  | acc, fl :: fls =>
      deltaAux (acc ++ [⟨fl.flNum, fl.flFm, fl.flRule.toLemmon,
                         depsOf (depsAt acc) fl.flRule.toLemmon fl.flNum⟩]) fls

def delta (F : FitchProof) : LemmonProof := deltaAux [] (flatten F)

/-- δ, Definition 3. -/
notation "δ" => delta

/-- Fitch checks side conditions against the assumptions in scope. -/
def scopeSrc (F : FitchProof) : AsmSrc := fun E n _ => depFms E (scopeOf F n)

def fitchCorrect (F : FitchProof) : Prop :=
  fitchWF F ∧ checkFromGen (scopeSrc F) [] (δ F) = true

instance (F : FitchProof) : Decidable (fitchCorrect F) := by
  unfold fitchCorrect; exact inferInstance

/-! ## The two turnstiles -/

def Lprov (Γ : List Fm) (ψ : Fm) : Prop :=
  ∃ P, lemmonCorrect P ∧ P ≠ [] ∧ (∀ q, q ∈ openPremises P ↔ q ∈ Γ) ∧ conclusion P = some ψ

def Fprov (Γ : List Fm) (ψ : Fm) : Prop :=
  ∃ F, fitchCorrect F ∧ (∀ q, q ∈ fitchPremises F ↔ q ∈ Γ) ∧ fitchConclusion F = some ψ

infix:50 " ⊢L " => Lprov
infix:50 " ⊢F " => Fprov

/-! ## Elementary facts about lookup and the fold -/

theorem lookupLine_some {m : Nat} {l : PLine} :
    ∀ {E : LemmonProof}, lookupLine E m = some l → l.lineNumber = m ∧ l ∈ E
  | [], h => by simp [lookupLine] at h
  | l' :: ls, h => by
      unfold lookupLine at h
      split at h
      · cases h; exact ⟨by assumption, by simp⟩
      · have := lookupLine_some h; exact ⟨this.1, by simp [this.2]⟩

theorem lookupLine_mem {l : PLine} :
    ∀ {E : LemmonProof}, (E.map PLine.lineNumber).Nodup → l ∈ E → lookupLine E l.lineNumber = some l
  | [], _, h => by simp at h
  | l' :: ls, hd, h => by
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hd
      unfold lookupLine
      rcases List.mem_cons.1 h with rfl | h
      · simp
      · have hne : l'.lineNumber ≠ l.lineNumber := fun e => hd.1 ⟨l, h, e.symm⟩
        simp [hne, lookupLine_mem hd.2 h]

theorem findFL_some {m : Nat} {fl : FLine} :
    ∀ {xs : List FLine}, findFL xs m = some fl → fl.flNum = m ∧ fl ∈ xs
  | [], h => by simp [findFL] at h
  | x :: xs, h => by
      unfold findFL at h
      split at h
      · cases h; exact ⟨by assumption, by simp⟩
      · have := findFL_some h; exact ⟨this.1, by simp [this.2]⟩

theorem findFL_mem {fl : FLine} :
    ∀ {xs : List FLine}, (xs.map FLine.flNum).Nodup → fl ∈ xs → findFL xs fl.flNum = some fl
  | [], _, h => by simp at h
  | x :: xs, hd, h => by
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hd
      unfold findFL
      rcases List.mem_cons.1 h with rfl | h
      · simp
      · have hne : x.flNum ≠ fl.flNum := fun e => hd.1 ⟨fl, h, e.symm⟩
        simp [hne, findFL_mem hd.2 h]

theorem deltaAux_nums : ∀ (acc : LemmonProof) (fls : List FLine),
    (deltaAux acc fls).map PLine.lineNumber = acc.map PLine.lineNumber ++ fls.map FLine.flNum
  | acc, [] => by simp [deltaAux]
  | acc, fl :: fls => by simp [deltaAux, deltaAux_nums _ fls]

theorem delta_nums (F : FitchProof) : (δ F).map PLine.lineNumber = (flatten F).map FLine.flNum := by
  simp [delta, deltaAux_nums]

theorem deltaAux_fms : ∀ (acc : LemmonProof) (fls : List FLine),
    (deltaAux acc fls).map PLine.formula = acc.map PLine.formula ++ fls.map FLine.flFm
  | acc, [] => by simp [deltaAux]
  | acc, fl :: fls => by simp [deltaAux, deltaAux_fms _ fls]

/-! ## Structural facts about flattening -/

theorem flatItem_getLast?_isSome (it : FItem) (path : List Nat) :
    ∃ v, (flatItem it path).getLast? = some v := by
  cases h : (flatItem it path).getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.1 h) (flatItem_ne_nil it path)
  | some v => exact ⟨v, rfl⟩

theorem flatItems_getLast? {path : List Nat} :
    ∀ {its : List FItem} (it : FItem), its.getLast? = some it →
      (flatItems its path).getLast? = (flatItem it path).getLast?
  | [], _, h => by simp at h
  | [x], it, h => by simp at h; subst h; simp [flatItems]
  | x :: y :: ys, it, h => by
      have h' : (y :: ys).getLast? = some it := by simpa [List.getLast?_cons_cons] using h
      have ih := flatItems_getLast? (path := path) it h'
      rw [show flatItems (x :: y :: ys) path = flatItem x path ++ flatItems (y :: ys) path from rfl]
      rw [List.getLast?_append, ih]
      obtain ⟨v, hv⟩ := flatItem_getLast?_isSome it path
      simp [hv]

/-- Where a subproof's last line sits, and what its number is. -/
theorem subLastLine_last {a : Nat} {fa : Fm} {body : List FItem} (path : List Nat)
    (h : lastIsLineItem (.sub a fa body) = true) :
    ∃ f r, (flatItem (.sub a fa body) path).getLast? =
      some ⟨subLastLine a fa body, f, r, path ++ [a]⟩ := by
  cases hb : body.getLast? with
  | none =>
      have : body = [] := List.getLast?_eq_none_iff.1 hb
      subst this
      exact ⟨fa, .assume, by simp [flatItem, flatItems, subLastLine]⟩
  | some it =>
      cases it with
      | sub _ _ _ => simp [lastIsLineItem, hb, FItem.isLine] at h
      | line c f r =>
          have A : ∀ q : List Nat, (flatItem (.sub a fa body) q).getLast? =
              some ⟨c, f, r, q ++ [a]⟩ := by
            intro q
            have hne : flatItems body (q ++ [a]) ≠ [] := by
              intro e
              have := flatItems_getLast? (path := q ++ [a]) _ hb
              simp [e, flatItem] at this
            simp only [flatItem]
            rw [List.getLast?_cons, flatItems_getLast? _ hb]
            simp [flatItem]
          refine ⟨f, r, ?_⟩
          have hc : subLastLine a fa body = c := by simp [subLastLine, A []]
          rw [hc, A path]

mutual
/-- An assumption line lies inside its own subproof. -/
theorem flat_assume_scope_item {n : Nat} {f : Fm} {sc : List Nat} :
    ∀ (it : FItem) (path : List Nat), ⟨n, f, .assume, sc⟩ ∈ flatItem it path →
      noAssumeLinesItem it = true → n ∈ sc
  | .line m g r, path, h, hna => by
      simp [flatItem] at h
      obtain ⟨-, -, rfl, -⟩ := h
      simp [noAssumeLinesItem] at hna
  | .sub a fa body, path, h, hna => by
      simp only [flatItem, List.mem_cons, FLine.mk.injEq] at h
      rcases h with ⟨rfl, -, -, rfl⟩ | h
      · simp
      · exact flat_assume_scope_items body _ h (by simpa [noAssumeLinesItem] using hna)
theorem flat_assume_scope_items {n : Nat} {f : Fm} {sc : List Nat} :
    ∀ (its : List FItem) (path : List Nat), ⟨n, f, .assume, sc⟩ ∈ flatItems its path →
      noAssumeLinesItems its = true → n ∈ sc
  | [], _, h, _ => by simp [flatItems] at h
  | it :: its, path, h, hna => by
      simp only [noAssumeLinesItems, Bool.and_eq_true] at hna
      simp only [flatItems, List.mem_append] at h
      rcases h with h | h
      · exact flat_assume_scope_item it path h hna.1
      · exact flat_assume_scope_items its path h hna.2
end

mutual
/-- A subproof reference names an assumption line and a last line, both
belonging to the subproof, whose path extends the citing level's by the
assumption. -/
theorem subref_lines_item {a c : Nat} {P : List Nat} :
    ∀ (it : FItem) (path : List Nat), ((a, c), P) ∈ subrefsItem it path →
      lastIsLineItem it = true →
      (∃ f, ⟨a, f, .assume, P ++ [a]⟩ ∈ flatItem it path) ∧
      (∃ f r, ⟨c, f, r, P ++ [a]⟩ ∈ flatItem it path)
  | .line _ _ _, _, h, _ => by simp [subrefsItem] at h
  | .sub a' fa body, path, h, hl => by
      simp only [subrefsItem, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨⟨rfl, rfl⟩, hP⟩ | h
      · rw [hP]
        obtain ⟨f, r, hlast⟩ := subLastLine_last path hl
        refine ⟨⟨fa, by simp [flatItem]⟩, ⟨f, r, List.mem_of_getLast? hlast⟩⟩
      · have hl' : lastIsLineItems body = true := by
          simp only [lastIsLineItem, Bool.and_eq_true] at hl; exact hl.1
        obtain ⟨⟨f, hf⟩, ⟨g, r, hg⟩⟩ := subref_lines_items body _ h hl'
        exact ⟨⟨f, by simp [flatItem, hf]⟩, ⟨g, r, by simp [flatItem, hg]⟩⟩
theorem subref_lines_items {a c : Nat} {P : List Nat} :
    ∀ (its : List FItem) (path : List Nat), ((a, c), P) ∈ subrefsItems its path →
      lastIsLineItems its = true →
      (∃ f, ⟨a, f, .assume, P ++ [a]⟩ ∈ flatItems its path) ∧
      (∃ f r, ⟨c, f, r, P ++ [a]⟩ ∈ flatItems its path)
  | [], _, h, _ => by simp [subrefsItems] at h
  | it :: its, path, h, hl => by
      simp only [lastIsLineItems, Bool.and_eq_true] at hl
      simp only [subrefsItems, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨⟨f, hf⟩, ⟨g, r, hg⟩⟩ := subref_lines_item it path h hl.1
        exact ⟨⟨f, by simp [flatItems, hf]⟩, ⟨g, r, by simp [flatItems, hg]⟩⟩
      · obtain ⟨⟨f, hf⟩, ⟨g, r, hg⟩⟩ := subref_lines_items its path h hl.2
        exact ⟨⟨f, by simp [flatItems, hf]⟩, ⟨g, r, by simp [flatItems, hg]⟩⟩
end

theorem subrefs_lines {F : FitchProof} {a c : Nat} {P : List Nat} (wf : fitchWF F)
    (h : ((a, c), P) ∈ subrefs F) :
    (∃ f, ⟨a, f, .assume, P ++ [a]⟩ ∈ flatten F) ∧ (∃ f r, ⟨c, f, r, P ++ [a]⟩ ∈ flatten F) :=
  subref_lines_items F [] h wf.2.2.2.2.1

/-! ## Proposition 5 -/

theorem fitchWF_nodup {F : FitchProof} (wf : fitchWF F) : ((flatten F).map FLine.flNum).Nodup :=
  wf.1.imp (fun h => Nat.ne_of_lt h)

theorem scopePath_eq {F : FitchProof} {fl : FLine} (wf : fitchWF F) (h : fl ∈ flatten F) :
    scopePath F fl.flNum = fl.flScope := by
  simp [scopePath, findFL_mem (fitchWF_nodup wf) h]

theorem mem_scopeOf {F : FitchProof} {n x : Nat} :
    x ∈ scopeOf F n ↔ x ∈ premiseLines F ∨ x ∈ scopePath F n := by
  simp [scopeOf]

theorem scopeOf_mono {F : FitchProof} {fl fl' : FLine} (wf : fitchWF F)
    (h : fl ∈ flatten F) (h' : fl' ∈ flatten F) (hp : fl'.flScope.isPrefixOf fl.flScope = true) :
    scopeOf F fl'.flNum ⊆ scopeOf F fl.flNum := by
  intro x hx
  rw [mem_scopeOf, scopePath_eq wf h'] at hx
  rw [mem_scopeOf, scopePath_eq wf h]
  rcases hx with hx | hx
  · exact Or.inl hx
  · exact Or.inr ((List.isPrefixOf_iff_prefix.1 hp).subset hx)

theorem premise_in_scope {F : FitchProof} {fl : FLine} (h : fl ∈ flatten F)
    (hr : fl.flRule = .premise) : fl.flNum ∈ scopeOf F fl.flNum := by
  rw [mem_scopeOf]; left
  simp only [premiseLines, List.mem_map, List.mem_filter]
  exact ⟨fl, ⟨h, by simp [hr]⟩, rfl⟩

theorem assume_in_scope {F : FitchProof} {fl : FLine} (wf : fitchWF F) (h : fl ∈ flatten F)
    (hr : fl.flRule = .assume) : fl.flNum ∈ scopeOf F fl.flNum := by
  rw [mem_scopeOf, scopePath_eq wf h]; right
  obtain ⟨n, f, r, sc⟩ := fl
  simp only at hr; subst hr
  exact flat_assume_scope_items F [] h wf.2.1

theorem mem_depsOf_toLemmon {look : Nat → NSet} {r : FRule} {n x : Nat}
    (hx : x ∈ depsOf look r.toLemmon n) :
    (∃ m ∈ r.citedLines, x ∈ look m) ∨ (∃ a c, (a, c) ∈ r.citedSubs ∧ x ∈ look c ∧ x ≠ a) ∨
      ((r = .premise ∨ r = .assume) ∧ x = n) := by
  cases r <;> simp_all [FRule.toLemmon, depsOf, FRule.citedLines, FRule.citedSubs,
    Just.citedLines] <;> grind

/-- The generic step: a rule's dependency set stays inside a set containing
the dependency sets of the cited lines, those of the cited subproofs' last
lines bar their assumptions, and the line itself if it is a premise or an
assumption. -/
theorem depsOf_subset {look : Nat → NSet} {r : FRule} {n : Nat} {S : NSet}
    (hl : ∀ m ∈ r.citedLines, look m ⊆ S)
    (hs : ∀ a c, (a, c) ∈ r.citedSubs → look c ⊆ NSet.insert a S)
    (hn : r = .premise ∨ r = .assume → n ∈ S) :
    depsOf look r.toLemmon n ⊆ S := by
  intro x hx
  rcases mem_depsOf_toLemmon hx with ⟨m, hm, hx⟩ | ⟨a, c, hac, hx, hxa⟩ | ⟨hr, rfl⟩
  · exact hl m hm x hx
  · have := hs a c hac x hx
    rw [NSet.mem_insert] at this
    exact this.resolve_left hxa
  · exact hn hr

theorem depsAt_scope {F : FitchProof} {acc : LemmonProof}
    (inv : ∀ l ∈ acc, l.references ⊆ scopeOf F l.lineNumber) (m : Nat) :
    depsAt acc m ⊆ scopeOf F m := by
  unfold depsAt
  split
  · intro x hx; exact absurd hx (NSet.not_mem_empty x)
  · rename_i l hl
    obtain ⟨h1, h2⟩ := lookupLine_some hl
    rw [← h1]; exact inv l h2

theorem depsOf_scopeOf {F : FitchProof} {fl : FLine} {acc : LemmonProof} (wf : fitchWF F)
    (hfl : fl ∈ flatten F) (inv : ∀ l ∈ acc, l.references ⊆ scopeOf F l.lineNumber) :
    depsOf (depsAt acc) fl.flRule.toLemmon fl.flNum ⊆ scopeOf F fl.flNum := by
  have cok : citationOK F fl = true := List.all_eq_true.1 wf.2.2.2.2.2.2 fl hfl
  simp only [citationOK, Bool.and_eq_true, List.all_eq_true] at cok
  apply depsOf_subset
  · intro m hm
    have := (cok.1 m hm).2
    split at this
    · simp at this
    · rename_i fl' hf
      obtain ⟨hn, hmem⟩ := findFL_some hf
      subst hn
      exact fun x hx => scopeOf_mono wf hfl hmem this x (depsAt_scope inv _ x hx)
  · intro a c hac
    have hs := (cok.2 (a, c) hac).2
    have hs' : ((a, c), fl.flScope) ∈ subrefs F := by simpa using hs
    obtain ⟨-, ⟨f, r, hc⟩⟩ := subrefs_lines wf hs'
    have hsp : scopePath F c = fl.flScope ++ [a] := scopePath_eq wf hc
    intro x hx
    have hx' := depsAt_scope inv c x hx
    rw [mem_scopeOf, hsp] at hx'
    rw [NSet.mem_insert, mem_scopeOf, scopePath_eq wf hfl]
    simp only [List.mem_append, List.mem_singleton] at hx'
    rcases hx' with hx' | hx' | hx'
    · exact Or.inr (Or.inl hx')
    · exact Or.inr (Or.inr hx')
    · exact Or.inl hx'
  · rintro (h | h)
    · exact premise_in_scope hfl h
    · exact assume_in_scope wf hfl h

theorem deltaAux_scope {F : FitchProof} (wf : fitchWF F) :
    ∀ (fls : List FLine) (acc : LemmonProof), (∀ fl ∈ fls, fl ∈ flatten F) →
      (∀ l ∈ acc, l.references ⊆ scopeOf F l.lineNumber) →
      ∀ l ∈ deltaAux acc fls, l.references ⊆ scopeOf F l.lineNumber
  | [], acc, _, inv => by simpa [deltaAux] using inv
  | fl :: fls, acc, hs, inv => by
      simp only [deltaAux]
      apply deltaAux_scope wf fls
      · exact fun x hx => hs x (List.mem_cons_of_mem _ hx)
      · intro l hl
        rcases List.mem_append.1 hl with hl | hl
        · exact inv l hl
        · simp only [List.mem_singleton] at hl; subst hl
          exact depsOf_scopeOf wf (hs fl List.mem_cons_self) inv

/-- **Proposition 5.** In δ of a well-formed Fitch proof, each line's
dependency set is contained in its scope. -/
theorem proposition_5 {F : FitchProof} (wf : fitchWF F) :
    ∀ l ∈ δ F, l.references ⊆ scopeOf F l.lineNumber :=
  deltaAux_scope wf (flatten F) [] (fun _ h => h) (by simp)

/-! ## Theorem 4, the direction that holds -/

theorem depFms_mono {E : LemmonProof} {S T : NSet} (h : S ⊆ T) :
    ∀ q ∈ depFms E S, q ∈ depFms E T := by
  intro q hq
  simp only [depFms, List.mem_map, List.mem_filter, decide_eq_true_eq] at hq ⊢
  obtain ⟨l, ⟨hl, hS⟩, rfl⟩ := hq
  exact ⟨l, ⟨hl, h _ hS⟩, rfl⟩

theorem checkFromGen_weaken {A B : AsmSrc} :
    ∀ {E P : LemmonProof}, checkFromGen B E P = true →
      (∀ E' l, l ∈ P → ∀ q ∈ A E' l.lineNumber l.references, q ∈ B E' l.lineNumber l.references) →
      checkFromGen A E P = true
  | _, [], _, _ => rfl
  | E, l :: ls, h, hAB => by
      simp only [checkFromGen, Bool.and_eq_true] at h ⊢
      refine ⟨?_, checkFromGen_weaken h.2 (fun E' l' hl' => hAB E' l' (List.mem_cons_of_mem _ hl'))⟩
      have h1 := h.1
      simp only [lineOKGen, Bool.and_eq_true, decide_eq_true_eq] at h1 ⊢
      obtain ⟨⟨href, hc⟩, hr⟩ := h1
      refine ⟨⟨href, hc⟩, ?_⟩
      rw [← href] at hr ⊢
      exact ruleOK_antitone (hAB E l List.mem_cons_self) hr

/-- **Theorem 4** (forward direction): δ of a correct Fitch proof is a correct
Lemmon proof. -/
theorem theorem_4_forward {F : FitchProof} (h : fitchCorrect F) : lemmonCorrect (δ F) := by
  obtain ⟨wf, chk⟩ := h
  refine ⟨by rw [delta_nums]; exact wf.1, ?_⟩
  apply checkFromGen_weaken chk
  intro E' l hl
  exact depFms_mono (proposition_5 wf l hl)

/-! ## Proposition 7: the dependency column is redundant -/

def stripDeps (P : LemmonProof) : List (Nat × Fm × Just) :=
  P.map (fun l => (l.lineNumber, l.formula, l.justification))

def recomputeAux : LemmonProof → List (Nat × Fm × Just) → LemmonProof
  | acc, [] => acc
  | acc, (n, f, j) :: ls => recomputeAux (acc ++ [⟨n, f, j, depsOf (depsAt acc) j n⟩]) ls

def recompute (ls : List (Nat × Fm × Just)) : LemmonProof := recomputeAux [] ls

theorem recomputeAux_id {A : AsmSrc} :
    ∀ {acc P : LemmonProof}, checkFromGen A acc P = true → recomputeAux acc (stripDeps P) = acc ++ P
  | acc, [], _ => by simp [stripDeps, recomputeAux]
  | acc, l :: ls, h => by
      simp only [checkFromGen, Bool.and_eq_true, lineOKGen, decide_eq_true_eq] at h
      have hl : (⟨l.lineNumber, l.formula, l.justification,
          depsOf (depsAt acc) l.justification l.lineNumber⟩ : PLine) = l := by
        rw [← h.1.1.1]
      simp only [stripDeps, List.map_cons, recomputeAux] at ⊢
      rw [hl]
      have := recomputeAux_id h.2
      simp only [stripDeps] at this
      rw [this, List.append_assoc, List.singleton_append]

/-- **Proposition 7.** The dependency column of a correct Lemmon proof is
determined by the rest. -/
theorem proposition_7 {P : LemmonProof} (h : lemmonCorrect P) : recompute (stripDeps P) = P := by
  simpa [recompute] using recomputeAux_id h.2

/-- δ is the same recursion applied to a Fitch proof. -/
theorem delta_is_recompute (F : FitchProof) :
    δ F = recompute ((flatten F).map (fun fl => (fl.flNum, fl.flFm, fl.flRule.toLemmon))) := by
  have : ∀ fls acc, deltaAux acc fls =
      recomputeAux acc (fls.map (fun fl => (fl.flNum, fl.flFm, fl.flRule.toLemmon))) := by
    intro fls
    induction fls with
    | nil => intro acc; simp [deltaAux, recomputeAux]
    | cons fl fls ih => intro acc; simp [deltaAux, recomputeAux, ih]
  exact this _ _

end LF
