/-
Port of LF_Closed_Form_Renaming.thy: renaming names by a function, abstracting a
name to a variable, and the transfer of a rule check to a renamed line.
-/
import LemmonFitch.ClosedForm

namespace LF
set_option linter.unusedSimpArgs false

/-! ## Renaming by a function -/

theorem Trm.names_mapn (f : Nm → Nm) (t : Trm) : (t.mapn f).names = t.names.map f := by
  cases t <;> rfl

theorem Fm.names_mapn (f : Nm → Nm) : ∀ p : Fm, (p.mapn f).names = p.names.map f
  | .atom _ ts => by
      simp [Fm.mapn, Fm.names, List.map_flatten, Function.comp_def, Trm.names_mapn]
  | .eqf t u => by simp [Fm.mapn, Fm.names, Trm.names_mapn]
  | .bot => rfl
  | .neg p => by simp [Fm.mapn, Fm.names, Fm.names_mapn f p]
  | .conj p q | .disj p q | .impl p q | .iff p q => by
      simp [Fm.mapn, Fm.names, Fm.names_mapn f p, Fm.names_mapn f q]
  | .uni _ p | .exi _ p => by simp [Fm.mapn, Fm.names, Fm.names_mapn f p]

theorem Trm.fvs_mapn (f : Nm → Nm) (t : Trm) : (t.mapn f).fvs = t.fvs := by
  cases t <;> rfl

theorem Fm.fvs_mapn (f : Nm → Nm) : ∀ p : Fm, (p.mapn f).fvs = p.fvs
  | .atom _ ts => by simp [Fm.mapn, Fm.fvs, Function.comp_def, Trm.fvs_mapn]
  | .eqf t u => by simp [Fm.mapn, Fm.fvs, Trm.fvs_mapn]
  | .bot => rfl
  | .neg p => by simp [Fm.mapn, Fm.fvs, Fm.fvs_mapn f p]
  | .conj p q | .disj p q | .impl p q | .iff p q => by
      simp [Fm.mapn, Fm.fvs, Fm.fvs_mapn f p, Fm.fvs_mapn f q]
  | .uni _ p | .exi _ p => by simp [Fm.mapn, Fm.fvs, Fm.fvs_mapn f p]

theorem Trm.vars_mapn (f : Nm → Nm) (t : Trm) : (t.mapn f).vars = t.vars := by
  cases t <;> rfl

theorem Fm.allVars_mapn (f : Nm → Nm) : ∀ p : Fm, (p.mapn f).allVars = p.allVars
  | .atom _ ts => by simp [Fm.mapn, Fm.allVars, Function.comp_def, Trm.vars_mapn]
  | .eqf t u => by simp [Fm.mapn, Fm.allVars, Trm.vars_mapn]
  | .bot => rfl
  | .neg p => by simp [Fm.mapn, Fm.allVars, Fm.allVars_mapn f p]
  | .conj p q | .disj p q | .impl p q | .iff p q => by
      simp [Fm.mapn, Fm.allVars, Fm.allVars_mapn f p, Fm.allVars_mapn f q]
  | .uni _ p | .exi _ p => by simp [Fm.mapn, Fm.allVars, Fm.allVars_mapn f p]

theorem Trm.mapn_inst (f : Nm → Nm) (x : Vr) (a : Nm) (t : Trm) :
    (t.inst x a).mapn f = (t.mapn f).inst x (f a) := by
  cases t with
  | nm b => rfl
  | vr y => by_cases h : x = y <;> simp [Trm.inst, Trm.mapn, h]

theorem Fm.mapn_inst (f : Nm → Nm) (x : Vr) (a : Nm) :
    ∀ p : Fm, (p.inst x a).mapn f = (p.mapn f).inst x (f a)
  | .atom _ ts => by simp [Fm.mapn, Fm.inst, Function.comp_def, Trm.mapn_inst]
  | .eqf t u => by simp [Fm.mapn, Fm.inst, Trm.mapn_inst]
  | .bot => rfl
  | .neg p => by simp [Fm.mapn, Fm.inst, Fm.mapn_inst f x a p]
  | .conj p q | .disj p q | .impl p q | .iff p q => by
      simp [Fm.mapn, Fm.inst, Fm.mapn_inst f x a p, Fm.mapn_inst f x a q]
  | .uni y p | .exi y p => by
      by_cases h : x = y <;> simp [Fm.mapn, Fm.inst, h, Fm.mapn_inst f x a p]

theorem Fm.mapn_cong {f g : Nm → Nm} : ∀ {p : Fm}, (∀ a, p.occurs a → f a = g a) →
    p.mapn f = p.mapn g
  | .atom _ ts, h => by
      simp only [Fm.mapn, Fm.atom.injEq, true_and]
      apply List.map_congr_left
      intro t ht
      cases t with
      | nm b =>
          simp only [Trm.mapn, Trm.nm.injEq]
          exact h b (by simp only [Fm.occurs, Fm.names, List.mem_flatten, List.mem_map]
                        exact ⟨_, ⟨_, ht, rfl⟩, by simp [Trm.names]⟩)
      | vr _ => rfl
  | .eqf t u, h => by
      cases t <;> cases u <;> simp_all [Fm.mapn, Trm.mapn, Fm.occurs, Fm.names, Trm.names]
  | .bot, _ => rfl
  | .neg p, h => by simp only [Fm.mapn, Fm.mapn_cong (p := p) h]
  | .conj p q, h | .disj p q, h | .impl p q, h | .iff p q, h => by
      simp only [Fm.occurs, Fm.names, List.mem_append] at h
      simp only [Fm.mapn, Fm.mapn_cong (p := p) (fun a ha => h a (Or.inl ha)),
        Fm.mapn_cong (p := q) (fun a ha => h a (Or.inr ha))]
  | .uni _ p, h | .exi _ p, h => by simp only [Fm.mapn, Fm.mapn_cong (p := p) h]

theorem Fm.mapn_ident : ∀ p : Fm, p.mapn (fun a => a) = p
  | .atom _ ts => by
      simp only [Fm.mapn, Fm.atom.injEq, true_and]
      exact List.map_eq_self' (fun t _ => by cases t <;> rfl)
  | .eqf t u => by cases t <;> cases u <;> rfl
  | .bot => rfl
  | .neg p => by simp only [Fm.mapn, Fm.mapn_ident p]
  | .conj p q | .disj p q | .impl p q | .iff p q => by
      simp only [Fm.mapn, Fm.mapn_ident p, Fm.mapn_ident q]
  | .uni _ p | .exi _ p => by simp only [Fm.mapn, Fm.mapn_ident p]

@[simp] theorem Fm.mapn_id (p : Fm) : p.mapn id = p := Fm.mapn_ident p

theorem Trm.mapn_comp (f g : Nm → Nm) (t : Trm) : (t.mapn g).mapn f = t.mapn (fun a => f (g a)) := by
  cases t <;> rfl

theorem Fm.mapn_comp (f g : Nm → Nm) :
    ∀ p : Fm, (p.mapn g).mapn f = p.mapn (fun a => f (g a))
  | .atom _ ts => by simp [Fm.mapn, Function.comp_def, Trm.mapn_comp]
  | .eqf t u => by simp [Fm.mapn, Trm.mapn_comp]
  | .bot => rfl
  | .neg p => by simp [Fm.mapn, Fm.mapn_comp f g p]
  | .conj p q | .disj p q | .impl p q | .iff p q => by
      simp [Fm.mapn, Fm.mapn_comp f g p, Fm.mapn_comp f g q]
  | .uni _ p | .exi _ p => by simp [Fm.mapn, Fm.mapn_comp f g p]

theorem Fm.occurs_mapn {f : Nm → Nm} {b : Nm} {p : Fm} :
    (p.mapn f).occurs b ↔ ∃ a, p.occurs a ∧ f a = b := by
  simp [Fm.occurs, Fm.names_mapn]

theorem Trm.rn_mapn (a b : Nm) (t : Trm) : t.rn a b = t.mapn (fun c => if c = a then b else c) := by
  cases t <;> rfl

theorem Fm.rn_mapn (a b : Nm) :
    ∀ p : Fm, p.rn a b = p.mapn (fun c => if c = a then b else c)
  | .atom _ ts => by simp [Fm.rn, Fm.mapn, Trm.rn_mapn]
  | .eqf t u => by simp [Fm.rn, Fm.mapn, Trm.rn_mapn]
  | .bot => rfl
  | .neg p => by simp [Fm.rn, Fm.mapn, Fm.rn_mapn a b p]
  | .conj p q | .disj p q | .impl p q | .iff p q => by
      simp [Fm.rn, Fm.mapn, Fm.rn_mapn a b p, Fm.rn_mapn a b q]
  | .uni _ p | .exi _ p => by simp [Fm.rn, Fm.mapn, Fm.rn_mapn a b p]

@[simp] theorem Fm.allVars_rn (a b : Nm) (p : Fm) : (p.rn a b).allVars = p.allVars := by
  rw [Fm.rn_mapn, Fm.allVars_mapn]

/-! ## Abstraction of a name to a variable -/

theorem Trm.names_abst {a b : Nm} {z : Vr} (t : Trm) :
    b ∈ (t.abst a z).names ↔ b ∈ t.names ∧ b ≠ a := by
  cases t with
  | nm c => by_cases h : c = a <;> simp [Trm.abst, Trm.names, h] <;> grind
  | vr _ => simp [Trm.abst, Trm.names]

theorem Trm.fvs_abst {a : Nm} {z : Vr} (t : Trm) (hz : z ∉ t.vars) :
    z ∈ (t.abst a z).fvs ↔ a ∈ t.names := by
  cases t with
  | nm c => by_cases h : c = a <;> simp [Trm.abst, Trm.names, Trm.fvs, h] <;> grind
  | vr y => simp_all [Trm.abst, Trm.names, Trm.fvs, Trm.vars]

theorem Trm.vars_abst {a : Nm} {z v : Vr} (t : Trm) (h : v ∈ (t.abst a z).vars) :
    v = z ∨ v ∈ t.vars := by
  cases t with
  | nm c => by_cases hc : c = a <;> simp_all [Trm.abst, Trm.vars]
  | vr y => exact Or.inr (by simpa [Trm.abst] using h)

theorem Trm.inst_abst {a : Nm} {z : Vr} {s : Nm} (t : Trm) (hz : z ∉ t.vars) :
    (t.abst a z).inst z s = t.rn a s := by
  cases t with
  | nm c => by_cases h : c = a <;> simp [Trm.abst, Trm.inst, Trm.rn, h]
  | vr y =>
      have : z ≠ y := by simpa [Trm.vars] using hz
      simp [Trm.abst, Trm.inst, Trm.rn, this]

theorem Trm.rn_abst_commute {a b c : Nm} {z : Vr} (hab : a ≠ b) (hcb : c ≠ b) (t : Trm) :
    (t.abst b z).rn a c = (t.rn a c).abst b z := by
  cases t with
  | nm d => by_cases h1 : d = b <;> by_cases h2 : d = a <;> simp_all [Trm.abst, Trm.rn]
  | vr _ => rfl

theorem Trm.abst_notoccurs {a : Nm} {z : Vr} (t : Trm) (h : a ∉ t.names) : t.abst a z = t := by
  cases t with
  | nm c =>
      have : c ≠ a := by simp_all [Trm.names]; grind
      simp [Trm.abst, this]
  | vr _ => rfl

theorem Fm.occurs_abst {a b : Nm} {z : Vr} :
    ∀ {p : Fm}, (p.abst a z).occurs b ↔ p.occurs b ∧ b ≠ a
  | .atom _ ts => by
      simp only [Fm.occurs, Fm.abst, Fm.names, List.map_map, List.mem_flatten, List.mem_map,
        Function.comp_def]
      constructor
      · rintro ⟨_, ⟨t, ht, rfl⟩, hb⟩
        exact ⟨⟨_, ⟨t, ht, rfl⟩, ((Trm.names_abst t).1 hb).1⟩, ((Trm.names_abst t).1 hb).2⟩
      · rintro ⟨⟨_, ⟨t, ht, rfl⟩, hb⟩, hne⟩
        exact ⟨_, ⟨t, ht, rfl⟩, (Trm.names_abst t).2 ⟨hb, hne⟩⟩
  | .eqf t u => by
      simp only [Fm.occurs, Fm.abst, Fm.names, List.mem_append, Trm.names_abst]
      grind
  | .bot => by simp [Fm.occurs, Fm.abst, Fm.names]
  | .neg p => by simpa [Fm.occurs, Fm.abst, Fm.names] using Fm.occurs_abst (p := p)
  | .conj p q | .disj p q | .impl p q | .iff p q => by
      have hp := Fm.occurs_abst (a := a) (b := b) (z := z) (p := p)
      have hq := Fm.occurs_abst (a := a) (b := b) (z := z) (p := q)
      simp only [Fm.occurs] at hp hq
      simp only [Fm.occurs, Fm.abst, Fm.names, List.mem_append, hp, hq]
      grind
  | .uni _ p | .exi _ p => by simpa [Fm.occurs, Fm.abst, Fm.names] using Fm.occurs_abst (p := p)

theorem Fm.fvs_abst_iff {a : Nm} {z : Vr} :
    ∀ {p : Fm}, z ∉ p.allVars → (z ∈ (p.abst a z).fvs ↔ p.occurs a)
  | .atom _ ts, hz => by
      simp only [Fm.allVars, List.mem_flatten, List.mem_map, not_exists, not_and] at hz
      simp only [Fm.occurs, Fm.abst, Fm.fvs, Fm.names, List.map_map, List.mem_flatten,
        List.mem_map, Function.comp_def]
      constructor
      · rintro ⟨_, ⟨t, ht, rfl⟩, hv⟩
        exact ⟨_, ⟨t, ht, rfl⟩, (Trm.fvs_abst t (fun h => hz _ ⟨t, ht, rfl⟩ h)).1 hv⟩
      · rintro ⟨_, ⟨t, ht, rfl⟩, hb⟩
        exact ⟨_, ⟨t, ht, rfl⟩, (Trm.fvs_abst t (fun h => hz _ ⟨t, ht, rfl⟩ h)).2 hb⟩
  | .eqf t u, hz => by
      simp only [Fm.allVars, List.mem_append, not_or] at hz
      simp only [Fm.occurs, Fm.abst, Fm.fvs, Fm.names, List.mem_append, Trm.fvs_abst t hz.1,
        Trm.fvs_abst u hz.2]
  | .bot, _ => by simp [Fm.occurs, Fm.abst, Fm.fvs, Fm.names]
  | .neg p, hz => by simpa [Fm.occurs, Fm.abst, Fm.fvs, Fm.names] using Fm.fvs_abst_iff (p := p) hz
  | .conj p q, hz | .disj p q, hz | .impl p q, hz | .iff p q, hz => by
      simp only [Fm.allVars, List.mem_append, not_or] at hz
      have hp := Fm.fvs_abst_iff (a := a) (p := p) hz.1
      have hq := Fm.fvs_abst_iff (a := a) (p := q) hz.2
      simp only [Fm.occurs] at hp hq
      simp only [Fm.occurs, Fm.abst, Fm.fvs, Fm.names, List.mem_append, hp, hq]
  | .uni y p, hz | .exi y p, hz => by
      simp only [Fm.allVars, List.mem_cons, not_or] at hz
      have hp := Fm.fvs_abst_iff (a := a) (p := p) hz.2
      simp only [Fm.occurs] at hp
      simp only [Fm.occurs, Fm.abst, Fm.fvs, Fm.names, List.mem_filter, hp, hz.1, ne_eq,
        decide_true, and_true, not_false_eq_true]

theorem Fm.allVars_abst {a : Nm} {z v : Vr} :
    ∀ {p : Fm}, v ∈ (p.abst a z).allVars → v = z ∨ v ∈ p.allVars
  | .atom _ ts, h => by
      simp only [Fm.abst, Fm.allVars, List.map_map, List.mem_flatten, List.mem_map,
        Function.comp_def] at h ⊢
      obtain ⟨_, ⟨t, ht, rfl⟩, hv⟩ := h
      rcases Trm.vars_abst t hv with h | h
      · exact Or.inl h
      · exact Or.inr ⟨_, ⟨_, ht, rfl⟩, h⟩
  | .eqf t u, h => by
      simp only [Fm.abst, Fm.allVars, List.mem_append] at h ⊢
      rcases h with h | h
      · rcases Trm.vars_abst t h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · rcases Trm.vars_abst u h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
  | .bot, h => by simp [Fm.abst, Fm.allVars] at h
  | .neg p, h => by
      simpa [Fm.allVars] using Fm.allVars_abst (p := p) (by simpa [Fm.abst, Fm.allVars] using h)
  | .conj p q, h | .disj p q, h | .impl p q, h | .iff p q, h => by
      simp only [Fm.abst, Fm.allVars, List.mem_append] at h ⊢
      rcases h with h | h
      · rcases Fm.allVars_abst h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · rcases Fm.allVars_abst h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
  | .uni y p, h | .exi y p, h => by
      simp only [Fm.abst, Fm.allVars, List.mem_cons] at h ⊢
      rcases h with h | h
      · exact Or.inr (Or.inl h)
      · rcases Fm.allVars_abst h with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h)

/-- Instantiating an abstraction renames. -/
theorem Fm.inst_abst {a : Nm} {z : Vr} {t : Nm} :
    ∀ {p : Fm}, z ∉ p.allVars → (p.abst a z).inst z t = p.rn a t
  | .atom _ ts, hz => by
      simp only [Fm.allVars, List.mem_flatten, List.mem_map, not_exists, not_and] at hz
      simp only [Fm.abst, Fm.inst, Fm.rn, List.map_map, Fm.atom.injEq, true_and]
      apply List.map_congr_left
      intro u hu
      exact Trm.inst_abst u (fun h => hz _ ⟨u, hu, rfl⟩ h)
  | .eqf u v, hz => by
      simp only [Fm.allVars, List.mem_append, not_or] at hz
      simp only [Fm.abst, Fm.inst, Fm.rn, Trm.inst_abst u hz.1, Trm.inst_abst v hz.2]
  | .bot, _ => rfl
  | .neg p, hz => by simp only [Fm.abst, Fm.inst, Fm.rn, Fm.inst_abst (p := p) hz]
  | .conj p q, hz | .disj p q, hz | .impl p q, hz | .iff p q, hz => by
      simp only [Fm.allVars, List.mem_append, not_or] at hz
      simp only [Fm.abst, Fm.inst, Fm.rn, Fm.inst_abst hz.1, Fm.inst_abst hz.2]
  | .uni y p, hz | .exi y p, hz => by
      simp only [Fm.allVars, List.mem_cons, not_or] at hz
      simp only [Fm.abst, Fm.inst, Fm.rn, hz.1, ite_false, Fm.inst_abst hz.2]

theorem Fm.inst_abst_self {a : Nm} {z : Vr} {p : Fm} (hz : z ∉ p.allVars) :
    (p.abst a z).inst z a = p := by
  rw [Fm.inst_abst hz, Fm.rn_self]

theorem Fm.rn_abst_commute {a b c : Nm} {z : Vr} (hab : a ≠ b) (hcb : c ≠ b) :
    ∀ p : Fm, (p.abst b z).rn a c = (p.rn a c).abst b z
  | .atom _ ts => by
      simp only [Fm.abst, Fm.rn, List.map_map, Fm.atom.injEq, true_and]
      apply List.map_congr_left
      intro u _
      exact Trm.rn_abst_commute hab hcb u
  | .eqf u v => by simp only [Fm.abst, Fm.rn, Trm.rn_abst_commute hab hcb]
  | .bot => rfl
  | .neg p => by simp only [Fm.abst, Fm.rn, Fm.rn_abst_commute hab hcb p]
  | .conj p q | .disj p q | .impl p q | .iff p q => by
      simp only [Fm.abst, Fm.rn, Fm.rn_abst_commute hab hcb p, Fm.rn_abst_commute hab hcb q]
  | .uni _ p | .exi _ p => by simp only [Fm.abst, Fm.rn, Fm.rn_abst_commute hab hcb p]

theorem Fm.abst_notoccurs {a : Nm} {z : Vr} : ∀ {f : Fm}, ¬ f.occurs a → f.abst a z = f
  | .atom _ ts, h => by
      simp only [Fm.abst, Fm.atom.injEq, true_and]
      apply List.map_eq_self'
      intro t ht
      exact Trm.abst_notoccurs t (fun e => h (by
        simp only [Fm.occurs, Fm.names, List.mem_flatten, List.mem_map]
        exact ⟨_, ⟨_, ht, rfl⟩, e⟩))
  | .eqf t u, h => by
      simp only [Fm.occurs, Fm.names, List.mem_append, not_or] at h
      simp only [Fm.abst, Trm.abst_notoccurs t h.1, Trm.abst_notoccurs u h.2]
  | .bot, _ => rfl
  | .neg p, h => by simp only [Fm.abst, Fm.abst_notoccurs (f := p) h]
  | .conj p q, h | .disj p q, h | .impl p q, h | .iff p q, h => by
      simp only [Fm.occurs, Fm.names, List.mem_append, not_or] at h
      simp only [Fm.abst, Fm.abst_notoccurs h.1, Fm.abst_notoccurs h.2]
  | .uni _ p, h | .exi _ p, h => by simp only [Fm.abst, Fm.abst_notoccurs (f := p) h]

/-! ## The witness of an instance is unique -/

theorem Trm.inst_witness_unique {x : Vr} {a b : Nm} {t : Trm} (hx : x ∈ t.fvs)
    (h : t.inst x a = t.inst x b) : a = b := by
  cases t with
  | nm _ => simp [Trm.fvs] at hx
  | vr y =>
      simp only [Trm.fvs, List.mem_singleton] at hx; subst hx
      simpa [Trm.inst] using h

theorem Fm.inst_witness_unique {x : Vr} {a b : Nm} :
    ∀ {p : Fm}, x ∈ p.fvs → p.inst x a = p.inst x b → a = b
  | .atom _ ts, hx, h => by
      simp only [Fm.fvs, List.mem_flatten, List.mem_map] at hx
      obtain ⟨_, ⟨t, ht, rfl⟩, hxt⟩ := hx
      simp only [Fm.inst, Fm.atom.injEq, true_and, List.map_inj_left] at h
      exact Trm.inst_witness_unique hxt (h t ht)
  | .eqf t u, hx, h => by
      simp only [Fm.fvs, List.mem_append] at hx
      simp only [Fm.inst, Fm.eqf.injEq] at h
      rcases hx with hx | hx
      · exact Trm.inst_witness_unique hx h.1
      · exact Trm.inst_witness_unique hx h.2
  | .bot, hx, _ => by simp [Fm.fvs] at hx
  | .neg p, hx, h => by
      simp only [Fm.inst, Fm.neg.injEq] at h; exact Fm.inst_witness_unique (p := p) hx h
  | .conj p q, hx, h | .disj p q, hx, h | .impl p q, hx, h | .iff p q, hx, h => by
      simp only [Fm.fvs, List.mem_append] at hx
      simp only [Fm.inst, Fm.conj.injEq, Fm.disj.injEq, Fm.impl.injEq, Fm.iff.injEq] at h
      rcases hx with hx | hx
      · exact Fm.inst_witness_unique hx h.1
      · exact Fm.inst_witness_unique hx h.2
  | .uni y p, hx, h | .exi y p, hx, h => by
      simp only [Fm.fvs, List.mem_filter, decide_eq_true_eq] at hx
      simp only [Fm.inst, hx.2, ite_false, Fm.uni.injEq, Fm.exi.injEq, true_and] at h
      exact Fm.inst_witness_unique hx.1 h

theorem instWitnesses_fvs {x : Vr} {p q : Fm} {a : Nm} (h : a ∈ instWitnesses x p q) :
    x ∈ p.fvs := by
  unfold instWitnesses at h
  split at h
  · assumption
  · simp at h

theorem instWitnesses_unique {x : Vr} {p q : Fm} {a b : Nm}
    (ha : a ∈ instWitnesses x p q) (hb : b ∈ instWitnesses x p q) : a = b :=
  Fm.inst_witness_unique (instWitnesses_fvs ha)
    ((instWitnesses_sound ha).trans (instWitnesses_sound hb).symm)

/-! ## The rule checks survive renaming -/

theorem eqsubT_mapn {f : Nm → Nm} {a b : Nm} {t u : Trm} (h : eqsubT a b t u = true) :
    eqsubT (f a) (f b) (t.mapn f) (u.mapn f) = true := by
  cases t <;> cases u <;> simp_all [eqsubT, Trm.mapn] <;> grind

theorem eqsubTs_mapn {f : Nm → Nm} {a b : Nm} :
    ∀ {ts us : List Trm}, eqsubTs a b ts us = true →
      eqsubTs (f a) (f b) (ts.map (Trm.mapn f)) (us.map (Trm.mapn f)) = true
  | [], [], _ => rfl
  | t :: ts, u :: us, h => by
      simp only [eqsubTs, Bool.and_eq_true, List.map_cons] at h ⊢
      exact ⟨eqsubT_mapn h.1, eqsubTs_mapn h.2⟩
  | [], _ :: _, h | _ :: _, [], h => by simp [eqsubTs] at h

theorem eqsub_mapn {f : Nm → Nm} {a b : Nm} :
    ∀ {p q : Fm}, eqsub a b p q = true → eqsub (f a) (f b) (p.mapn f) (q.mapn f) = true
  | .atom P ts, .atom Q us, h => by
      simp only [eqsub, Bool.and_eq_true, decide_eq_true_eq, Fm.mapn] at h ⊢
      exact ⟨h.1, eqsubTs_mapn h.2⟩
  | .eqf t u, .eqf t' u', h => by
      simp only [eqsub, Bool.and_eq_true, Fm.mapn] at h ⊢
      exact ⟨eqsubT_mapn h.1, eqsubT_mapn h.2⟩
  | .bot, .bot, _ => rfl
  | .neg p, .neg p', h => by simp only [eqsub, Fm.mapn] at h ⊢; exact eqsub_mapn h
  | .conj p q, .conj p' q', h | .disj p q, .disj p' q', h
  | .impl p q, .impl p' q', h | .iff p q, .iff p' q', h => by
      simp only [eqsub, Bool.and_eq_true, Fm.mapn] at h ⊢
      exact ⟨eqsub_mapn h.1, eqsub_mapn h.2⟩
  | .uni x p, .uni y p', h | .exi x p, .exi y p', h => by
      simp only [eqsub, Bool.and_eq_true, decide_eq_true_eq, Fm.mapn] at h ⊢
      exact ⟨h.1, eqsub_mapn h.2⟩
  | .atom .., .eqf .., h | .atom .., .bot, h | .atom .., .neg _, h | .atom .., .conj .., h
  | .atom .., .disj .., h | .atom .., .impl .., h | .atom .., .iff .., h | .atom .., .uni .., h
  | .atom .., .exi .., h | .eqf .., .atom .., h | .eqf .., .bot, h | .eqf .., .neg _, h
  | .eqf .., .conj .., h | .eqf .., .disj .., h | .eqf .., .impl .., h | .eqf .., .iff .., h
  | .eqf .., .uni .., h | .eqf .., .exi .., h | .bot, .atom .., h | .bot, .eqf .., h
  | .bot, .neg _, h | .bot, .conj .., h | .bot, .disj .., h | .bot, .impl .., h
  | .bot, .iff .., h | .bot, .uni .., h | .bot, .exi .., h | .neg _, .atom .., h
  | .neg _, .eqf .., h | .neg _, .bot, h | .neg _, .conj .., h | .neg _, .disj .., h
  | .neg _, .impl .., h | .neg _, .iff .., h | .neg _, .uni .., h | .neg _, .exi .., h
  | .conj .., .atom .., h | .conj .., .eqf .., h | .conj .., .bot, h | .conj .., .neg _, h
  | .conj .., .disj .., h | .conj .., .impl .., h | .conj .., .iff .., h | .conj .., .uni .., h
  | .conj .., .exi .., h | .disj .., .atom .., h | .disj .., .eqf .., h | .disj .., .bot, h
  | .disj .., .neg _, h | .disj .., .conj .., h | .disj .., .impl .., h | .disj .., .iff .., h
  | .disj .., .uni .., h | .disj .., .exi .., h | .impl .., .atom .., h | .impl .., .eqf .., h
  | .impl .., .bot, h | .impl .., .neg _, h | .impl .., .conj .., h | .impl .., .disj .., h
  | .impl .., .iff .., h | .impl .., .uni .., h | .impl .., .exi .., h | .iff .., .atom .., h
  | .iff .., .eqf .., h | .iff .., .bot, h | .iff .., .neg _, h | .iff .., .conj .., h
  | .iff .., .disj .., h | .iff .., .impl .., h | .iff .., .uni .., h | .iff .., .exi .., h
  | .uni .., .atom .., h | .uni .., .eqf .., h | .uni .., .bot, h | .uni .., .neg _, h
  | .uni .., .conj .., h | .uni .., .disj .., h | .uni .., .impl .., h | .uni .., .iff .., h
  | .uni .., .exi .., h | .exi .., .atom .., h | .exi .., .eqf .., h | .exi .., .bot, h
  | .exi .., .neg _, h | .exi .., .conj .., h | .exi .., .disj .., h | .exi .., .impl .., h
  | .exi .., .iff .., h | .exi .., .uni .., h => by simp [eqsub] at h

theorem instWitnesses_mapn {f : Nm → Nm} {x : Vr} {p q : Fm} {a : Nm}
    (h : a ∈ instWitnesses x p q) : f a ∈ instWitnesses x (p.mapn f) (q.mapn f) := by
  have hx := instWitnesses_fvs h
  have e := instWitnesses_sound h
  apply instWitnesses_complete (by rw [Fm.fvs_mapn]; exact hx)
  rw [← Fm.mapn_inst, e]

theorem instOK_mapn {f : Nm → Nm} {x : Vr} {p q : Fm} (h : instOK x p q = true) :
    instOK x (p.mapn f) (q.mapn f) = true := by
  unfold instOK at h ⊢
  rw [Fm.fvs_mapn]
  split at h
  · rename_i hx
    simp only [hx, ite_true, Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem] at h ⊢
    obtain ⟨a, ha⟩ := h
    exact ⟨f a, instWitnesses_mapn ha⟩
  · rename_i hx
    simp only [hx, ite_false, decide_eq_true_eq] at h ⊢
    rw [h]

/-- The positions at which a discharging rule cites an assumption. -/
def headPos : Just → List Nat
  | .cp _ _ | .raa _ _ => [0]
  | .orElim _ _ _ _ _ => [1, 3]
  | .existsElim _ _ _ => [1]
  | _ => []

/-- A rule check transfers to a renamed copy of the line that cites, at each
position, a line carrying the renamed formula, provided the renaming is injective
and keeps the eigenvariable out of the new assumptions. -/
theorem ruleOK_transfer {P E : LemmonProof} {phi : Fm} {As Bs : List Fm} {j : Just}
    {rs : List Nat} {τ : Nm → Nm} {N : Nm → Prop}
    (ok : ruleOK P phi As j = true)
    (fms : ∀ k < j.citedLines.length,
      fmAt E (rs.getD k 0) = (fmAt P (j.citedLines.getD k 0)).map (Fm.mapn τ))
    (hd : ∀ k ∈ headPos j, isAssumptionLine E (rs.getD k 0) = true)
    (inj : ∀ a b, N a → N b → τ a = τ b → a = b)
    (Nphi : ∀ a, phi.occurs a → N a)
    (Ncited : ∀ i ∈ j.citedLines, ∀ f, fmAt P i = some f → ∀ a, f.occurs a → N a)
    (eig : ∀ c, lineEigen P phi j = some c → arbitraryIn (τ c) Bs = true) :
    ruleOK E (phi.mapn τ) Bs (reJ j rs) = true := by
  have F : ∀ k (hk : k < j.citedLines.length), fmAt E (rs.getD k 0) =
      (fmAt P (j.citedLines.getD k 0)).map (Fm.mapn τ) := fms
  have H : ∀ k ∈ headPos j, isAssumptionLine E (rs.getD k 0) = true := hd
  clear fms hd
  cases j with
  | assumption => rfl
  | mp i i' =>
      have h0 := F 0 (by simp [Just.citedLines]); have h1 := F 1 (by simp [Just.citedLines])
      simp [Just.citedLines] at h0 h1
      cases hi : fmAt P i with
      | none => simp [ruleOK, hi] at ok
      | some f =>
        cases f <;> try (simp [ruleOK, hi] at ok; done)
        rename_i p q
        simp only [ruleOK, hi, Bool.and_eq_true, beq_iff_eq] at ok
        simp [ruleOK, reJ, h0, h1, hi, ok.1, ok.2, Fm.mapn]
  | cp a c =>
      have h0 := F 0 (by simp [Just.citedLines]); have h1 := F 1 (by simp [Just.citedLines])
      have a0 := H 0 (by simp [headPos]); simp only [List.getD_eq_getElem?_getD] at a0
      simp [Just.citedLines] at h0 h1
      cases ha : fmAt P a with
      | none => simp [ruleOK, ha] at ok
      | some p =>
        cases hc : fmAt P c with
        | none => simp [ruleOK, ha, hc] at ok
        | some q =>
          simp only [ruleOK, ha, hc, Bool.and_eq_true, beq_iff_eq] at ok
          simp [ruleOK, reJ, h0, h1, ha, hc, a0, ok.2, Fm.mapn]
  | raa a c =>
      have h0 := F 0 (by simp [Just.citedLines]); have h1 := F 1 (by simp [Just.citedLines])
      have a0 := H 0 (by simp [headPos]); simp only [List.getD_eq_getElem?_getD] at a0
      simp [Just.citedLines] at h0 h1
      cases ha : fmAt P a with
      | none => simp [ruleOK, ha] at ok
      | some p =>
        simp only [ruleOK, ha, Bool.and_eq_true, beq_iff_eq] at ok
        simp [ruleOK, reJ, h0, h1, ha, a0, ok.1.2, ok.2, Fm.mapn]
  | dn i =>
      have h0 := F 0 (by simp [Just.citedLines])
      simp [Just.citedLines] at h0
      simp only [ruleOK, beq_iff_eq] at ok
      simp [ruleOK, reJ, h0, ok, Fm.mapn]
  | botI i i' =>
      have h0 := F 0 (by simp [Just.citedLines]); have h1 := F 1 (by simp [Just.citedLines])
      simp [Just.citedLines] at h0 h1
      cases hi : fmAt P i with
      | none => simp [ruleOK, hi] at ok
      | some p =>
        simp only [ruleOK, hi, Bool.and_eq_true, beq_iff_eq] at ok
        simp [ruleOK, reJ, h0, h1, hi, ok.1, ok.2, Fm.mapn]
  | andIntro i i' =>
      have h0 := F 0 (by simp [Just.citedLines]); have h1 := F 1 (by simp [Just.citedLines])
      simp [Just.citedLines] at h0 h1
      cases phi <;> try (simp [ruleOK] at ok; done)
      rename_i p q
      simp only [ruleOK, Bool.and_eq_true, beq_iff_eq] at ok
      simp [ruleOK, reJ, h0, h1, ok.1, ok.2, Fm.mapn]
  | andElimL i | andElimR i =>
      have h0 := F 0 (by simp [Just.citedLines])
      simp [Just.citedLines] at h0
      cases hi : fmAt P i with
      | none => simp [ruleOK, hi] at ok
      | some f =>
        cases f <;> try (simp [ruleOK, hi] at ok; done)
        simp only [ruleOK, hi, beq_iff_eq] at ok
        simp [ruleOK, reJ, h0, hi, ok, Fm.mapn]
  | orIntroL i | orIntroR i =>
      have h0 := F 0 (by simp [Just.citedLines])
      simp [Just.citedLines] at h0
      cases phi <;> try (simp [ruleOK] at ok; done)
      simp only [ruleOK, beq_iff_eq] at ok
      simp [ruleOK, reJ, h0, ok, Fm.mapn]
  | orElim d a1 c1 a2 c2 =>
      have h0 := F 0 (by simp [Just.citedLines]); have h1 := F 1 (by simp [Just.citedLines])
      have h2 := F 2 (by simp [Just.citedLines]); have h3 := F 3 (by simp [Just.citedLines])
      have h4 := F 4 (by simp [Just.citedLines])
      have a1h := H 1 (by simp [headPos]); have a3h := H 3 (by simp [headPos])
      simp only [List.getD_eq_getElem?_getD] at a1h a3h
      simp [Just.citedLines] at h0 h1 h2 h3 h4
      cases hd : fmAt P d with
      | none => simp [ruleOK, hd] at ok
      | some f =>
        cases f <;> try (simp [ruleOK, hd] at ok; done)
        simp only [ruleOK, hd, Bool.and_eq_true, beq_iff_eq] at ok
        simp [ruleOK, reJ, h0, h1, h2, h3, h4, hd, a1h, a3h, ok.1.1.1.2, ok.1.1.2, ok.1.2,
          ok.2.1, ok.2.2, Fm.mapn]
  | iffIntro i i' =>
      have h0 := F 0 (by simp [Just.citedLines]); have h1 := F 1 (by simp [Just.citedLines])
      simp [Just.citedLines] at h0 h1
      cases phi <;> try (simp [ruleOK] at ok; done)
      simp only [ruleOK, Bool.and_eq_true, beq_iff_eq] at ok
      simp [ruleOK, reJ, h0, h1, ok.1, ok.2, Fm.mapn]
  | iffElimL i | iffElimR i =>
      have h0 := F 0 (by simp [Just.citedLines])
      simp [Just.citedLines] at h0
      cases phi <;> try (simp [ruleOK] at ok; done)
      simp only [ruleOK, beq_iff_eq] at ok
      simp [ruleOK, reJ, h0, ok, Fm.mapn]
  | forallElim i =>
      have h0 := F 0 (by simp [Just.citedLines])
      simp [Just.citedLines] at h0
      cases hi : fmAt P i with
      | none => simp [ruleOK, hi] at ok
      | some f =>
        cases f <;> try (simp [ruleOK, hi] at ok; done)
        simp only [ruleOK, hi] at ok
        simp [ruleOK, reJ, h0, hi, Fm.mapn, instOK_mapn ok]
  | existsIntro i =>
      have h0 := F 0 (by simp [Just.citedLines])
      simp [Just.citedLines] at h0
      cases phi <;> try (simp [ruleOK] at ok; done)
      cases hi : fmAt P i with
      | none => simp [ruleOK, hi] at ok
      | some psi =>
        simp only [ruleOK, hi] at ok
        simp [ruleOK, reJ, h0, hi, Fm.mapn, instOK_mapn ok]
  | eqIntro =>
      cases phi <;> try (simp [ruleOK] at ok; done)
      rename_i t u
      cases t <;> cases u <;> try (simp [ruleOK] at ok; done)
      simp only [ruleOK, beq_iff_eq] at ok
      simp [ruleOK, reJ, ok, Fm.mapn, Trm.mapn]
  | eqElim i k =>
      have h0 := F 0 (by simp [Just.citedLines]); have h1 := F 1 (by simp [Just.citedLines])
      simp [Just.citedLines] at h0 h1
      cases hi : fmAt P i with
      | none => simp [ruleOK, hi] at ok
      | some f =>
        cases f <;> try (simp [ruleOK, hi] at ok; done)
        rename_i t u
        cases t <;> cases u <;> try (simp [ruleOK, hi] at ok; done)
        cases hk : fmAt P k with
        | none => simp [ruleOK, hi, hk] at ok
        | some psi =>
          simp only [ruleOK, hi, hk] at ok
          simp [ruleOK, reJ, h0, h1, hi, hk, Fm.mapn, Trm.mapn, eqsub_mapn ok]
  | reit i =>
      have h0 := F 0 (by simp [Just.citedLines])
      simp [Just.citedLines] at h0
      simp only [ruleOK, beq_iff_eq] at ok
      simp [ruleOK, reJ, h0, ok]
  | forallIntro i =>
      have h0 := F 0 (by simp [Just.citedLines])
      simp [Just.citedLines] at h0
      cases phi <;> try (simp [ruleOK] at ok; done)
      rename_i x p
      cases hi : fmAt P i with
      | none => simp [ruleOK, hi] at ok
      | some psi =>
        simp only [ruleOK, hi] at ok
        have e0 : fmAt E (rs.getD 0 0) = some (psi.mapn τ) := by simp [h0, hi]
        simp only [ruleOK, reJ, Fm.mapn, e0]
        unfold genOK at ok ⊢
        rw [Fm.fvs_mapn]
        by_cases hx : x ∈ p.fvs
        · simp only [hx, ite_true, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
            decide_eq_false_iff_not] at ok ⊢
          obtain ⟨a, ha, hna, harb⟩ := ok
          obtain ⟨c, cs, hws⟩ : ∃ c cs, instWitnesses x p psi = c :: cs := by
            cases h : instWitnesses x p psi with
            | nil => simp [h] at ha
            | cons c cs => exact ⟨c, cs, rfl⟩
          have hac : a = c := instWitnesses_unique ha (by rw [hws]; simp)
          have fresh := eig c (by simp [lineEigen, hi, hws])
          have psiE : psi = p.inst x a := (instWitnesses_sound ha).symm
          have aN : N a := Ncited i (by simp [Just.citedLines]) psi hi a
            (by rw [psiE]; exact (Fm.occurs_inst x a a p).2 (Or.inr ⟨rfl, hx⟩))
          refine ⟨τ a, instWitnesses_mapn ha, ?_, by rw [hac]; exact fresh⟩
          intro ho
          obtain ⟨b, hb, hbe⟩ := Fm.occurs_mapn.1 ho
          exact hna (inj b a (Nphi b hb) aN hbe ▸ hb)
        · simp only [hx, ite_false, decide_eq_true_eq] at ok ⊢; rw [ok]
  | existsElim m a c =>
      have h0 := F 0 (by simp [Just.citedLines]); have h1 := F 1 (by simp [Just.citedLines])
      have h2 := F 2 (by simp [Just.citedLines])
      have a1h := H 1 (by simp [headPos])
      simp [Just.citedLines] at h0 h1 h2
      cases hm : fmAt P m with
      | none => simp [ruleOK, hm] at ok
      | some f =>
        cases f <;> try (simp [ruleOK, hm] at ok; done)
        rename_i x p
        cases ha : fmAt P a with
        | none => simp [ruleOK, hm, ha] at ok
        | some psi =>
          simp only [ruleOK, hm, ha, Bool.and_eq_true, beq_iff_eq] at ok
          obtain ⟨⟨_, hc⟩, w⟩ := ok
          have e0 : fmAt E (rs.getD 0 0) = some (.exi x (p.mapn τ)) := by simp [h0, hm, Fm.mapn]
          have e1 : fmAt E (rs.getD 1 0) = some (psi.mapn τ) := by simp [h1, ha]
          have e2 : fmAt E (rs.getD 2 0) = some (phi.mapn τ) := by simp [h2, hc]
          simp only [ruleOK, reJ, e0, e1, e2, a1h, beq_self_eq_true, Bool.true_and]
          unfold witOK at w ⊢
          rw [Fm.fvs_mapn]
          by_cases hx : x ∈ p.fvs
          · simp only [hx, ite_true, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
              decide_eq_false_iff_not] at w ⊢
            obtain ⟨b, hb, ⟨hnp, hnf⟩, harb⟩ := w
            obtain ⟨c', cs, hws⟩ : ∃ c cs, instWitnesses x p psi = c :: cs := by
              cases h : instWitnesses x p psi with
              | nil => simp [h] at hb
              | cons c cs => exact ⟨c, cs, rfl⟩
            have hbc : b = c' := instWitnesses_unique hb (by rw [hws]; simp)
            have fresh := eig c' (by simp [lineEigen, hm, ha, hws])
            have psiE : psi = p.inst x b := (instWitnesses_sound hb).symm
            have bN : N b := Ncited a (by simp [Just.citedLines]) psi ha b
              (by rw [psiE]; exact (Fm.occurs_inst x b b p).2 (Or.inr ⟨rfl, hx⟩))
            have pN : ∀ d, p.occurs d → N d :=
              fun d hd => Ncited m (by simp [Just.citedLines]) _ hm d hd
            refine ⟨τ b, instWitnesses_mapn hb, ⟨?_, ?_⟩, by rw [hbc]; exact fresh⟩
            · intro ho
              obtain ⟨d, hd, hde⟩ := Fm.occurs_mapn.1 ho
              exact hnp (inj d b (pN d hd) bN hde ▸ hd)
            · intro ho
              obtain ⟨d, hd, hde⟩ := Fm.occurs_mapn.1 ho
              exact hnf (inj d b (Nphi d hd) bN hde ▸ hd)
          · simp only [hx, ite_false, decide_eq_true_eq] at w ⊢; rw [w]

/-! ## Generalising and instantiating closed forms -/

theorem Trm.inst_notfree {x : Vr} {a : Nm} (t : Trm) (h : x ∉ t.fvs) : t.inst x a = t := by
  cases t with
  | nm _ => rfl
  | vr y => have : x ≠ y := by simpa [Trm.fvs] using h
            simp [Trm.inst, this]

theorem Fm.inst_notfree {x : Vr} {a : Nm} : ∀ {p : Fm}, x ∉ p.fvs → p.inst x a = p
  | .atom _ ts, h => by
      simp only [Fm.inst, Fm.atom.injEq, true_and]
      apply List.map_eq_self'
      intro t ht
      exact Trm.inst_notfree t (fun e => h (by
        simp only [Fm.fvs, List.mem_flatten, List.mem_map]; exact ⟨_, ⟨_, ht, rfl⟩, e⟩))
  | .eqf t u, h => by
      simp only [Fm.fvs, List.mem_append, not_or] at h
      simp only [Fm.inst, Trm.inst_notfree t h.1, Trm.inst_notfree u h.2]
  | .bot, _ => rfl
  | .neg p, h => by simp only [Fm.inst, Fm.inst_notfree (p := p) h]
  | .conj p q, h | .disj p q, h | .impl p q, h | .iff p q, h => by
      simp only [Fm.fvs, List.mem_append, not_or] at h
      simp only [Fm.inst, Fm.inst_notfree h.1, Fm.inst_notfree h.2]
  | .uni y p, h | .exi y p, h => by
      simp only [Fm.fvs, List.mem_filter, decide_eq_true_eq, not_and, Decidable.not_not] at h
      by_cases hxy : x = y
      · simp [Fm.inst, hxy]
      · simp [Fm.inst, hxy, Fm.inst_notfree (p := p) (fun e => hxy (h e))]

theorem instOK_inst (x : Vr) (p : Fm) (t : Nm) : instOK x p (p.inst x t) = true := by
  unfold instOK
  by_cases hx : x ∈ p.fvs
  · simp only [hx, ite_true, Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem]
    exact ⟨t, instWitnesses_complete hx rfl⟩
  · simp [hx, Fm.inst_notfree hx]

/-- Generalising a name that a variable fresh for the formula replaces is universal
introduction. -/
theorem genOK_abst {z : Vr} {f : Fm} {a : Nm} {As : List Fm} (hz : z ∉ f.allVars)
    (fresh : arbitraryIn a As = true) : genOK z (f.abst a z) f As = true := by
  unfold genOK
  by_cases h : z ∈ (f.abst a z).fvs
  · have w : a ∈ instWitnesses z (f.abst a z) f :=
      instWitnesses_complete h (Fm.inst_abst_self hz)
    simp only [h, ite_true, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not]
    exact ⟨a, w, fun ho => ((Fm.occurs_abst).1 ho).2 rfl, fresh⟩
  · have : ¬ f.occurs a := fun ho => h ((Fm.fvs_abst_iff hz).2 ho)
    rw [Fm.abst_notoccurs this] at h ⊢
    simp [h]

def uniDepth : Fm → Nat
  | .uni _ p => uniDepth p + 1
  | _ => 0

@[simp] theorem uniDepth_inst (x : Vr) (t : Nm) : ∀ p : Fm, uniDepth (p.inst x t) = uniDepth p
  | .uni y p => by by_cases h : x = y <;> simp [Fm.inst, uniDepth, h, uniDepth_inst x t p]
  | .atom .. | .eqf .. | .bot | .neg _ | .conj .. | .disj .. | .impl .. | .iff .. | .exi .. => rfl

@[simp] theorem uniDepth_abst (a : Nm) (z : Vr) : ∀ f : Fm, uniDepth (f.abst a z) = uniDepth f
  | .uni _ p => by simp [Fm.abst, uniDepth, uniDepth_abst a z p]
  | .atom .. | .eqf .. | .bot | .neg _ | .conj .. | .disj .. | .impl .. | .iff .. | .exi .. => rfl

def instAll (f : Fm) (ts : List Nm) : Fm := ts.foldl instTop f

@[simp] theorem instAll_nil (f : Fm) : instAll f [] = f := rfl

@[simp] theorem instAll_cons (f : Fm) (t : Nm) (ts : List Nm) :
    instAll f (t :: ts) = instAll (instTop f t) ts := rfl

theorem instAll_append_single (f : Fm) (ts : List Nm) (t : Nm) :
    instAll f (ts ++ [t]) = instTop (instAll f ts) t := by
  simp [instAll, List.foldl_append]

theorem rn_imps (a b : Nm) (B : Fm) : ∀ As : List Fm,
    (imps As B).rn a b = imps (As.map (Fm.rn a b)) (B.rn a b)
  | [] => rfl
  | A :: As => by simp [imps, Fm.rn] at *; exact rn_imps a b B As

theorem allVars_imps {v : Vr} (B : Fm) : ∀ As : List Fm,
    v ∈ (imps As B).allVars ↔ (∃ A ∈ As, v ∈ A.allVars) ∨ v ∈ B.allVars
  | [] => by simp [imps]
  | A :: As => by
      have := allVars_imps (v := v) B As
      simp only [imps, List.foldr_cons] at this ⊢
      simp only [Fm.allVars, List.mem_append, this, List.mem_cons, exists_eq_or_imp]
      grind

theorem foldr_rn_uni (s t : Nm → Nm) (x : Vr) (h : Fm) : ∀ L : List (Nat × Nm),
    L.foldr (fun (ie : Nat × Nm) (h : Fm) => h.rn (s ie.2) (t ie.2)) (Fm.uni x h) =
      Fm.uni x (L.foldr (fun (ie : Nat × Nm) (h : Fm) => h.rn (s ie.2) (t ie.2)) h)
  | [] => rfl
  | _ :: L => by simp only [List.foldr_cons, foldr_rn_uni s t x h L]; rfl

theorem foldr_rn_allVars (s t : Nm → Nm) (h : Fm) : ∀ L : List (Nat × Nm),
    (L.foldr (fun (ie : Nat × Nm) (h : Fm) => h.rn (s ie.2) (t ie.2)) h).allVars = h.allVars
  | [] => rfl
  | _ :: L => by simp only [List.foldr_cons, Fm.allVars_rn, foldr_rn_allVars s t h L]

theorem foldr_rn_abst {s t : Nm → Nm} {e : Nm} {z : Vr} (h : Fm) : ∀ L : List (Nat × Nm),
    (∀ ie ∈ L, s ie.2 ≠ s e ∧ t ie.2 ≠ s e) →
    L.foldr (fun (ie : Nat × Nm) (h : Fm) => h.rn (s ie.2) (t ie.2)) (h.abst (s e) z) =
      (L.foldr (fun (ie : Nat × Nm) (h : Fm) => h.rn (s ie.2) (t ie.2)) h).abst (s e) z
  | [], _ => rfl
  | ie :: L, hL => by
      simp only [List.foldr_cons]
      rw [foldr_rn_abst h L (fun ie' h' => hL ie' (List.mem_cons_of_mem _ h'))]
      exact Fm.rn_abst_commute (hL ie List.mem_cons_self).1 (hL ie List.mem_cons_self).2 _

/-- Instantiating the generalised formula, outermost quantifier first, renames each
abstracted name to its instance. -/
theorem instAll_fold_abst {zs : Nat → Vr} {s t : Nm → Nm}
    (zinj : ∀ i i', zs i = zs i' → i = i') :
    ∀ {L : List (Nat × Nm)} {f : Fm},
      (∀ ie ∈ L, zs ie.1 ∉ f.allVars) → (L.map Prod.fst).Nodup → (L.map Prod.snd).Nodup →
      (∀ e ∈ L.map Prod.snd, ∀ e' ∈ L.map Prod.snd, e ≠ e' → s e' ≠ s e ∧ t e' ≠ s e) →
      instAll (L.foldl (fun g ie => .uni (zs ie.1) (g.abst (s ie.2) (zs ie.1))) f)
          ((L.map Prod.snd).reverse.map t) =
        L.foldr (fun ie h => h.rn (s ie.2) (t ie.2)) f
  | [], _, _, _, _, _ => rfl
  | (i, e) :: L, f, zf, dist, distE, comm => by
      have eL : ∀ ie' ∈ L, ie'.2 ≠ e := by
        intro ie' h' he
        simp only [List.map_cons, List.nodup_cons, List.mem_map] at distE
        exact distE.1 ⟨ie', h', he⟩
      have hL : ∀ ie' ∈ L, s ie'.2 ≠ s e ∧ t ie'.2 ≠ s e := by
        intro ie' h'
        exact comm e (by simp) ie'.2 (by simp; exact Or.inr ⟨ie'.1, h'⟩) (Ne.symm (eL ie' h'))
      have zf' : ∀ ie' ∈ L, zs ie'.1 ∉ (Fm.uni (zs i) (f.abst (s e) (zs i))).allVars := by
        intro ie' h' hv
        have ne : ie'.1 ≠ i := by
          intro he
          simp only [List.map_cons, List.nodup_cons, List.mem_map] at dist
          exact dist.1 ⟨ie', h', he⟩
        simp only [Fm.allVars, List.mem_cons] at hv
        rcases hv with hv | hv
        · exact ne (zinj _ _ hv)
        · rcases Fm.allVars_abst hv with hv | hv
          · exact ne (zinj _ _ hv)
          · exact zf ie' (List.mem_cons_of_mem _ h') hv
      have IH := instAll_fold_abst zinj (L := L) (f := .uni (zs i) (f.abst (s e) (zs i))) zf'
        (List.nodup_cons.1 dist).2 (List.nodup_cons.1 distE).2
        (fun a ha b hb hab => comm a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb) hab)
      have z : zs i ∉ (L.foldr (fun ie h => h.rn (s ie.2) (t ie.2)) f).allVars := by
        rw [foldr_rn_allVars]; exact zf (i, e) List.mem_cons_self
      simp only [List.foldl_cons, List.map_cons, List.reverse_cons, List.map_append,
        List.map_nil, instAll_append_single, List.foldr_cons]
      rw [IH, foldr_rn_uni, foldr_rn_abst f L hL]
      exact Fm.inst_abst z

/-- A sequence of renamings of distinct names to fresh ones and back is one renaming. -/
theorem foldr_rn_mapn {s t : Nm → Nm} {N : Nm → Prop} {phi : Fm}
    (names : ∀ a, phi.occurs a → N a) :
    ∀ {L : List (Nat × Nm)}, (∀ e ∈ L.map Prod.snd, N e) → (L.map Prod.snd).Nodup →
      (∀ b e, N b → e ∈ L.map Prod.snd → s b = s e → b = e) →
      (∀ b e, N b → e ∈ L.map Prod.snd → t b = s e → b = e) →
      L.foldr (fun ie h => h.rn (s ie.2) (t ie.2)) (phi.mapn s) =
        phi.mapn (fun b => if b ∈ L.map Prod.snd then t b else s b)
  | [], _, _, _, _ => by simp
  | (i, e) :: L, EN, distE, sinj, tsep => by
      have IH := foldr_rn_mapn names (L := L) (fun e' h => EN e' (List.mem_cons_of_mem _ h))
        (List.nodup_cons.1 distE).2
        (fun b e' hb h => sinj b e' hb (List.mem_cons_of_mem _ h))
        (fun b e' hb h => tsep b e' hb (List.mem_cons_of_mem _ h))
      have eL : e ∉ L.map Prod.snd := (List.nodup_cons.1 distE).1
      rw [List.foldr_cons, IH, Fm.rn_mapn, Fm.mapn_comp]
      apply Fm.mapn_cong
      intro b hb
      have bN := names b hb
      simp only [List.map_cons, List.mem_cons]
      by_cases hbe : b = e
      · subst hbe; simp [eL]
      · have hr : (if b ∈ L.map Prod.snd then t b else s b) ≠ s e := by
          by_cases hbL : b ∈ L.map Prod.snd
          · simp only [hbL, ite_true]
            exact fun h => hbe (tsep b e bN List.mem_cons_self h)
          · simp only [hbL, ite_false]
            exact fun h => hbe (sinj b e bN List.mem_cons_self h)
        by_cases hbL : b ∈ L.map Prod.snd <;> simp only [hbL, ite_true, ite_false] at hr <;>
          simp [hbL, hbe, hr]

end LF
