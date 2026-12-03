/-
Port of LF_Formula.thy: terms, formulas, names, free variables,
instantiation of a variable by a name, and renaming of a name by a name.
Names are closed, so substitution is capture-free.
-/

namespace LF

abbrev Nm := String
abbrev Vr := String
abbrev Pr := String

inductive Trm where
  | nm : Nm → Trm
  | vr : Vr → Trm
  deriving DecidableEq, Repr, Inhabited

inductive Fm where
  | atom : Pr → List Trm → Fm
  | eqf  : Trm → Trm → Fm
  | bot  : Fm
  | neg  : Fm → Fm
  | conj : Fm → Fm → Fm
  | disj : Fm → Fm → Fm
  | impl : Fm → Fm → Fm
  | iff  : Fm → Fm → Fm
  | uni  : Vr → Fm → Fm
  | exi  : Vr → Fm → Fm
  deriving DecidableEq, Repr, Inhabited

namespace Trm

def names : Trm → List Nm
  | nm a => [a]
  | vr _ => []

def fvs : Trm → List Vr
  | nm _ => []
  | vr x => [x]

def inst (x : Vr) (a : Nm) : Trm → Trm
  | nm b => nm b
  | vr y => if x = y then nm a else vr y

def rn (a b : Nm) : Trm → Trm
  | nm c => nm (if c = a then b else c)
  | vr y => vr y

end Trm

namespace Fm

def names : Fm → List Nm
  | atom _ ts => (ts.map Trm.names).flatten
  | eqf t u => t.names ++ u.names
  | bot => []
  | neg p => p.names
  | conj p q | disj p q | impl p q | iff p q => p.names ++ q.names
  | uni _ p | exi _ p => p.names

abbrev occurs (a : Nm) (p : Fm) : Prop := a ∈ p.names

def fvs : Fm → List Vr
  | atom _ ts => (ts.map Trm.fvs).flatten
  | eqf t u => t.fvs ++ u.fvs
  | bot => []
  | neg p => p.fvs
  | conj p q | disj p q | impl p q | iff p q => p.fvs ++ q.fvs
  | uni x p | exi x p => p.fvs.filter (· ≠ x)

def sentence (p : Fm) : Prop := p.fvs = []

def inst (x : Vr) (a : Nm) : Fm → Fm
  | atom P ts => atom P (ts.map (Trm.inst x a))
  | eqf t u => eqf (t.inst x a) (u.inst x a)
  | bot => bot
  | neg p => neg (p.inst x a)
  | conj p q => conj (p.inst x a) (q.inst x a)
  | disj p q => disj (p.inst x a) (q.inst x a)
  | impl p q => impl (p.inst x a) (q.inst x a)
  | iff p q => iff (p.inst x a) (q.inst x a)
  | uni y p => uni y (if x = y then p else p.inst x a)
  | exi y p => exi y (if x = y then p else p.inst x a)

def rn (a b : Nm) : Fm → Fm
  | atom P ts => atom P (ts.map (Trm.rn a b))
  | eqf t u => eqf (t.rn a b) (u.rn a b)
  | bot => bot
  | neg p => neg (p.rn a b)
  | conj p q => conj (p.rn a b) (q.rn a b)
  | disj p q => disj (p.rn a b) (q.rn a b)
  | impl p q => impl (p.rn a b) (q.rn a b)
  | iff p q => iff (p.rn a b) (q.rn a b)
  | uni y p => uni y (p.rn a b)
  | exi y p => exi y (p.rn a b)

end Fm

/-! ## Basic facts -/

theorem List.map_eq_self' {α : Type _} {f : α → α} : ∀ {l : List α}, (∀ x ∈ l, f x = x) → l.map f = l
  | [], _ => rfl
  | x :: xs, h => by
      have h1 : f x = x := h x List.mem_cons_self
      have h2 : xs.map f = xs := List.map_eq_self' (fun y hy => h y (List.mem_cons_of_mem _ hy))
      rw [List.map_cons, h1, h2]

theorem Trm.rn_id {a b : Nm} {t : Trm} (h : a ∉ t.names) : t.rn a b = t := by
  cases t with
  | nm c =>
      simp only [Trm.names, List.mem_singleton] at h
      simp only [Trm.rn]; split <;> simp_all
  | vr _ => rfl

theorem Fm.rn_id {a b : Nm} : ∀ {p : Fm}, ¬ p.occurs a → p.rn a b = p
  | .atom P ts, h => by
      simp only [Fm.rn, Fm.atom.injEq, true_and]
      apply List.map_eq_self'
      intro t ht
      exact Trm.rn_id (fun ha => h (by simp only [Fm.occurs, Fm.names, List.mem_flatten, List.mem_map]; exact ⟨_, ⟨t, ht, rfl⟩, ha⟩))
  | .eqf t u, h => by
      simp only [Fm.occurs, Fm.names, List.mem_append, not_or] at h
      simp [Fm.rn, Trm.rn_id h.1, Trm.rn_id h.2]
  | .bot, _ => rfl
  | .neg p, h => by simp only [Fm.rn, Fm.rn_id (p := p) h]
  | .conj p q, h | .disj p q, h | .impl p q, h | .iff p q, h => by
      simp only [Fm.occurs, Fm.names, List.mem_append, not_or] at h
      simp only [Fm.rn, Fm.rn_id h.1, Fm.rn_id h.2]
  | .uni y p, h | .exi y p, h => by simp only [Fm.rn, Fm.rn_id (p := p) h]

theorem Trm.rn_self (a : Nm) (t : Trm) : t.rn a a = t := by
  cases t with
  | nm c => simp only [Trm.rn]; split <;> simp_all
  | vr _ => rfl

theorem Fm.rn_self (a : Nm) : ∀ p : Fm, p.rn a a = p
  | .atom P ts => by simp only [Fm.rn]; rw [List.map_eq_self' (fun t _ => Trm.rn_self a t)]
  | .eqf t u => by simp [Fm.rn, Trm.rn_self]
  | .bot => rfl
  | .neg p => by simp [Fm.rn, Fm.rn_self a p]
  | .conj p q | .disj p q | .impl p q | .iff p q => by simp [Fm.rn, Fm.rn_self a p, Fm.rn_self a q]
  | .uni _ p | .exi _ p => by simp [Fm.rn, Fm.rn_self a p]

theorem Trm.occurs_inst (x : Vr) (c d : Nm) (t : Trm) :
    d ∈ (t.inst x c).names ↔ (d ∈ t.names ∨ (d = c ∧ x ∈ t.fvs)) := by
  cases t with
  | nm b => simp [Trm.inst, Trm.names, Trm.fvs]
  | vr y =>
    simp only [Trm.inst, Trm.fvs, List.mem_singleton]
    split <;> simp_all [Trm.names, eq_comm]

theorem Fm.occurs_inst (x : Vr) (c d : Nm) :
    ∀ p : Fm, (p.inst x c).occurs d ↔ (p.occurs d ∨ (d = c ∧ x ∈ p.fvs))
  | .atom P ts => by
      simp only [Fm.occurs, Fm.inst, Fm.names, Fm.fvs, List.map_map, List.mem_flatten,
        List.mem_map, Function.comp_def]
      constructor
      · rintro ⟨_, ⟨t, ht, rfl⟩, hd⟩
        rcases (Trm.occurs_inst x c d t).1 hd with h | ⟨h1, h2⟩
        · exact Or.inl ⟨_, ⟨t, ht, rfl⟩, h⟩
        · exact Or.inr ⟨h1, _, ⟨t, ht, rfl⟩, h2⟩
      · rintro (⟨_, ⟨t, ht, rfl⟩, h⟩ | ⟨h1, _, ⟨t, ht, rfl⟩, h2⟩)
        · exact ⟨_, ⟨t, ht, rfl⟩, (Trm.occurs_inst x c d t).2 (Or.inl h)⟩
        · exact ⟨_, ⟨t, ht, rfl⟩, (Trm.occurs_inst x c d t).2 (Or.inr ⟨h1, h2⟩)⟩
  | .eqf t u => by
      have ht := Trm.occurs_inst x c d t
      have hu := Trm.occurs_inst x c d u
      simp only [Fm.occurs, Fm.inst, Fm.names, Fm.fvs, List.mem_append, ht, hu]
      grind
  | .bot => by simp [Fm.occurs, Fm.inst, Fm.names, Fm.fvs]
  | .neg p => by simpa [Fm.occurs, Fm.inst, Fm.names, Fm.fvs] using Fm.occurs_inst x c d p
  | .conj p q | .disj p q | .impl p q | .iff p q => by
      have hp := Fm.occurs_inst x c d p
      have hq := Fm.occurs_inst x c d q
      simp only [Fm.occurs] at hp hq
      simp only [Fm.occurs, Fm.inst, Fm.names, Fm.fvs, List.mem_append, hp, hq]
      grind
  | .uni y p | .exi y p => by
      have hp := Fm.occurs_inst x c d p
      simp only [Fm.occurs] at hp
      simp only [Fm.occurs, Fm.inst, Fm.names, Fm.fvs, List.mem_filter]
      by_cases hxy : x = y
      · subst hxy; simp
      · simp [hxy, hp]

/-! ## Fresh names: a name longer than every name in the list. -/

def maxlen (used : List Nm) : Nat := used.foldr (fun a n => max n a.length) 0

def freshFor (used : List Nm) : Nm := String.ofList (List.replicate (maxlen used + 1) 'c')

theorem maxlen_ge {a : Nm} : ∀ {used : List Nm}, a ∈ used → a.length ≤ maxlen used
  | [], h => by simp at h
  | b :: bs, h => by
      simp only [maxlen, List.foldr_cons] at *
      rcases List.mem_cons.1 h with rfl | h
      · omega
      · have := maxlen_ge h; simp only [maxlen] at this; omega

theorem freshFor_fresh (used : List Nm) : freshFor used ∉ used := by
  intro h
  have := maxlen_ge h
  simp [freshFor] at this
  omega

def freshForFms (ps : List Fm) : Nm := freshFor (ps.map Fm.names).flatten

theorem freshForFms_fresh {p : Fm} {ps : List Fm} (h : p ∈ ps) : ¬ p.occurs (freshForFms ps) := by
  intro ho
  apply freshFor_fresh (ps.map Fm.names).flatten
  exact List.mem_flatten.2 ⟨_, List.mem_map.2 ⟨p, h, rfl⟩, ho⟩

end LF
