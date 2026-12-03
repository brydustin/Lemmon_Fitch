/-
Port of LF_Semantics.thy: a standard model theory for the object language,
soundness of derivation trees and of the Lemmon system, and a semantic audit
of the Fitch turnstile (sound only because the conclusion must sit at the top
level).
-/
import LemmonFitch.Conjecture26
import LemmonFitch.Examples

namespace LF
open Deriv

/-! ## Models -/

structure Interp (α : Type) where
  nm : Nm → α
  pr : Pr → List α → Prop

def upd {β : Type} (f : String → β) (x : String) (v : β) : String → β :=
  fun y => if x = y then v else f y

variable {α : Type}

def evalT (I : Interp α) (ρ : Vr → α) : Trm → α
  | .nm a => I.nm a
  | .vr x => ρ x

def sat (I : Interp α) : (Vr → α) → Fm → Prop
  | ρ, .atom P ts => I.pr P (ts.map (evalT I ρ))
  | ρ, .eqf t u => evalT I ρ t = evalT I ρ u
  | _, .bot => False
  | ρ, .neg p => ¬ sat I ρ p
  | ρ, .conj p q => sat I ρ p ∧ sat I ρ q
  | ρ, .disj p q => sat I ρ p ∨ sat I ρ q
  | ρ, .impl p q => sat I ρ p → sat I ρ q
  | ρ, .iff p q => (sat I ρ p ↔ sat I ρ q)
  | ρ, .uni x p => ∀ v, sat I (upd ρ x v) p
  | ρ, .exi x p => ∃ v, sat I (upd ρ x v) p

def modelEntails (I : Interp α) (Γ : List Fm) (φ : Fm) : Prop :=
  ∀ ρ, (∀ ψ ∈ Γ, sat I ρ ψ) → sat I ρ φ

def holds (I : Interp α) (ρ : Vr → α) (Γ : List Fm) : Prop := ∀ p ∈ Γ, sat I ρ p

/-! ## Substitution and relevance -/

theorem upd_upd_same {β : Type} (f : String → β) (x : String) (v w : β) :
    upd (upd f x v) x w = upd f x w := by
  funext y; simp only [upd]; split <;> rfl

theorem upd_comm {β : Type} (f : String → β) {x y : String} (h : x ≠ y) (v w : β) :
    upd (upd f x v) y w = upd (upd f y w) x v := by
  funext z; simp only [upd]; split <;> split <;> simp_all

theorem evalT_inst (I : Interp α) (ρ : Vr → α) (x : Vr) (a : Nm) (t : Trm) :
    evalT I ρ (t.inst x a) = evalT I (upd ρ x (I.nm a)) t := by
  cases t with
  | nm b => rfl
  | vr y => simp only [Trm.inst]; split <;> simp_all [evalT, upd]

theorem sat_inst (I : Interp α) (x : Vr) (a : Nm) :
    ∀ (p : Fm) (ρ : Vr → α), sat I ρ (p.inst x a) ↔ sat I (upd ρ x (I.nm a)) p
  | .atom P ts, ρ => by
      simp only [Fm.inst, sat, List.map_map]
      rw [show (evalT I ρ ∘ Trm.inst x a) = evalT I (upd ρ x (I.nm a)) from
        funext (evalT_inst I ρ x a)]
  | .eqf t u, ρ => by simp only [Fm.inst, sat, evalT_inst]
  | .bot, ρ => Iff.rfl
  | .neg p, ρ => by simp only [Fm.inst, sat, sat_inst I x a p ρ]
  | .conj p q, ρ => by simp only [Fm.inst, sat, sat_inst I x a p ρ, sat_inst I x a q ρ]
  | .disj p q, ρ => by simp only [Fm.inst, sat, sat_inst I x a p ρ, sat_inst I x a q ρ]
  | .impl p q, ρ => by simp only [Fm.inst, sat, sat_inst I x a p ρ, sat_inst I x a q ρ]
  | .iff p q, ρ => by simp only [Fm.inst, sat, sat_inst I x a p ρ, sat_inst I x a q ρ]
  | .uni y p, ρ => by
      simp only [Fm.inst, sat]
      split
      · rename_i h; subst h; simp only [upd_upd_same]
      · rename_i h
        refine forall_congr' (fun v => ?_)
        rw [sat_inst I x a p, upd_comm ρ h]
  | .exi y p, ρ => by
      simp only [Fm.inst, sat]
      split
      · rename_i h; subst h; simp only [upd_upd_same]
      · rename_i h
        refine exists_congr (fun v => ?_)
        rw [sat_inst I x a p, upd_comm ρ h]

theorem sat_cong (I : Interp α) :
    ∀ (p : Fm) (ρ σ : Vr → α), (∀ y ∈ p.fvs, ρ y = σ y) → (sat I ρ p ↔ sat I σ p)
  | .atom P ts, ρ, σ, h => by
      simp only [sat]
      have : ts.map (evalT I ρ) = ts.map (evalT I σ) := by
        apply List.map_congr_left; intro t ht
        cases t with
        | nm _ => rfl
        | vr y => exact h y (by simp only [Fm.fvs, List.mem_flatten, List.mem_map]; exact ⟨_, ⟨_, ht, rfl⟩, by simp [Trm.fvs]⟩)
      rw [this]
  | .eqf t u, ρ, σ, h => by
      simp only [sat]
      have ht : evalT I ρ t = evalT I σ t := by
        cases t with
        | nm _ => rfl
        | vr y => exact h y (by simp [Fm.fvs, Trm.fvs])
      have hu : evalT I ρ u = evalT I σ u := by
        cases u with
        | nm _ => rfl
        | vr y => exact h y (by simp [Fm.fvs, Trm.fvs])
      rw [ht, hu]
  | .bot, _, _, _ => Iff.rfl
  | .neg p, ρ, σ, h => by simp only [sat, sat_cong I p ρ σ (by simpa [Fm.fvs] using h)]
  | .conj p q, ρ, σ, h | .disj p q, ρ, σ, h | .impl p q, ρ, σ, h | .iff p q, ρ, σ, h => by
      simp only [Fm.fvs, List.mem_append] at h
      simp only [sat, sat_cong I p ρ σ (fun y hy => h y (.inl hy)),
        sat_cong I q ρ σ (fun y hy => h y (.inr hy))]
  | .uni x p, ρ, σ, h => by
      simp only [sat]
      refine forall_congr' (fun v => sat_cong I p _ _ (fun y hy => ?_))
      simp only [upd]; split
      · rfl
      · rename_i hx; exact h y (by simp only [Fm.fvs, List.mem_filter, decide_eq_true_eq]; exact ⟨hy, fun e => hx e.symm⟩)
  | .exi x p, ρ, σ, h => by
      simp only [sat]
      refine exists_congr (fun v => sat_cong I p _ _ (fun y hy => ?_))
      simp only [upd]; split
      · rfl
      · rename_i hx; exact h y (by simp only [Fm.fvs, List.mem_filter, decide_eq_true_eq]; exact ⟨hy, fun e => hx e.symm⟩)

theorem sat_fvs (I : Interp α) {p : Fm} {x : Vr} (h : x ∉ p.fvs) (ρ : Vr → α) (v : α) :
    sat I (upd ρ x v) p ↔ sat I ρ p :=
  sat_cong I p _ _ (fun y hy => by simp only [upd]; split <;> simp_all)

def Interp.setNm (I : Interp α) (a : Nm) (v : α) : Interp α := { I with nm := upd I.nm a v }

theorem sat_names (I : Interp α) {a : Nm} (v : α) :
    ∀ (p : Fm) (ρ : Vr → α), ¬ p.occurs a → (sat (I.setNm a v) ρ p ↔ sat I ρ p)
  | .atom P ts, ρ, h => by
      simp only [sat, Interp.setNm]
      have : ts.map (evalT (I.setNm a v) ρ) = ts.map (evalT I ρ) := by
        apply List.map_congr_left; intro t ht
        cases t with
        | vr _ => rfl
        | nm b =>
            simp only [evalT, Interp.setNm, upd]; split
            · rename_i e; subst e; exact absurd (by
                simp only [Fm.occurs, Fm.names, List.mem_flatten, List.mem_map]
                exact ⟨_, ⟨_, ht, rfl⟩, by simp [Trm.names]⟩) h
            · rfl
      exact Iff.of_eq (congrArg (I.pr P) this)
  | .eqf t u, ρ, h => by
      simp only [Fm.occurs, Fm.names, List.mem_append, not_or] at h
      have e : ∀ s : Trm, a ∉ s.names → evalT (I.setNm a v) ρ s = evalT I ρ s := by
        intro s hs; cases s with
        | vr _ => rfl
        | nm b => simp only [evalT, Interp.setNm, upd]; split <;> simp_all [Trm.names]
      simp only [sat, e t h.1, e u h.2]
  | .bot, _, _ => Iff.rfl
  | .neg p, ρ, h => by simp only [sat, sat_names I v p ρ (by simpa [Fm.occurs, Fm.names] using h)]
  | .conj p q, ρ, h | .disj p q, ρ, h | .impl p q, ρ, h | .iff p q, ρ, h => by
      simp only [Fm.occurs, Fm.names, List.mem_append, not_or] at h
      simp only [sat, sat_names I v p ρ h.1, sat_names I v q ρ h.2]
  | .uni x p, ρ, h => by
      simp only [sat]; exact forall_congr' (fun w => sat_names I v p _ (by simpa [Fm.occurs, Fm.names] using h))
  | .exi x p, ρ, h => by
      simp only [sat]; exact exists_congr (fun w => sat_names I v p _ (by simpa [Fm.occurs, Fm.names] using h))

theorem eqsubT_sound (I : Interp α) (ρ : Vr → α) {a b : Nm} (hab : I.nm a = I.nm b) :
    ∀ t u : Trm, eqsubT a b t u = true → evalT I ρ t = evalT I ρ u
  | .nm c, .nm d, h => by
      simp only [eqsubT, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with rfl | ⟨rfl, rfl⟩
      · rfl
      · exact hab
  | .vr x, .vr y, h => by simp only [eqsubT, decide_eq_true_eq] at h; subst h; rfl
  | .nm _, .vr _, h | .vr _, .nm _, h => by simp [eqsubT] at h

theorem eqsubTs_sound (I : Interp α) (ρ : Vr → α) {a b : Nm} (hab : I.nm a = I.nm b) :
    ∀ ts us : List Trm, eqsubTs a b ts us = true → ts.map (evalT I ρ) = us.map (evalT I ρ)
  | [], [], _ => rfl
  | t :: ts, u :: us, h => by
      simp only [eqsubTs, Bool.and_eq_true] at h
      simp only [List.map_cons, eqsubT_sound I ρ hab t u h.1, eqsubTs_sound I ρ hab ts us h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [eqsubTs] at h

theorem eqsub_sound (I : Interp α) {a b : Nm} (hab : I.nm a = I.nm b) :
    ∀ (p q : Fm) (ρ : Vr → α), eqsub a b p q = true → (sat I ρ p ↔ sat I ρ q)
  | .atom P ts, .atom Q us, ρ, h => by
      simp only [eqsub, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, h⟩ := h
      simp only [sat, eqsubTs_sound I ρ hab ts us h]
  | .eqf t u, .eqf t' u', ρ, h => by
      simp only [eqsub, Bool.and_eq_true] at h
      simp only [sat, eqsubT_sound I ρ hab t t' h.1, eqsubT_sound I ρ hab u u' h.2]
  | .bot, .bot, _, _ => Iff.rfl
  | .neg p, .neg p', ρ, h => by simp only [eqsub] at h; simp only [sat, eqsub_sound I hab p p' ρ h]
  | .conj p q, .conj p' q', ρ, h | .disj p q, .disj p' q', ρ, h
  | .impl p q, .impl p' q', ρ, h | .iff p q, .iff p' q', ρ, h => by
      simp only [eqsub, Bool.and_eq_true] at h
      simp only [sat, eqsub_sound I hab p p' ρ h.1, eqsub_sound I hab q q' ρ h.2]
  | .uni x p, .uni y p', ρ, h => by
      simp only [eqsub, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, h⟩ := h
      simp only [sat]; exact forall_congr' (fun v => eqsub_sound I hab p p' _ h)
  | .exi x p, .exi y p', ρ, h => by
      simp only [eqsub, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨rfl, h⟩ := h
      simp only [sat]; exact exists_congr (fun v => eqsub_sound I hab p p' _ h)
  | .atom .., .eqf .., _, h | .atom .., .bot, _, h | .atom .., .neg _, _, h
  | .atom .., .conj .., _, h | .atom .., .disj .., _, h | .atom .., .impl .., _, h
  | .atom .., .iff .., _, h | .atom .., .uni .., _, h | .atom .., .exi .., _, h => by simp [eqsub] at h
  | .eqf .., .atom .., _, h | .eqf .., .bot, _, h | .eqf .., .neg _, _, h
  | .eqf .., .conj .., _, h | .eqf .., .disj .., _, h | .eqf .., .impl .., _, h
  | .eqf .., .iff .., _, h | .eqf .., .uni .., _, h | .eqf .., .exi .., _, h => by simp [eqsub] at h
  | .bot, .atom .., _, h | .bot, .eqf .., _, h | .bot, .neg _, _, h
  | .bot, .conj .., _, h | .bot, .disj .., _, h | .bot, .impl .., _, h
  | .bot, .iff .., _, h | .bot, .uni .., _, h | .bot, .exi .., _, h => by simp [eqsub] at h
  | .neg _, .atom .., _, h | .neg _, .eqf .., _, h | .neg _, .bot, _, h
  | .neg _, .conj .., _, h | .neg _, .disj .., _, h | .neg _, .impl .., _, h
  | .neg _, .iff .., _, h | .neg _, .uni .., _, h | .neg _, .exi .., _, h => by simp [eqsub] at h
  | .conj .., .atom .., _, h | .conj .., .eqf .., _, h | .conj .., .bot, _, h
  | .conj .., .neg _, _, h | .conj .., .disj .., _, h | .conj .., .impl .., _, h
  | .conj .., .iff .., _, h | .conj .., .uni .., _, h | .conj .., .exi .., _, h => by simp [eqsub] at h
  | .disj .., .atom .., _, h | .disj .., .eqf .., _, h | .disj .., .bot, _, h
  | .disj .., .neg _, _, h | .disj .., .conj .., _, h | .disj .., .impl .., _, h
  | .disj .., .iff .., _, h | .disj .., .uni .., _, h | .disj .., .exi .., _, h => by simp [eqsub] at h
  | .impl .., .atom .., _, h | .impl .., .eqf .., _, h | .impl .., .bot, _, h
  | .impl .., .neg _, _, h | .impl .., .conj .., _, h | .impl .., .disj .., _, h
  | .impl .., .iff .., _, h | .impl .., .uni .., _, h | .impl .., .exi .., _, h => by simp [eqsub] at h
  | .iff .., .atom .., _, h | .iff .., .eqf .., _, h | .iff .., .bot, _, h
  | .iff .., .neg _, _, h | .iff .., .conj .., _, h | .iff .., .disj .., _, h
  | .iff .., .impl .., _, h | .iff .., .uni .., _, h | .iff .., .exi .., _, h => by simp [eqsub] at h
  | .uni .., .atom .., _, h | .uni .., .eqf .., _, h | .uni .., .bot, _, h
  | .uni .., .neg _, _, h | .uni .., .conj .., _, h | .uni .., .disj .., _, h
  | .uni .., .impl .., _, h | .uni .., .iff .., _, h | .uni .., .exi .., _, h => by simp [eqsub] at h
  | .exi .., .atom .., _, h | .exi .., .eqf .., _, h | .exi .., .bot, _, h
  | .exi .., .neg _, _, h | .exi .., .conj .., _, h | .exi .., .disj .., _, h
  | .exi .., .impl .., _, h | .exi .., .iff .., _, h | .exi .., .uni .., _, h => by simp [eqsub] at h

/-! ## Assumptions and quantifier side conditions -/

theorem holds_append {I : Interp α} {ρ : Vr → α} {l1 l2 : List Fm} :
    holds I ρ (l1 ++ l2) ↔ holds I ρ l1 ∧ holds I ρ l2 := by
  simp only [holds, List.mem_append]
  exact ⟨fun h => ⟨fun p hp => h p (.inl hp), fun p hp => h p (.inr hp)⟩,
    fun h p hp => hp.elim (h.1 p) (h.2 p)⟩

theorem upd_self {β : Type} (f : String → β) (x : String) : upd f x (f x) = f := by
  funext y; simp only [upd]; split <;> simp_all

theorem holds_setNm {I : Interp α} {ρ : Vr → α} {a : Nm} {Γ : List Fm} (v : α)
    (arb : arbitraryIn a Γ = true) (h : holds I ρ Γ) : holds (I.setNm a v) ρ Γ := by
  intro p hp
  simp only [arbitraryIn, List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at arb
  exact (sat_names I v p ρ (arb p hp)).2 (h p hp)

theorem holds_discharge {I : Interp α} {ρ : Vr → α} {k : Nat} {g : Fm} {d : Deriv}
    (drop : holds I ρ ((dropLabel k (openAsms d)).map Prod.snd)) (hg : sat I ρ g)
    (ok : dischargeOK k g d = true) : holds I ρ (openFms d) := by
  intro p hp
  simp only [openFms, List.mem_map] at hp
  obtain ⟨⟨n, q⟩, hn, rfl⟩ := hp
  by_cases e : n = k
  · simp only [dischargeOK, List.all_eq_true, decide_eq_true_eq] at ok
    rw [ok _ hn e]; exact hg
  · exact drop _ (List.mem_map.2 ⟨(n, q), List.mem_filter.2 ⟨hn, by simpa using e⟩, rfl⟩)

theorem instOK_forall_sound {I : Interp α} {ρ : Vr → α} {x : Vr} {p q : Fm}
    (ok : instOK x p q = true) (h : sat I ρ (.uni x p)) : sat I ρ q := by
  simp only [sat] at h
  unfold instOK at ok
  split at ok
  · match hw : instWitnesses x p q, ok with
    | a :: _, _ =>
        have e := instWitnesses_sound (a := a) (by rw [hw]; exact List.mem_cons_self)
        rw [← e, sat_inst]; exact h _
  · simp only [decide_eq_true_eq] at ok
    subst ok; have := h (ρ x); rwa [upd_self] at this

theorem instOK_exists_sound {I : Interp α} {ρ : Vr → α} {x : Vr} {p q : Fm}
    (ok : instOK x p q = true) (h : sat I ρ q) : sat I ρ (.exi x p) := by
  simp only [sat]
  unfold instOK at ok
  split at ok
  · match hw : instWitnesses x p q, ok with
    | a :: _, _ =>
        have e := instWitnesses_sound (a := a) (by rw [hw]; exact List.mem_cons_self)
        rw [← e, sat_inst] at h; exact ⟨_, h⟩
  · simp only [decide_eq_true_eq] at ok
    subst ok; exact ⟨ρ x, by rwa [upd_self]⟩

theorem genOK_sound {I : Interp α} {ρ : Vr → α} {x : Vr} {p q : Fm} {Γ : List Fm}
    (ok : genOK x p q Γ = true) (valid : ∀ (J : Interp α) σ, holds J σ Γ → sat J σ q)
    (hs : holds I ρ Γ) : sat I ρ (.uni x p) := by
  simp only [sat]
  intro v
  unfold genOK at ok
  split at ok
  · simp only [List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at ok
    obtain ⟨a, aw, fresh, arb⟩ := ok
    have e := instWitnesses_sound aw
    have qJ := valid _ ρ (holds_setNm v arb hs)
    rw [← e, sat_inst] at qJ
    have nm : (I.setNm a v).nm a = v := by simp [Interp.setNm, upd]
    rw [nm] at qJ
    exact (sat_names I v p _ fresh).1 qJ
  · rename_i hx
    simp only [decide_eq_true_eq] at ok
    subst ok
    exact (sat_fvs I hx ρ v).2 (valid I ρ hs)

theorem witOK_sound {I : Interp α} {ρ : Vr → α} {x : Vr} {p f φ : Fm} {Δ Γ : List Fm}
    (ok : witOK x p f φ (Δ ++ Γ) = true) (major : sat I ρ (.exi x p))
    (branch : ∀ (J : Interp α) σ, holds J σ Γ → sat J σ f → sat J σ φ)
    (hs : holds I ρ (Δ ++ Γ)) : sat I ρ φ := by
  simp only [sat] at major
  obtain ⟨v, pv⟩ := major
  unfold witOK at ok
  split at ok
  · simp only [List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at ok
    obtain ⟨b, bw, ⟨freshp, freshφ⟩, arb⟩ := ok
    have e := instWitnesses_sound bw
    have hJ := holds_append.1 (holds_setNm v arb hs)
    have pJ := (sat_names I v p _ freshp).2 pv
    have nm : (I.setNm b v).nm b = v := by simp [Interp.setNm, upd]
    have pJ' : sat (I.setNm b v) (upd ρ x ((I.setNm b v).nm b)) p := by rw [nm]; exact pJ
    rw [← sat_inst, e] at pJ'
    exact (sat_names I v φ ρ freshφ).1 (branch _ ρ hJ.2 pJ')
  · rename_i hx
    simp only [decide_eq_true_eq] at ok
    subst ok
    exact branch I ρ (holds_append.1 hs).2 ((sat_fvs I hx ρ v).1 pv)

/-! ## Soundness of derivation trees -/

theorem derivOK_sound : ∀ (d : Deriv) (I : Interp α) (ρ : Vr → α),
    derivOK d = true → holds I ρ (openFms d) → sat I ρ d.form := by
  intro d
  induction d with
  | assume φ n | premise φ n =>
      intro I ρ _ hs; exact hs φ (by simp [openFms, openAsms])
  | mp φ d1 d2 ih1 ih2 =>
      intro I ρ ok hs
      simp only [derivOK, Bool.and_eq_true, decide_eq_true_eq] at ok
      simp only [openFms, openAsms, List.map_append, holds_append] at hs
      have h1 := ih1 I ρ ok.1.1 hs.1
      rw [ok.2] at h1
      exact h1 (ih2 I ρ ok.1.2 hs.2)
  | cp φ k g d1 ih =>
      intro I ρ ok hs
      simp only [derivOK, Bool.and_eq_true, decide_eq_true_eq] at ok
      obtain ⟨⟨ok1, rfl⟩, dk⟩ := ok
      exact fun hg => ih I ρ ok1 (holds_discharge hs hg dk)
  | raa φ k g d1 ih =>
      intro I ρ ok hs
      simp only [derivOK, Bool.and_eq_true, decide_eq_true_eq] at ok
      obtain ⟨⟨⟨ok1, rfl⟩, ef⟩, dk⟩ := ok
      intro hg
      have := ih I ρ ok1 (holds_discharge hs hg dk)
      rw [ef] at this; exact this
  | dn φ d1 ih =>
      intro I ρ ok hs
      simp only [derivOK, Bool.and_eq_true, decide_eq_true_eq] at ok
      have := ih I ρ ok.1 hs
      rw [ok.2] at this
      exact Classical.not_not.1 this
  | botI φ d1 d2 ih1 ih2 =>
      intro I ρ ok hs
      simp only [derivOK, Bool.and_eq_true, decide_eq_true_eq] at ok
      simp only [openFms, openAsms, List.map_append, holds_append] at hs
      obtain ⟨⟨⟨ok1, ok2⟩, -⟩, e⟩ := ok
      have h2 := ih2 I ρ ok2 hs.2
      rw [e] at h2
      exact (h2 (ih1 I ρ ok1 hs.1)).elim
  | andIntro φ d1 d2 ih1 ih2 =>
      intro I ρ ok hs
      simp only [derivOK, Bool.and_eq_true, decide_eq_true_eq] at ok
      simp only [openFms, openAsms, List.map_append, holds_append] at hs
      obtain ⟨⟨ok1, ok2⟩, rfl⟩ := ok
      exact ⟨ih1 I ρ ok1 hs.1, ih2 I ρ ok2 hs.2⟩
  | andElimL φ d1 ih | andElimR φ d1 ih =>
      intro I ρ ok hs
      simp only [derivOK, Bool.and_eq_true] at ok
      have h1 := ih I ρ ok.1 hs
      have m := ok.2
      simp only [Deriv.form]
      generalize d1.form = f at m h1
      cases f <;> simp at m
      subst m; simp only [sat] at h1
      first | exact h1.1 | exact h1.2
  | orIntroL φ d1 ih | orIntroR φ d1 ih =>
      intro I ρ ok hs
      simp only [derivOK, Bool.and_eq_true] at ok
      have h1 := ih I ρ ok.1 hs
      have m := ok.2
      simp only [Deriv.form]
      cases φ <;> simp at m
      rw [m] at h1; simp only [sat]
      first | exact Or.inl h1 | exact Or.inr h1
  | orElim φ d0 k1 g1 d1 k2 g2 d2 ih0 ih1 ih2 =>
      intro I ρ ok hs
      simp only [derivOK, Bool.and_eq_true, decide_eq_true_eq] at ok
      simp only [openFms, openAsms, List.map_append, holds_append] at hs
      obtain ⟨⟨⟨⟨⟨⟨⟨ok0, ok1⟩, ok2⟩, e0⟩, e1⟩, e2⟩, dk1⟩, dk2⟩ := ok
      have h0 := ih0 I ρ ok0 hs.1.1
      rw [e0] at h0
      rcases h0 with h | h
      · rw [← e1]; exact ih1 I ρ ok1 (holds_discharge hs.1.2 h dk1)
      · rw [← e2]; exact ih2 I ρ ok2 (holds_discharge hs.2 h dk2)
  | iffIntro φ d1 d2 ih1 ih2 =>
      intro I ρ ok hs
      simp only [derivOK, Bool.and_eq_true] at ok
      simp only [openFms, openAsms, List.map_append, holds_append] at hs
      have h1 := ih1 I ρ ok.1.1 hs.1
      have h2 := ih2 I ρ ok.1.2 hs.2
      have m := ok.2
      simp only [Deriv.form]
      cases φ <;> simp at m
      rw [m.1] at h1; rw [m.2] at h2
      exact ⟨h1, h2⟩
  | iffElimL φ d1 ih | iffElimR φ d1 ih =>
      intro I ρ ok hs
      simp only [derivOK, Bool.and_eq_true] at ok
      have h1 := ih I ρ ok.1 hs
      have m := ok.2
      simp only [Deriv.form]
      cases φ <;> simp at m
      rw [m] at h1
      first | exact h1.1 | exact h1.2
  | forallElim φ d1 ih =>
      intro I ρ ok hs
      simp only [derivOK, Bool.and_eq_true] at ok
      have h1 := ih I ρ ok.1 hs
      have m := ok.2
      simp only [Deriv.form]
      generalize d1.form = f at m h1
      cases f <;> simp at m
      exact instOK_forall_sound m h1
  | forallIntro φ d1 ih =>
      intro I ρ ok hs
      simp only [derivOK, Bool.and_eq_true] at ok
      have m := ok.2
      simp only [Deriv.form]
      cases φ <;> simp only [Bool.false_eq_true] at m
      exact genOK_sound m (fun J σ h => ih J σ ok.1 h) hs
  | existsIntro φ d1 ih =>
      intro I ρ ok hs
      simp only [derivOK, Bool.and_eq_true] at ok
      have h1 := ih I ρ ok.1 hs
      have m := ok.2
      simp only [Deriv.form]
      cases φ <;> simp only [Bool.false_eq_true] at m
      exact instOK_exists_sound m h1
  | existsElim φ d0 k g d1 ih0 ih1 =>
      intro I ρ ok hs
      simp only [derivOK, Bool.and_eq_true, decide_eq_true_eq] at ok
      obtain ⟨⟨⟨⟨ok0, ok1⟩, e⟩, dk⟩, m⟩ := ok
      simp only [openFms, openAsms, List.map_append, holds_append] at hs
      have h0 := ih0 I ρ ok0 hs.1
      simp only [Deriv.form]
      generalize d0.form = f at m h0
      cases f <;> simp only [Bool.false_eq_true] at m
      exact witOK_sound m h0 (fun J σ hd hf => e ▸ ih1 J σ ok1 (holds_discharge hd hf dk))
        (holds_append.2 hs)
  | eqIntro φ =>
      intro I ρ ok _
      simp only [derivOK] at ok
      simp only [Deriv.form]
      match φ, ok with
      | .eqf (.nm a) (.nm b), ok =>
          simp only [decide_eq_true_eq] at ok; subst ok; simp only [sat]
  | eqElim φ d1 d2 ih1 ih2 =>
      intro I ρ ok hs
      simp only [derivOK, Bool.and_eq_true] at ok
      simp only [openFms, openAsms, List.map_append, holds_append] at hs
      have h1 := ih1 I ρ ok.1.1 hs.1
      have h2 := ih2 I ρ ok.1.2 hs.2
      have m := ok.2
      simp only [Deriv.form]
      generalize d1.form = f at m h1
      match f, m, h1 with
      | .eqf (.nm a) (.nm b), m, h1 =>
          exact (eqsub_sound I h1 _ _ ρ m).1 h2
  | reit φ d1 ih =>
      intro I ρ ok hs
      simp only [derivOK, Bool.and_eq_true, decide_eq_true_eq] at ok
      rw [ok.2]; exact ih I ρ ok.1 hs

/-! ## Soundness of the Lemmon system -/

theorem lemmon_semantic_soundness {Γ : List Fm} {φ : Fm} (h : Γ ⊢L φ) (I : Interp α) :
    modelEntails I Γ φ := by
  obtain ⟨P, corr, ne, pre, c⟩ := h
  obtain ⟨d, -, ok, mem, rfl⟩ := unfolding_sequent corr ne c
  intro ρ hΓ
  exact derivOK_sound d I ρ ok (fun p hp => hΓ p ((pre p).1 ((mem p).1 hp)))

/-! ## The root-scope hole

Without `concludesAtTop`, a proof could end inside an undischarged subproof and the
Fitch turnstile would prove `[] ⊢F Pf`.  The witnesses satisfy every other conjunct
of `fitchWF`, and a nonempty body does not help. -/

def openAssumptionFitch : FitchProof := [.sub 1 Pf []]

theorem openAssumptionFitch_rejected : ¬ fitchCorrect openAssumptionFitch := by decide +kernel

theorem openAssumptionFitch_fails_only_root_scope :
    ((flatten openAssumptionFitch).map FLine.flNum).Pairwise (· < ·) ∧
    noAssumeLinesItems openAssumptionFitch = true ∧
    premisesFirst openAssumptionFitch = true ∧
    lastIsLineItems openAssumptionFitch = true ∧
    (flatten openAssumptionFitch).all (citationOK openAssumptionFitch) = true ∧
    concludesAtTop openAssumptionFitch = false := by decide +kernel

def openAssumptionReit : FitchProof := [.sub 1 Pf [.line 2 Pf (.reit 1)]]

theorem openAssumptionReit_satisfies_the_original_six :
    ((flatten openAssumptionReit).map FLine.flNum).Pairwise (· < ·) ∧
    noAssumeLinesItems openAssumptionReit = true ∧
    (flatten openAssumptionReit).all (fun fl => fl.flRule != .premise || fl.flScope.isEmpty) = true ∧
    premisesFirst openAssumptionReit = true ∧
    lastIsLineItems openAssumptionReit = true ∧
    (flatten openAssumptionReit).all (citationOK openAssumptionReit) = true := by decide +kernel

theorem openAssumptionReit_sequent :
    fitchPremises openAssumptionReit = [] ∧ fitchConclusion openAssumptionReit = some Pf ∧
    concludesAtTop openAssumptionReit = false ∧ ¬ fitchCorrect openAssumptionReit := by
  decide +kernel

/-! ## Soundness of the Fitch turnstile -/

theorem modelEntails_mono {I : Interp α} {Γ Δ : List Fm} {φ : Fm} (h : modelEntails I Γ φ)
    (sub : ∀ q ∈ Γ, q ∈ Δ) : modelEntails I Δ φ :=
  fun ρ hΔ => h ρ (fun q hq => hΔ q (sub q hq))

theorem delta_fms (F : FitchProof) : (δ F).map PLine.formula = (flatten F).map FLine.flFm := by
  simp [delta, deltaAux_fms]

theorem delta_openPremises_sub {F : FitchProof} (wf : fitchWF F) (ne : F ≠ []) :
    ∀ q ∈ openPremises (δ F), q ∈ fitchPremises F := by
  obtain ⟨fl, hfl, top⟩ := flatten_last_top wf.2.2.2.2.2.1 ne
  have nd : ((δ F).map PLine.lineNumber).Nodup := by rw [delta_nums]; exact fitchWF_nodup wf
  have hn : ((δ F).map PLine.lineNumber).getLast? = some fl.flNum := by
    rw [delta_nums, List.getLast?_map, hfl]; rfl
  rw [List.getLast?_map] at hn
  obtain ⟨l, hl, ln⟩ := Option.map_eq_some_iff.1 hn
  have flm : fl ∈ flatten F := List.mem_of_getLast? hfl
  have refs : ∀ n ∈ l.references, n ∈ premiseLines F := by
    intro n hn'
    have := proposition_5 wf l (List.mem_of_getLast? hl) n hn'
    simp only [scopeOf, NSet.mem_ofList, List.mem_append, ln, scopePath_eq wf flm, top] at this
    simpa using this
  intro q hq
  simp only [openPremises, hl, depFms, List.mem_map, List.mem_filter, decide_eq_true_eq] at hq
  obtain ⟨l', ⟨hl', hr⟩, rfl⟩ := hq
  have hp := refs _ hr
  simp only [premiseLines, List.mem_map, List.mem_filter] at hp
  obtain ⟨fl', ⟨hfl', hprem⟩, e⟩ := hp
  have A := (delta_lookup wf hfl').1
  rw [e, fmAt, lookupLine_mem nd hl'] at A
  simp only [Option.map_some, Option.some.injEq] at A
  rw [A]
  simp only [fitchPremises, List.mem_map, List.mem_filter]
  exact ⟨fl', ⟨hfl', hprem⟩, rfl⟩

/-- Both turnstiles are sound; the Fitch one needs `concludesAtTop` (see the witnesses above). -/
theorem fitch_semantic_soundness {Γ : List Fm} {φ : Fm} (h : Γ ⊢F φ) (I : Interp α) :
    modelEntails I Γ φ := by
  obtain ⟨F, ok, pre, concl⟩ := h
  have ne : F ≠ [] := by rintro rfl; simp [fitchConclusion, flatten, flatItems] at concl
  have dc : conclusion (δ F) = some φ := by
    rw [conclusion, ← List.getLast?_map, delta_fms, List.getLast?_map]; exact concl
  have dne : δ F ≠ [] := by rintro e; rw [e] at dc; simp [conclusion] at dc
  have L : openPremises (δ F) ⊢L φ := ⟨δ F, theorem_4_forward ok, dne, fun _ => Iff.rfl, dc⟩
  exact modelEntails_mono (lemmon_semantic_soundness L I)
    (fun q hq => (pre q).1 (delta_openPremises_sub ok.1 ne q hq))

end LF
