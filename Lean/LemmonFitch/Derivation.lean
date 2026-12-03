/-
Port of LF_Derivation.thy (Section 5 of the paper): derivations as trees whose
root is the conclusion, their correctness predicate, and Lemma 23 (Renaming)
with Corollary 24.  Each node carries its formula as its first field.
-/
import LemmonFitch.Positional

set_option linter.unusedVariables false

namespace LF

/-! ## Renaming at the level of formulas -/

/-- The renaming map on names. -/
def rnn (a b c : Nm) : Nm := if c = a then b else c

theorem Trm.names_rn {a b c : Nm} (t : Trm) :
    c ∈ (t.rn a b).names ↔ ∃ c' ∈ t.names, rnn a b c' = c := by
  cases t <;> simp [Trm.rn, Trm.names, rnn, eq_comm]

theorem Fm.names_rn {a b c : Nm} : ∀ p : Fm, c ∈ (p.rn a b).names ↔ ∃ c' ∈ p.names, rnn a b c' = c
  | .atom P ts => by
      simp only [Fm.rn, Fm.names, List.mem_flatten, List.mem_map]
      constructor
      · rintro ⟨_, ⟨t', ⟨t, ht, rfl⟩, rfl⟩, hc⟩
        obtain ⟨c', h1, h2⟩ := (Trm.names_rn t).1 hc
        exact ⟨c', ⟨_, ⟨t, ht, rfl⟩, h1⟩, h2⟩
      · rintro ⟨c', ⟨_, ⟨t, ht, rfl⟩, h1⟩, h2⟩
        exact ⟨_, ⟨_, ⟨t, ht, rfl⟩, rfl⟩, (Trm.names_rn t).2 ⟨c', h1, h2⟩⟩
  | .eqf t u => by
      simp only [Fm.rn, Fm.names, List.mem_append, Trm.names_rn]
      constructor
      · rintro (⟨c', h, e⟩ | ⟨c', h, e⟩) <;> exact ⟨c', by simp [h], e⟩
      · rintro ⟨c', h | h, e⟩
        · exact .inl ⟨c', h, e⟩
        · exact .inr ⟨c', h, e⟩
  | .bot => by simp [Fm.rn, Fm.names]
  | .neg p => by simp only [Fm.rn, Fm.names]; exact Fm.names_rn p
  | .conj p q | .disj p q | .impl p q | .iff p q => by
      simp only [Fm.rn, Fm.names, List.mem_append, Fm.names_rn p, Fm.names_rn q]
      constructor
      · rintro (⟨c', h, e⟩ | ⟨c', h, e⟩) <;> exact ⟨c', by simp [h], e⟩
      · rintro ⟨c', h | h, e⟩
        · exact .inl ⟨c', h, e⟩
        · exact .inr ⟨c', h, e⟩
  | .uni _ p | .exi _ p => by simp only [Fm.rn, Fm.names]; exact Fm.names_rn p

theorem Trm.fvs_rn (a b : Nm) (t : Trm) : (t.rn a b).fvs = t.fvs := by cases t <;> rfl

theorem Fm.fvs_rn (a b : Nm) : ∀ p : Fm, (p.rn a b).fvs = p.fvs
  | .atom P ts => by
      simp only [Fm.rn, Fm.fvs, List.map_map]
      congr 1; apply List.map_congr_left; intro t _; exact Trm.fvs_rn a b t
  | .eqf t u => by simp [Fm.rn, Fm.fvs, Trm.fvs_rn]
  | .bot => rfl
  | .neg p => by simp [Fm.rn, Fm.fvs, Fm.fvs_rn a b p]
  | .conj p q | .disj p q | .impl p q | .iff p q => by
      simp [Fm.rn, Fm.fvs, Fm.fvs_rn a b p, Fm.fvs_rn a b q]
  | .uni _ p | .exi _ p => by simp [Fm.rn, Fm.fvs, Fm.fvs_rn a b p]

theorem Trm.rn_inst (a b : Nm) (x : Vr) (c : Nm) (t : Trm) :
    (t.inst x c).rn a b = (t.rn a b).inst x (rnn a b c) := by
  cases t with
  | nm _ => rfl
  | vr y => by_cases h : x = y <;> simp [Trm.inst, Trm.rn, rnn, h]

theorem Fm.rn_inst (a b : Nm) (x : Vr) (c : Nm) : ∀ p : Fm,
    (p.inst x c).rn a b = (p.rn a b).inst x (rnn a b c)
  | .atom P ts => by
      simp only [Fm.inst, Fm.rn, List.map_map, Fm.atom.injEq, true_and]
      apply List.map_congr_left; intro t _; exact Trm.rn_inst a b x c t
  | .eqf t u => by simp [Fm.inst, Fm.rn, Trm.rn_inst]
  | .bot => rfl
  | .neg p => by simp [Fm.inst, Fm.rn, Fm.rn_inst a b x c p]
  | .conj p q | .disj p q | .impl p q | .iff p q => by
      simp [Fm.inst, Fm.rn, Fm.rn_inst a b x c p, Fm.rn_inst a b x c q]
  | .uni y p | .exi y p => by
      simp only [Fm.inst, Fm.rn]; split <;> simp [Fm.rn_inst a b x c p]

/-- A name absent from `p`, renamed, stays absent from the renamed `p`, given `b` fresh. -/
theorem occurs_rn_notin {a b c : Nm} {q : Fm} (hc : c ∉ q.names) (hb : b ∉ q.names) (cb : c ≠ b) :
    rnn a b c ∉ (q.rn a b).names := by
  rw [Fm.names_rn]
  rintro ⟨c', h1, h2⟩
  simp only [rnn] at h2
  split at h2 <;> split at h2 <;> subst_vars <;> simp_all

/-! ## Derivations -/

/-- Assumptions with a given label removed. -/
def dropLabel (k : Nat) (Γ : List (Nat × Fm)) : List (Nat × Fm) := Γ.filter (fun nf => nf.1 ≠ k)

inductive Deriv where
  | assume (φ : Fm) (n : Nat)  -- discharged by an ancestor
  | premise (φ : Fm) (n : Nat)  -- never discharged
  | mp (φ : Fm) (d1 : Deriv) (d2 : Deriv)
  | cp (φ : Fm) (k : Nat) (g : Fm) (d1 : Deriv)  -- discharges the assumption labelled k
  | raa (φ : Fm) (k : Nat) (g : Fm) (d1 : Deriv)
  | dn (φ : Fm) (d1 : Deriv)
  | botI (φ : Fm) (d1 : Deriv) (d2 : Deriv)
  | andIntro (φ : Fm) (d1 : Deriv) (d2 : Deriv)
  | andElimL (φ : Fm) (d1 : Deriv)
  | andElimR (φ : Fm) (d1 : Deriv)
  | orIntroL (φ : Fm) (d1 : Deriv)
  | orIntroR (φ : Fm) (d1 : Deriv)
  | orElim (φ : Fm) (d0 : Deriv) (k1 : Nat) (g1 : Fm) (d1 : Deriv) (k2 : Nat) (g2 : Fm) (d2 : Deriv)  -- the disjunction, then two labelled branches
  | iffIntro (φ : Fm) (d1 : Deriv) (d2 : Deriv)
  | iffElimL (φ : Fm) (d1 : Deriv)
  | iffElimR (φ : Fm) (d1 : Deriv)
  | forallElim (φ : Fm) (d1 : Deriv)
  | forallIntro (φ : Fm) (d1 : Deriv)
  | existsIntro (φ : Fm) (d1 : Deriv)
  | existsElim (φ : Fm) (d0 : Deriv) (k : Nat) (g : Fm) (d1 : Deriv)
  | eqIntro (φ : Fm)
  | eqElim (φ : Fm) (d1 : Deriv) (d2 : Deriv)
  | reit (φ : Fm) (d1 : Deriv)  -- not one of the twenty-one
  deriving DecidableEq, Repr

namespace Deriv

def form : Deriv → Fm
  | .assume φ n => φ
  | .premise φ n => φ
  | .mp φ d1 d2 => φ
  | .cp φ k g d1 => φ
  | .raa φ k g d1 => φ
  | .dn φ d1 => φ
  | .botI φ d1 d2 => φ
  | .andIntro φ d1 d2 => φ
  | .andElimL φ d1 => φ
  | .andElimR φ d1 => φ
  | .orIntroL φ d1 => φ
  | .orIntroR φ d1 => φ
  | .orElim φ d0 k1 g1 d1 k2 g2 d2 => φ
  | .iffIntro φ d1 d2 => φ
  | .iffElimL φ d1 => φ
  | .iffElimR φ d1 => φ
  | .forallElim φ d1 => φ
  | .forallIntro φ d1 => φ
  | .existsIntro φ d1 => φ
  | .existsElim φ d0 k g d1 => φ
  | .eqIntro φ  => φ
  | .eqElim φ d1 d2 => φ
  | .reit φ d1 => φ

def subDerivs : Deriv → List Deriv
  | .assume φ n => []
  | .premise φ n => []
  | .mp φ d1 d2 => [d1, d2]
  | .cp φ k g d1 => [d1]
  | .raa φ k g d1 => [d1]
  | .dn φ d1 => [d1]
  | .botI φ d1 d2 => [d1, d2]
  | .andIntro φ d1 d2 => [d1, d2]
  | .andElimL φ d1 => [d1]
  | .andElimR φ d1 => [d1]
  | .orIntroL φ d1 => [d1]
  | .orIntroR φ d1 => [d1]
  | .orElim φ d0 k1 g1 d1 k2 g2 d2 => [d0, d1, d2]
  | .iffIntro φ d1 d2 => [d1, d2]
  | .iffElimL φ d1 => [d1]
  | .iffElimR φ d1 => [d1]
  | .forallElim φ d1 => [d1]
  | .forallIntro φ d1 => [d1]
  | .existsIntro φ d1 => [d1]
  | .existsElim φ d0 k g d1 => [d0, d1]
  | .eqIntro φ  => []
  | .eqElim φ d1 d2 => [d1, d2]
  | .reit φ d1 => [d1]

def ruleFms : Deriv → List Fm
  | .assume φ n => []
  | .premise φ n => []
  | .mp φ d1 d2 => []
  | .cp φ k g d1 => [g]
  | .raa φ k g d1 => [g]
  | .dn φ d1 => []
  | .botI φ d1 d2 => []
  | .andIntro φ d1 d2 => []
  | .andElimL φ d1 => []
  | .andElimR φ d1 => []
  | .orIntroL φ d1 => []
  | .orIntroR φ d1 => []
  | .orElim φ d0 k1 g1 d1 k2 g2 d2 => [g1, g2]
  | .iffIntro φ d1 d2 => []
  | .iffElimL φ d1 => []
  | .iffElimR φ d1 => []
  | .forallElim φ d1 => []
  | .forallIntro φ d1 => []
  | .existsIntro φ d1 => []
  | .existsElim φ d0 k g d1 => [g]
  | .eqIntro φ  => []
  | .eqElim φ d1 d2 => []
  | .reit φ d1 => []

def namesD : Deriv → List Nm
  | .assume φ n => φ.names
  | .premise φ n => φ.names
  | .mp φ d1 d2 => φ.names ++ namesD d1 ++ namesD d2
  | .cp φ k g d1 => φ.names ++ g.names ++ namesD d1
  | .raa φ k g d1 => φ.names ++ g.names ++ namesD d1
  | .dn φ d1 => φ.names ++ namesD d1
  | .botI φ d1 d2 => φ.names ++ namesD d1 ++ namesD d2
  | .andIntro φ d1 d2 => φ.names ++ namesD d1 ++ namesD d2
  | .andElimL φ d1 => φ.names ++ namesD d1
  | .andElimR φ d1 => φ.names ++ namesD d1
  | .orIntroL φ d1 => φ.names ++ namesD d1
  | .orIntroR φ d1 => φ.names ++ namesD d1
  | .orElim φ d0 k1 g1 d1 k2 g2 d2 => φ.names ++ g1.names ++ g2.names ++ namesD d0 ++ namesD d1 ++ namesD d2
  | .iffIntro φ d1 d2 => φ.names ++ namesD d1 ++ namesD d2
  | .iffElimL φ d1 => φ.names ++ namesD d1
  | .iffElimR φ d1 => φ.names ++ namesD d1
  | .forallElim φ d1 => φ.names ++ namesD d1
  | .forallIntro φ d1 => φ.names ++ namesD d1
  | .existsIntro φ d1 => φ.names ++ namesD d1
  | .existsElim φ d0 k g d1 => φ.names ++ g.names ++ namesD d0 ++ namesD d1
  | .eqIntro φ  => φ.names
  | .eqElim φ d1 d2 => φ.names ++ namesD d1 ++ namesD d2
  | .reit φ d1 => φ.names ++ namesD d1

def openAsms : Deriv → List (Nat × Fm)
  | .assume φ n => [(n, φ)]
  | .premise φ n => [(n, φ)]
  | .mp φ d1 d2 => openAsms d1 ++ openAsms d2
  | .cp φ k g d1 => dropLabel k (openAsms d1)
  | .raa φ k g d1 => dropLabel k (openAsms d1)
  | .dn φ d1 => openAsms d1
  | .botI φ d1 d2 => openAsms d1 ++ openAsms d2
  | .andIntro φ d1 d2 => openAsms d1 ++ openAsms d2
  | .andElimL φ d1 => openAsms d1
  | .andElimR φ d1 => openAsms d1
  | .orIntroL φ d1 => openAsms d1
  | .orIntroR φ d1 => openAsms d1
  | .orElim φ d0 k1 g1 d1 k2 g2 d2 => openAsms d0 ++ dropLabel k1 (openAsms d1) ++ dropLabel k2 (openAsms d2)
  | .iffIntro φ d1 d2 => openAsms d1 ++ openAsms d2
  | .iffElimL φ d1 => openAsms d1
  | .iffElimR φ d1 => openAsms d1
  | .forallElim φ d1 => openAsms d1
  | .forallIntro φ d1 => openAsms d1
  | .existsIntro φ d1 => openAsms d1
  | .existsElim φ d0 k g d1 => openAsms d0 ++ dropLabel k (openAsms d1)
  | .eqIntro φ  => []
  | .eqElim φ d1 d2 => openAsms d1 ++ openAsms d2
  | .reit φ d1 => openAsms d1

def rnD (a b : Nm) : Deriv → Deriv
  | .assume φ n => .assume (φ.rn a b) n
  | .premise φ n => .premise (φ.rn a b) n
  | .mp φ d1 d2 => .mp (φ.rn a b) (rnD a b d1) (rnD a b d2)
  | .cp φ k g d1 => .cp (φ.rn a b) k (g.rn a b) (rnD a b d1)
  | .raa φ k g d1 => .raa (φ.rn a b) k (g.rn a b) (rnD a b d1)
  | .dn φ d1 => .dn (φ.rn a b) (rnD a b d1)
  | .botI φ d1 d2 => .botI (φ.rn a b) (rnD a b d1) (rnD a b d2)
  | .andIntro φ d1 d2 => .andIntro (φ.rn a b) (rnD a b d1) (rnD a b d2)
  | .andElimL φ d1 => .andElimL (φ.rn a b) (rnD a b d1)
  | .andElimR φ d1 => .andElimR (φ.rn a b) (rnD a b d1)
  | .orIntroL φ d1 => .orIntroL (φ.rn a b) (rnD a b d1)
  | .orIntroR φ d1 => .orIntroR (φ.rn a b) (rnD a b d1)
  | .orElim φ d0 k1 g1 d1 k2 g2 d2 => .orElim (φ.rn a b) (rnD a b d0) k1 (g1.rn a b) (rnD a b d1) k2 (g2.rn a b) (rnD a b d2)
  | .iffIntro φ d1 d2 => .iffIntro (φ.rn a b) (rnD a b d1) (rnD a b d2)
  | .iffElimL φ d1 => .iffElimL (φ.rn a b) (rnD a b d1)
  | .iffElimR φ d1 => .iffElimR (φ.rn a b) (rnD a b d1)
  | .forallElim φ d1 => .forallElim (φ.rn a b) (rnD a b d1)
  | .forallIntro φ d1 => .forallIntro (φ.rn a b) (rnD a b d1)
  | .existsIntro φ d1 => .existsIntro (φ.rn a b) (rnD a b d1)
  | .existsElim φ d0 k g d1 => .existsElim (φ.rn a b) (rnD a b d0) k (g.rn a b) (rnD a b d1)
  | .eqIntro φ  => .eqIntro (φ.rn a b) 
  | .eqElim φ d1 d2 => .eqElim (φ.rn a b) (rnD a b d1) (rnD a b d2)
  | .reit φ d1 => .reit (φ.rn a b) (rnD a b d1)

def openFms (d : Deriv) : List Fm := (openAsms d).map Prod.snd

def dischargeOK (k : Nat) (g : Fm) (d : Deriv) : Bool :=
  (openAsms d).all (fun nf => decide (nf.1 = k → nf.2 = g))

def derivOK : Deriv → Bool
  | .assume _ _ => true
  | .premise _ _ => true
  | .mp φ d1 d2 => derivOK d1 && derivOK d2 && decide (d1.form = .impl d2.form φ)
  | .cp φ k g d1 => derivOK d1 && decide (φ = .impl g d1.form) && dischargeOK k g d1
  | .raa φ k g d1 => derivOK d1 && decide (φ = .neg g) && decide (d1.form = .bot) && dischargeOK k g d1
  | .dn φ d1 => derivOK d1 && decide (d1.form = .neg (.neg φ))
  | .botI φ d1 d2 => derivOK d1 && derivOK d2 && decide (φ = .bot) && decide (d2.form = .neg d1.form)
  | .andIntro φ d1 d2 => derivOK d1 && derivOK d2 && decide (φ = .conj d1.form d2.form)
  | .andElimL φ d1 => derivOK d1 && (match d1.form with | .conj p _ => decide (φ = p) | _ => false)
  | .andElimR φ d1 => derivOK d1 && (match d1.form with | .conj _ q => decide (φ = q) | _ => false)
  | .orIntroL φ d1 => derivOK d1 && (match φ with | .disj p _ => decide (d1.form = p) | _ => false)
  | .orIntroR φ d1 => derivOK d1 && (match φ with | .disj _ q => decide (d1.form = q) | _ => false)
  | .orElim φ d0 k1 g1 d1 k2 g2 d2 =>
      derivOK d0 && derivOK d1 && derivOK d2 && decide (d0.form = .disj g1 g2) &&
      decide (d1.form = φ) && decide (d2.form = φ) && dischargeOK k1 g1 d1 && dischargeOK k2 g2 d2
  | .iffIntro φ d1 d2 => derivOK d1 && derivOK d2 &&
      (match φ with | .iff p q => decide (d1.form = .impl p q) && decide (d2.form = .impl q p) | _ => false)
  | .iffElimL φ d1 => derivOK d1 && (match φ with | .impl p q => decide (d1.form = .iff p q) | _ => false)
  | .iffElimR φ d1 => derivOK d1 && (match φ with | .impl q p => decide (d1.form = .iff p q) | _ => false)
  | .forallElim φ d1 => derivOK d1 && (match d1.form with | .uni x p => instOK x p φ | _ => false)
  | .forallIntro φ d1 => derivOK d1 &&
      (match φ with | .uni x p => genOK x p d1.form (openFms d1) | _ => false)
  | .existsIntro φ d1 => derivOK d1 && (match φ with | .exi x p => instOK x p d1.form | _ => false)
  | .existsElim φ d0 k g d1 =>
      derivOK d0 && derivOK d1 && decide (d1.form = φ) && dischargeOK k g d1 &&
      (match d0.form with
       | .exi x p => witOK x p g φ (openFms d0 ++ (dropLabel k (openAsms d1)).map Prod.snd)
       | _ => false)
  | .eqIntro φ => (match φ with | .eqf (.nm a) (.nm b) => decide (a = b) | _ => false)
  | .eqElim φ d1 d2 => derivOK d1 && derivOK d2 &&
      (match d1.form with | .eqf (.nm a) (.nm b) => eqsub a b d2.form φ | _ => false)
  | .reit φ d1 => derivOK d1 && decide (φ = d1.form)

end Deriv

open Deriv

/-- `d` derives the Lemmon sequent `Γ ⊢ ψ`: assumptions compared as sets. -/
def derivOf (d : Deriv) (Γ : List Fm) (ψ : Fm) : Prop :=
  derivOK d = true ∧ (∀ f, f ∈ openFms d ↔ f ∈ Γ) ∧ d.form = ψ

theorem derivOf_self {d : Deriv} (h : derivOK d = true) : derivOf d (openFms d) d.form :=
  ⟨h, fun _ => Iff.rfl, rfl⟩

/-! ## Renaming a derivation -/

theorem form_rnD (a b : Nm) (d : Deriv) : (rnD a b d).form = d.form.rn a b := by cases d <;> rfl

theorem openAsms_rnD (a b : Nm) (d : Deriv) :
    openAsms (rnD a b d) = (openAsms d).map (fun nf => (nf.1, nf.2.rn a b)) := by
  induction d <;> simp_all [rnD, openAsms, dropLabel, List.filter_map, Function.comp_def]

theorem openFms_rnD (a b : Nm) (d : Deriv) : openFms (rnD a b d) = (openFms d).map (Fm.rn a b) := by
  simp [openFms, openAsms_rnD]

theorem namesD_rnD (a b c : Nm) (d : Deriv) :
    c ∈ namesD (rnD a b d) ↔ ∃ c' ∈ namesD d, rnn a b c' = c := by
  induction d <;> simp_all [rnD, namesD, Fm.names_rn, or_and_right, exists_or]

theorem dischargeOK_rnD {a b : Nm} {k : Nat} {g : Fm} {d : Deriv} (h : dischargeOK k g d = true) :
    dischargeOK k (g.rn a b) (rnD a b d) = true := by
  simp only [dischargeOK, List.all_eq_true, decide_eq_true_eq, openAsms_rnD, List.mem_map] at h ⊢
  rintro _ ⟨nf, hnf, rfl⟩ e
  simp only at e ⊢; rw [h nf hnf e]

theorem names_openAsms {d : Deriv} {n : Nat} {f : Fm} {c : Nm} (h : (n, f) ∈ openAsms d)
    (hc : c ∈ f.names) : c ∈ namesD d := by
  induction d <;> simp_all [openAsms, namesD, dropLabel] <;> grind

theorem names_form (d : Deriv) {c : Nm} (hc : c ∈ d.form.names) : c ∈ namesD d := by
  cases d <;> simp_all [namesD, Deriv.form]

/-! ## Renaming preserves the side conditions -/

theorem eqsubT_rn {a b c e : Nm} {t u : Trm} (h : eqsubT c e t u = true) :
    eqsubT (rnn a b c) (rnn a b e) (t.rn a b) (u.rn a b) = true := by
  cases t <;> cases u <;> simp only [eqsubT, Trm.rn, Bool.or_eq_true, decide_eq_true_eq,
    Bool.and_eq_true, reduceCtorEq] at h ⊢
  · rcases h with rfl | ⟨rfl, rfl⟩
    · exact .inl rfl
    · exact .inr ⟨rfl, rfl⟩
  · exact h

theorem eqsubTs_rn {a b c e : Nm} : ∀ {ts us : List Trm}, eqsubTs c e ts us = true →
    eqsubTs (rnn a b c) (rnn a b e) (ts.map (Trm.rn a b)) (us.map (Trm.rn a b)) = true
  | [], [], _ => rfl
  | t :: ts, u :: us, h => by
      simp only [eqsubTs, Bool.and_eq_true, List.map_cons] at h ⊢
      exact ⟨eqsubT_rn h.1, eqsubTs_rn h.2⟩
  | [], _ :: _, h | _ :: _, [], h => by simp [eqsubTs] at h

theorem eqsub_rn {a b c e : Nm} : ∀ {p q : Fm}, eqsub c e p q = true →
    eqsub (rnn a b c) (rnn a b e) (p.rn a b) (q.rn a b) = true := by
  intro p
  induction p with
  | atom P ts =>
      intro q h; cases q <;> simp only [eqsub, Fm.rn, Bool.and_eq_true, reduceCtorEq] at h ⊢
      exact ⟨h.1, eqsubTs_rn h.2⟩
  | eqf t u =>
      intro q h; cases q <;> simp only [eqsub, Fm.rn, Bool.and_eq_true, reduceCtorEq] at h ⊢
      exact ⟨eqsubT_rn h.1, eqsubT_rn h.2⟩
  | bot => intro q h; cases q <;> simp_all [eqsub, Fm.rn]
  | neg p ih => intro q h; cases q <;> simp_all [eqsub, Fm.rn]
  | conj p p' ih ih' | disj p p' ih ih' | impl p p' ih ih' | iff p p' ih ih' =>
      intro q h; cases q <;> simp only [eqsub, Fm.rn, Bool.and_eq_true, reduceCtorEq] at h ⊢
      exact ⟨ih h.1, ih' h.2⟩
  | uni x p ih | exi x p ih =>
      intro q h; cases q <;> simp only [eqsub, Fm.rn, Bool.and_eq_true, reduceCtorEq] at h ⊢
      exact ⟨h.1, ih h.2⟩

theorem witness_names {x : Vr} {p q : Fm} {c : Nm} (h : c ∈ instWitnesses x p q) : c ∈ q.names := by
  unfold instWitnesses at h; split at h
  · exact (List.mem_filter.1 h).1
  · simp at h

theorem instOK_rn {a b : Nm} {x : Vr} {p q : Fm} (h : instOK x p q = true) :
    instOK x (p.rn a b) (q.rn a b) = true := by
  unfold instOK at h ⊢
  rw [Fm.fvs_rn]
  split
  · rename_i hx
    simp only [hx, ite_true, Bool.not_eq_true', List.isEmpty_eq_false_iff_exists_mem] at h ⊢
    obtain ⟨c, hc⟩ := h
    have e := instWitnesses_sound hc
    exact ⟨_, instWitnesses_complete (by rwa [Fm.fvs_rn]) (by rw [← Fm.rn_inst, e])⟩
  · rename_i hx; simp only [hx, ite_false, decide_eq_true_eq] at h ⊢; rw [h]

theorem arbitraryIn_rn {a b c : Nm} {As : List Fm} (h : arbitraryIn c As = true)
    (hb : ∀ f ∈ As, b ∉ f.names) (cb : c ≠ b) : arbitraryIn (rnn a b c) (As.map (Fm.rn a b)) = true := by
  simp only [arbitraryIn, List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    List.mem_map] at h ⊢
  rintro _ ⟨f, hf, rfl⟩
  exact occurs_rn_notin (h f hf) (hb f hf) cb

theorem genOK_rn {a b : Nm} {x : Vr} {p ψ : Fm} {As : List Fm} (h : genOK x p ψ As = true)
    (bp : b ∉ p.names) (bψ : b ∉ ψ.names) (bA : ∀ f ∈ As, b ∉ f.names) :
    genOK x (p.rn a b) (ψ.rn a b) (As.map (Fm.rn a b)) = true := by
  unfold genOK at h ⊢
  rw [Fm.fvs_rn]
  split
  · rename_i hx
    simp only [hx, ite_true, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not] at h ⊢
    obtain ⟨c, hc, cp, cA⟩ := h
    have cb : c ≠ b := fun e => bψ (e ▸ witness_names hc)
    refine ⟨rnn a b c, instWitnesses_complete (by rwa [Fm.fvs_rn])
      (by rw [← Fm.rn_inst, instWitnesses_sound hc]), occurs_rn_notin cp bp cb, arbitraryIn_rn cA bA cb⟩
  · rename_i hx; simp only [hx, ite_false, decide_eq_true_eq] at h ⊢; rw [h]

theorem witOK_rn {a b : Nm} {x : Vr} {p ψ φ : Fm} {As : List Fm} (h : witOK x p ψ φ As = true)
    (bp : b ∉ p.names) (bψ : b ∉ ψ.names) (bφ : b ∉ φ.names) (bA : ∀ f ∈ As, b ∉ f.names) :
    witOK x (p.rn a b) (ψ.rn a b) (φ.rn a b) (As.map (Fm.rn a b)) = true := by
  unfold witOK at h ⊢
  rw [Fm.fvs_rn]
  split
  · rename_i hx
    simp only [hx, ite_true, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not] at h ⊢
    obtain ⟨c, hc, ⟨cp, cφ⟩, cA⟩ := h
    have cb : c ≠ b := fun e => bψ (e ▸ witness_names hc)
    refine ⟨rnn a b c, instWitnesses_complete (by rwa [Fm.fvs_rn])
      (by rw [← Fm.rn_inst, instWitnesses_sound hc]),
      ⟨occurs_rn_notin cp bp cb, occurs_rn_notin cφ bφ cb⟩, arbitraryIn_rn cA bA cb⟩
  · rename_i hx; simp only [hx, ite_false, decide_eq_true_eq] at h ⊢; rw [h]

/-! ## Lemma 23: the Renaming Lemma -/

theorem dropLabel_rnD (a b : Nm) (k : Nat) (d : Deriv) :
    (dropLabel k (openAsms (rnD a b d))).map Prod.snd =
      ((dropLabel k (openAsms d)).map Prod.snd).map (Fm.rn a b) := by
  simp [dropLabel, openAsms_rnD, List.filter_map, Function.comp_def]

theorem notin_openFms {d : Deriv} {b : Nm} (hb : b ∉ namesD d) : ∀ f ∈ openFms d, b ∉ f.names := by
  intro f hf hbf
  obtain ⟨⟨n, f'⟩, hm, rfl⟩ := List.mem_map.1 hf
  exact hb (names_openAsms hm hbf)

theorem notin_dropLabel {d : Deriv} {b : Nm} {k : Nat} (hb : b ∉ namesD d) :
    ∀ f ∈ (dropLabel k (openAsms d)).map Prod.snd, b ∉ f.names := by
  intro f hf hbf
  obtain ⟨⟨n, f'⟩, hm, rfl⟩ := List.mem_map.1 hf
  exact hb (names_openAsms (List.mem_filter.1 hm).1 hbf)

/-- **Lemma 23 (Renaming).** Renaming a name to one fresh for the derivation
preserves correctness. -/
theorem renaming_lemma {a b : Nm} : ∀ {d : Deriv}, derivOK d = true → b ∉ namesD d →
    derivOK (rnD a b d) = true := by
  intro d
  induction d with
  | andElimL φ d1 ih | andElimR φ d1 ih =>
      intro h hb
      simp only [derivOK, rnD, namesD, Bool.and_eq_true, List.mem_append, not_or, form_rnD] at h hb ⊢
      refine ⟨ih h.1 hb.2, ?_⟩
      have h2 := h.2; generalize d1.form = f at h2 ⊢
      cases f <;> simp_all [Fm.rn]
  | orIntroL φ d1 ih | orIntroR φ d1 ih | iffElimL φ d1 ih | iffElimR φ d1 ih =>
      intro h hb
      simp only [derivOK, rnD, namesD, Bool.and_eq_true, List.mem_append, not_or, form_rnD] at h hb ⊢
      refine ⟨ih h.1 hb.2, ?_⟩
      have h2 := h.2; cases φ <;> simp_all [Fm.rn]
  | iffIntro φ d1 d2 ih1 ih2 =>
      intro h hb
      simp only [derivOK, rnD, namesD, Bool.and_eq_true, List.mem_append, not_or, form_rnD] at h hb ⊢
      refine ⟨⟨ih1 h.1.1 hb.1.2, ih2 h.1.2 hb.2⟩, ?_⟩
      have h2 := h.2; cases φ <;> simp_all [Fm.rn]
  | forallElim φ d1 ih =>
      intro h hb
      simp only [derivOK, rnD, namesD, Bool.and_eq_true, List.mem_append, not_or, form_rnD] at h hb ⊢
      refine ⟨ih h.1 hb.2, ?_⟩
      have h2 := h.2; generalize d1.form = f at h2 ⊢
      cases f <;> simp_all [Fm.rn, instOK_rn]
  | existsIntro φ d1 ih =>
      intro h hb
      simp only [derivOK, rnD, namesD, Bool.and_eq_true, List.mem_append, not_or, form_rnD] at h hb ⊢
      refine ⟨ih h.1 hb.2, ?_⟩
      have h2 := h.2; cases φ <;> simp_all [Fm.rn, instOK_rn]
  | forallIntro φ d1 ih =>
      intro h hb
      simp only [derivOK, rnD, namesD, Bool.and_eq_true, List.mem_append, not_or, form_rnD] at h hb ⊢
      refine ⟨ih h.1 hb.2, ?_⟩
      have h2 := h.2
      cases φ with
      | uni x p =>
          simp only [Fm.rn, openFms_rnD] at h2 ⊢
          exact genOK_rn h2 (by simpa [Fm.names] using hb.1)
            (fun hb' => hb.2 (names_form d1 hb')) (notin_openFms hb.2)
      | _ => simp at h2
  | existsElim φ d0 k g d1 ih0 ih1 =>
      intro h hb
      simp only [derivOK, rnD, namesD, Bool.and_eq_true, List.mem_append, not_or, form_rnD,
        decide_eq_true_eq] at h hb ⊢
      refine ⟨⟨⟨⟨ih0 h.1.1.1.1 hb.1.2, ih1 h.1.1.1.2 hb.2⟩, by rw [h.1.1.2]⟩, dischargeOK_rnD h.1.2⟩, ?_⟩
      have h2 := h.2
      have hd0 : ∀ c, c ∈ d0.form.names → c ∈ namesD d0 := fun c => names_form d0
      generalize d0.form = f at h2 hd0 ⊢
      cases f with
      | exi x p =>
          simp only [Fm.rn, openFms_rnD, dropLabel_rnD, ← List.map_append] at h2 ⊢
          refine witOK_rn h2 (fun hp => hb.1.2 (hd0 b (by simpa [Fm.names] using hp))) hb.1.1.2 hb.1.1.1 ?_
          intro f hf
          rcases List.mem_append.1 hf with hf | hf
          · exact notin_openFms hb.1.2 f hf
          · exact notin_dropLabel hb.2 f hf
      | _ => simp at h2
  | eqIntro φ =>
      intro h hb
      simp only [derivOK, rnD] at h ⊢
      cases φ with
      | eqf t u => cases t <;> cases u <;> simp_all [Fm.rn, Trm.rn]
      | _ => simp at h
  | eqElim φ d1 d2 ih1 ih2 =>
      intro h hb
      simp only [derivOK, rnD, namesD, Bool.and_eq_true, List.mem_append, not_or, form_rnD] at h hb ⊢
      refine ⟨⟨ih1 h.1.1 hb.1.2, ih2 h.1.2 hb.2⟩, ?_⟩
      have h2 := h.2; generalize d1.form = f at h2 ⊢
      cases f with
      | eqf t u =>
          cases t <;> cases u <;> simp only [Fm.rn, Trm.rn] at h2 ⊢ <;> try simp at h2
          exact eqsub_rn h2
      | _ => simp at h2
  | _ => intro h hb; simp_all [derivOK, rnD, namesD, form_rnD, Fm.rn, dischargeOK_rnD]

/-- The sequent form: `d ⊢ Γ ⊢ ψ` gives `d[b/a] ⊢ Γ[b/a] ⊢ ψ[b/a]`. -/
theorem renaming_sequent {a b : Nm} {d : Deriv} {Γ : List Fm} {ψ : Fm}
    (h : derivOf d Γ ψ) (hb : b ∉ namesD d) :
    derivOf (rnD a b d) (Γ.map (Fm.rn a b)) (ψ.rn a b) := by
  obtain ⟨ok, G, rfl⟩ := h
  refine ⟨renaming_lemma ok hb, fun f => ?_, form_rnD a b d⟩
  simp only [openFms_rnD, List.mem_map, G]

/-- **Corollary 24.** If moreover `a` occurs in no open assumption, those are untouched. -/
theorem renaming_open {a b : Nm} {d : Deriv} (ok : derivOK d = true) (hb : b ∉ namesD d)
    (ha : ∀ f ∈ openFms d, a ∉ f.names) :
    derivOK (rnD a b d) = true ∧ openFms (rnD a b d) = openFms d ∧
      (rnD a b d).form = d.form.rn a b :=
  ⟨renaming_lemma ok hb, by rw [openFms_rnD]; exact List.map_eq_self' (fun f hf => Fm.rn_id (ha f hf)),
   form_rnD a b d⟩

end LF
