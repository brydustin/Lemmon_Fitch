/-
Port of LF_WellFormed.thy: lemmas (L2) and (L3) of Section 6.1.  The Fitch
image of any derivation (correct or not) is well formed, has the derivation's
conclusion, and asserts exactly its open assumptions as premises.

Isabelle proves (L2) and (L3) by two inductions on the size of the derivation;
here one induction along `emit`'s own recursion proves both.
-/
import LemmonFitch.Positional
import LemmonFitch.Faithful

namespace LF
open Deriv
set_option linter.unusedSimpArgs false

/-! ## The environment -/

def envNums (G : Env) : List Nat := G.map (·.2.1)
def labels (G : Env) : List Nat := G.map (·.1)

theorem envLine_mem {G : Env} {a : Nat} (h : a ∈ labels G) : envLine G a ∈ envNums G := by
  unfold envLine
  split
  · rename_i e he
    exact List.mem_map_of_mem (List.mem_of_find?_eq_some he)
  · rename_i he
    simp only [labels, List.mem_map] at h
    obtain ⟨e, he', rfl⟩ := h
    have := List.find?_eq_none.1 he e he'
    simp at this

/-- Every label the derivation still rests on is bound in the environment. -/
def boundIn (G : Env) (d : Deriv) : Prop := ∀ x ∈ (openAsms d).map Prod.fst, x ∈ labels G

def envBelow (G : Env) (nx : Nat) : Prop := ∀ n ∈ envNums G, n < nx

theorem envBelow_mono {G : Env} {nx m : Nat} (h : envBelow G nx) (le : nx ≤ m) : envBelow G m :=
  fun n hn => Nat.lt_of_lt_of_le (h n hn) le

theorem envBelow_cons {G : Env} {nx a : Nat} {k : Nat} {f : Fm} (h : envBelow G nx) (le : nx ≤ a) :
    envBelow ((k, a, f) :: G) (a + 1) := by
  intro n hn
  simp only [envNums, List.map_cons, List.mem_cons] at hn
  rcases hn with rfl | hn
  · exact Nat.lt_succ_self _
  · exact Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le (h n hn) le)

/-! ## A block of items -/

/-- The items were emitted starting at line `nx` and stopping before `nx'`. -/
def blockInv (nx : Nat) (its : List FItem) (nx' : Nat) : Prop :=
  nx ≤ nx' ∧ noAssumeLinesItems its = true ∧ lastIsLineItems its = true ∧
  ∀ p, ((flatItems its p).map FLine.flNum).Pairwise (· < ·) ∧
    ∀ fl ∈ flatItems its p, nx ≤ fl.flNum ∧ fl.flNum < nx' ∧ fl.flRule ≠ .premise

theorem blockInv_nil (nx : Nat) : blockInv nx [] nx := by
  simp [blockInv, noAssumeLinesItems, lastIsLineItems, flatItems]

theorem blockInv_append {nx m nx' : Nat} {xs ys : List FItem}
    (h1 : blockInv nx xs m) (h2 : blockInv m ys nx') : blockInv nx (xs ++ ys) nx' := by
  obtain ⟨l1, a1, b1, c1⟩ := h1
  obtain ⟨l2, a2, b2, c2⟩ := h2
  refine ⟨Nat.le_trans l1 l2, by simp [noAssumeLinesItems_append, a1, a2], ?_, fun p => ?_⟩
  · rw [lastIsLineItems_iff] at b1 b2 ⊢
    intro it hit; rcases List.mem_append.1 hit with h | h
    · exact b1 it h
    · exact b2 it h
  · obtain ⟨s1, r1⟩ := c1 p
    obtain ⟨s2, r2⟩ := c2 p
    rw [flatItems_append, List.map_append, List.pairwise_append]
    refine ⟨⟨s1, s2, ?_⟩, ?_⟩
    · intro x hx y hy
      obtain ⟨f1, hf1, rfl⟩ := List.mem_map.1 hx
      obtain ⟨f2, hf2, rfl⟩ := List.mem_map.1 hy
      exact Nat.lt_of_lt_of_le (r1 f1 hf1).2.1 (r2 f2 hf2).1
    · intro fl hfl
      rcases List.mem_append.1 hfl with h | h
      · obtain ⟨u, v, w⟩ := r1 fl h; exact ⟨u, Nat.lt_of_lt_of_le v l2, w⟩
      · obtain ⟨u, v, w⟩ := r2 fl h; exact ⟨Nat.le_trans l1 u, v, w⟩

theorem blockInv_single {m : Nat} {φ : Fm} {R : FRule} (ra : R ≠ .assume) (rp : R ≠ .premise) :
    blockInv m [.line m φ R] (m + 1) := by
  refine ⟨Nat.le_succ _, ?_, by simp [lastIsLineItems, lastIsLineItem], fun p => ?_⟩
  · simp [noAssumeLinesItems, noAssumeLinesItem, ra]
  · simp [flatItems, flatItem, rp]

theorem blockInv_sub {a m : Nat} {fa : Fm} {body : List FItem} (h : blockInv (a + 1) body m)
    (ll : (body.getLast?.map FItem.isLine).getD true = true) :
    blockInv a [.sub a fa body] m := by
  obtain ⟨l, na, li, c⟩ := h
  refine ⟨Nat.le_of_succ_le l, ?_, ?_, fun p => ?_⟩
  · simp [noAssumeLinesItems, noAssumeLinesItem, na]
  · simp [lastIsLineItems, lastIsLineItem, li, ll]
  · obtain ⟨s, r⟩ := c (p ++ [a])
    simp only [flatItems, flatItem, List.append_nil, List.map_cons, List.pairwise_cons,
      List.mem_cons, forall_eq_or_imp]
    refine ⟨⟨fun y hy => ?_, s⟩, ⟨Nat.le_refl _, Nat.lt_of_succ_le l, by simp⟩, fun fl hfl => ?_⟩
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hy; exact (r f hf).1
    · obtain ⟨u, v, w⟩ := r fl hfl; exact ⟨Nat.le_of_succ_le u, v, w⟩

/-! ## The traversal's invariant -/

def emitInv (G : Env) (nx : Nat) (its : List FItem) (c nx' : Nat) : Prop :=
  blockInv nx its nx' ∧
  ((its = [] ∧ nx' = nx ∧ c ∈ envNums G) ∨ (c + 1 = nx' ∧ ∃ f r, its.getLast? = some (.line c f r)))

theorem emitInv_lastIsLine {G : Env} {nx c nx' : Nat} {its : List FItem}
    (h : emitInv G nx its c nx') : (its.getLast?.map FItem.isLine).getD true = true := by
  rcases h.2 with ⟨rfl, -⟩ | ⟨-, f, r, h⟩
  · rfl
  · simp [h, FItem.isLine]

/-- Every citation is to a visible earlier line of the block, or to a line the environment
binds; every cited subproof is earlier and sits at the citing line's level. -/
def citeInv (G : Env) (path : List Nat) (its : List FItem) : Prop :=
  ∀ fl ∈ flatItems its path,
    (∀ m ∈ fl.flRule.citedLines, m < fl.flNum ∧
      ((∃ fl' ∈ flatItems its path, fl'.flNum = m ∧ fl'.flScope <+: fl.flScope) ∨ m ∈ envNums G)) ∧
    (∀ s ∈ fl.flRule.citedSubs, s.2 < fl.flNum ∧ (s, fl.flScope) ∈ subrefsItems its path)

theorem citeInv_extend {G : Env} {p : List Nat} {xs : List FItem} (h : citeInv G p xs)
    (ys : List FItem) {fl : FLine} (hfl : fl ∈ flatItems xs p) :
    (∀ m ∈ fl.flRule.citedLines, m < fl.flNum ∧
      ((∃ fl' ∈ flatItems (xs ++ ys) p, fl'.flNum = m ∧ fl'.flScope <+: fl.flScope) ∨
        m ∈ envNums G)) ∧
    (∀ s ∈ fl.flRule.citedSubs, s.2 < fl.flNum ∧ (s, fl.flScope) ∈ subrefsItems (xs ++ ys) p) := by
  obtain ⟨A, B⟩ := h fl hfl
  rw [flatItems_append, subrefsItems_append]
  refine ⟨fun m hm => ?_, fun s hs => ?_⟩
  · obtain ⟨u, v⟩ := A m hm
    exact ⟨u, v.imp (fun ⟨fl', a, b⟩ => ⟨fl', List.mem_append_left _ a, b⟩) id⟩
  · obtain ⟨u, v⟩ := B s hs; exact ⟨u, List.mem_append_left _ v⟩

theorem citeInv_append {G : Env} {p : List Nat} {xs ys : List FItem}
    (h1 : citeInv G p xs) (h2 : citeInv G p ys) : citeInv G p (xs ++ ys) := by
  intro fl hfl
  rw [flatItems_append] at hfl
  rcases List.mem_append.1 hfl with h | h
  · exact citeInv_extend h1 ys h
  · obtain ⟨A, B⟩ := h2 fl h
    rw [flatItems_append, subrefsItems_append]
    refine ⟨fun m hm => ?_, fun s hs => ?_⟩
    · obtain ⟨u, v⟩ := A m hm
      exact ⟨u, v.imp (fun ⟨fl', a, b⟩ => ⟨fl', List.mem_append_right _ a, b⟩) id⟩
    · obtain ⟨u, v⟩ := B s hs; exact ⟨u, List.mem_append_right _ v⟩

/-- A line is a witness for citations of `x` from anywhere at or below `path`. -/
def Wit (G : Env) (its : List FItem) (x : Nat) : Prop :=
  ∀ p, (∃ fl' ∈ flatItems its p, fl'.flNum = x ∧ fl'.flScope <+: p) ∨ x ∈ envNums G

theorem Wit.append_left {G : Env} {xs : List FItem} {x : Nat} (ys : List FItem) (h : Wit G xs x) :
    Wit G (xs ++ ys) x := fun p =>
  (h p).imp (fun ⟨fl', a, b⟩ => ⟨fl', by rw [flatItems_append]; exact List.mem_append_left _ a, b⟩) id

/-- Lifting a subproof: inside, its assumption is read from the environment; outside, it is
a line whose scope is a prefix of everything in the subproof. -/
theorem citeInv_sub {G G' : Env} {a : Nat} {fa : Fm} {body : List FItem}
    (C : ∀ q, citeInv G' q body) (env : ∀ n ∈ envNums G', n = a ∨ n ∈ envNums G) (p : List Nat) :
    citeInv G p [.sub a fa body] := by
  intro fl hfl
  simp only [flatItems, flatItem, List.append_nil, List.mem_cons] at hfl
  simp only [subrefsItems, subrefsItem, List.append_nil, List.mem_cons]
  rcases hfl with rfl | hfl
  · simp [FRule.citedLines, FRule.citedSubs]
  · obtain ⟨A, B⟩ := C (p ++ [a]) fl hfl
    refine ⟨fun m hm => ?_, fun s hs => ?_⟩
    · obtain ⟨u, v⟩ := A m hm
      refine ⟨u, ?_⟩
      rcases v with ⟨fl', a1, b1⟩ | v
      · exact .inl ⟨fl', by simp [flatItems, flatItem, a1], b1⟩
      · rcases env m v with rfl | v
        · exact .inl ⟨⟨m, fa, .assume, p ++ [m]⟩, by simp [flatItems, flatItem], rfl,
            flat_scope_prefix_items body _ hfl⟩
        · exact .inr v
    · obtain ⟨u, v⟩ := B s hs; exact ⟨u, .inr v⟩

/-! ## The traversal's conclusion line -/

theorem cite_witness {G : Env} {nx c nx' n : Nat} {its : List FItem}
    (E : emitInv G nx its c nx') (eb : envBelow G nx) (le : nx' ≤ n) : c < n ∧ Wit G its c := by
  rcases E.2 with ⟨rfl, rfl, hc⟩ | ⟨hc, f, r, hl⟩
  · exact ⟨Nat.lt_of_lt_of_le (eb c hc) le, fun _ => .inr hc⟩
  · refine ⟨by omega, fun p => .inl ⟨⟨c, f, r, p⟩, ?_, rfl, List.prefix_refl _⟩⟩
    rw [mem_flatItems]
    exact ⟨_, List.mem_of_getLast? hl, by simp [flatItem]⟩

/-- `emitInv` and `citeInv` together, for one `emit` result. -/
def Good (G : Env) (nx : Nat) (r : List FItem × Nat × Nat × Nat) : Prop :=
  emitInv G nx r.1 r.2.1 r.2.2.1 ∧ ∀ p, citeInv G p r.1

/-! ## Combinators -/

theorem good_line {G : Env} {nx m cnt : Nat} {its : List FItem} {φ : Fm} {R : FRule}
    (B : blockInv nx its m) (C : ∀ p, citeInv G p its) (ra : R ≠ .assume) (rp : R ≠ .premise)
    (L : ∀ x ∈ R.citedLines, x < m ∧ Wit G its x)
    (S : ∀ s ∈ R.citedSubs, s.2 < m ∧ ∀ p, (s, p) ∈ subrefsItems its p) :
    Good G nx (its ++ [.line m φ R], m, m + 1, cnt) := by
  refine ⟨⟨blockInv_append B (blockInv_single ra rp), .inr ⟨rfl, φ, R, by simp⟩⟩, fun p => ?_⟩
  intro fl hfl
  simp only at hfl ⊢
  rw [flatItems_append] at hfl
  rcases List.mem_append.1 hfl with hfl | hfl
  · exact citeInv_extend (C p) _ hfl
  · simp only [flatItems, flatItem, List.append_nil, List.mem_singleton] at hfl
    subst hfl
    refine ⟨fun x hx => ?_, fun s hs => ?_⟩
    · obtain ⟨u, v⟩ := L x hx
      refine ⟨u, (v p).imp (fun ⟨fl', a, b⟩ => ⟨fl', ?_, b⟩) id⟩
      rw [flatItems_append]; exact List.mem_append_left _ a
    · obtain ⟨u, v⟩ := S s hs
      refine ⟨u, ?_⟩
      rw [subrefsItems_append]; exact List.mem_append_left _ (v p)

/-- What closing a subproof leaves: a well-formed subproof item, whose last line is `l`. -/
theorem good_sub {G : Env} {k a cnt c m l m' : Nat} {fa ψ : Fm} {body body' : List FItem}
    (g : Good ((k, a, fa) :: G) (a + 1) (body, c, m, cnt)) (eb : envBelow ((k, a, fa) :: G) (a + 1))
    (cs : closeSub a ψ body c m = (body', l, m')) :
    blockInv a [.sub a fa body'] m' ∧ (∀ p, citeInv G p [.sub a fa body']) ∧ l < m' ∧ m ≤ m' ∧
      ∀ p, ((a, l), p) ∈ subrefsItems [.sub a fa body'] p := by
  obtain ⟨E, C⟩ := g
  have sl : subLastLine a fa body' = l := by
    have := subLastLine_closeSub a fa ψ body c m; rw [cs] at this; exact this
  have env : ∀ n ∈ envNums ((k, a, fa) :: G), n = a ∨ n ∈ envNums G := by
    intro n hn; simpa [envNums] using hn
  have cw := cite_witness E eb (Nat.le_refl _)
  unfold closeSub at cs
  split at cs
  · rename_i he
    simp only [Prod.mk.injEq] at cs
    obtain ⟨rfl, rfl, rfl⟩ := cs
    refine ⟨blockInv_sub E.1 (emitInv_lastIsLine E), fun p => citeInv_sub C env p, ?_, Nat.le_refl _,
      fun p => by simp [subrefsItems, subrefsItem, sl]⟩
    exact cw.1
  · simp only [Prod.mk.injEq] at cs
    obtain ⟨rfl, rfl, rfl⟩ := cs
    have B' : blockInv (a + 1) (body ++ [.line m ψ (.reit c)]) (m + 1) :=
      blockInv_append E.1 (blockInv_single (by simp) (by simp))
    have g' := good_line (cnt := cnt) (φ := ψ) (R := .reit c) E.1 C (by simp) (by simp)
      (fun x hx => by simp [FRule.citedLines] at hx; subst hx; exact cw)
      (fun s hs => by simp [FRule.citedSubs] at hs)
    refine ⟨blockInv_sub B' (by simp [FItem.isLine]), fun p => citeInv_sub g'.2 env p,
      Nat.lt_succ_self _, Nat.le_succ _, fun p => by simp [subrefsItems, subrefsItem, sl]⟩

theorem Good.wit {G : Env} {nx n : Nat} {r : List FItem × Nat × Nat × Nat} (g : Good G nx r)
    (eb : envBelow G nx) (le : r.2.2.1 ≤ n) : r.2.1 < n ∧ Wit G r.1 r.2.1 :=
  cite_witness g.1 eb le

theorem Good.le {G : Env} {nx : Nat} {r : List FItem × Nat × Nat × Nat} (g : Good G nx r) :
    nx ≤ r.2.2.1 := g.1.1.1

/-! ## The shapes the traversal builds -/

theorem good_leaf {G : Env} {nx cnt a : Nat} (h : a ∈ labels G) :
    Good G nx ([], envLine G a, nx, cnt) :=
  ⟨⟨blockInv_nil nx, .inl ⟨rfl, rfl, envLine_mem h⟩⟩, fun _ fl hfl => by simp [flatItems] at hfl⟩

theorem good_line0 {G : Env} {nx cnt : Nat} {φ : Fm} :
    Good G nx ([.line nx φ .eqIntro], nx, nx + 1, cnt) := by
  have := good_line (G := G) (cnt := cnt) (φ := φ) (R := .eqIntro) (blockInv_nil nx)
    (fun _ fl hfl => by simp [flatItems] at hfl) (by simp) (by simp)
    (fun x hx => by simp [FRule.citedLines] at hx) (fun s hs => by simp [FRule.citedSubs] at hs)
  simpa using this

theorem good_line1 {G : Env} {nx cnt cnt1 c1 nx1 : Nat} {i1 : List FItem} {φ : Fm} {R : FRule}
    (g1 : Good G nx (i1, c1, nx1, cnt1)) (eb : envBelow G nx) (ra : R ≠ .assume) (rp : R ≠ .premise)
    (L : ∀ x ∈ R.citedLines, x = c1) (S : R.citedSubs = []) :
    Good G nx (i1 ++ [.line nx1 φ R], nx1, nx1 + 1, cnt) :=
  good_line g1.1.1 g1.2 ra rp (fun x hx => L x hx ▸ g1.wit eb (Nat.le_refl _))
    (fun s hs => by simp [S] at hs)

theorem good_line2 {G : Env} {nx cnt cnt1 cnt2 c1 c2 nx1 nx2 : Nat} {i1 i2 : List FItem} {φ : Fm}
    {R : FRule} (g1 : Good G nx (i1, c1, nx1, cnt1)) (g2 : Good G nx1 (i2, c2, nx2, cnt2))
    (eb : envBelow G nx) (ra : R ≠ .assume) (rp : R ≠ .premise)
    (L : ∀ x ∈ R.citedLines, x = c1 ∨ x = c2) (S : R.citedSubs = []) :
    Good G nx (i1 ++ i2 ++ [.line nx2 φ R], nx2, nx2 + 1, cnt) := by
  have eb1 := envBelow_mono eb g1.le
  refine good_line (blockInv_append g1.1.1 g2.1.1) (fun p => citeInv_append (g1.2 p) (g2.2 p)) ra rp
    (fun x hx => ?_) (fun s hs => by simp [S] at hs)
  rcases L x hx with rfl | rfl
  · obtain ⟨u, v⟩ := g1.wit eb g2.le; exact ⟨u, v.append_left _⟩
  · obtain ⟨u, v⟩ := g2.wit eb1 (Nat.le_refl _)
    refine ⟨u, fun p => (v p).imp (fun ⟨fl', a, b⟩ => ⟨fl', ?_, b⟩) id⟩
    rw [flatItems_append]; exact List.mem_append_right _ a

theorem good_cp {G : Env} {k nx cnt1 cc1 nx1 l1 nx2 : Nat} {fa ψ φ : Fm} {b1 b1' : List FItem}
    {R : FRule} (g1 : Good ((k, nx, fa) :: G) (nx + 1) (b1, cc1, nx1, cnt1)) (eb : envBelow G nx)
    (cs : closeSub nx ψ b1 cc1 nx1 = (b1', l1, nx2)) (ra : R ≠ .assume) (rp : R ≠ .premise)
    (L : R.citedLines = []) (S : ∀ s ∈ R.citedSubs, s = (nx, l1)) :
    Good G nx ([.sub nx fa b1', .line nx2 φ R], nx2, nx2 + 1, cnt1) := by
  obtain ⟨B, C, lt, -, sr⟩ := good_sub g1 (envBelow_cons eb (Nat.le_refl _)) cs
  have := good_line (cnt := cnt1) (φ := φ) B C ra rp (fun x hx => by simp [L] at hx)
    (fun s hs => S s hs ▸ ⟨lt, sr⟩)
  simpa using this

theorem good_ee {G : Env} {k nx cnt0 cnt1 c0 nx0 cc1 nx1 l1 nx2 : Nat} {fa ψ φ : Fm}
    {i0 b1 b1' : List FItem} {R : FRule}
    (g0 : Good G nx (i0, c0, nx0, cnt0)) (eb : envBelow G nx)
    (g1 : Good ((k, nx0, fa) :: G) (nx0 + 1) (b1, cc1, nx1, cnt1))
    (cs : closeSub nx0 ψ b1 cc1 nx1 = (b1', l1, nx2)) (ra : R ≠ .assume) (rp : R ≠ .premise)
    (L : ∀ x ∈ R.citedLines, x = c0) (S : ∀ s ∈ R.citedSubs, s = (nx0, l1)) :
    Good G nx (i0 ++ [.sub nx0 fa b1', .line nx2 φ R], nx2, nx2 + 1, cnt1) := by
  obtain ⟨B, C, lt, le, sr⟩ := good_sub g1 (envBelow_cons eb g0.le) cs
  have le2 : nx0 ≤ nx2 := Nat.le_trans (Nat.le_succ _) (Nat.le_trans g1.le le)
  have := good_line (cnt := cnt1) (φ := φ) (blockInv_append g0.1.1 B)
    (fun p => citeInv_append (g0.2 p) (C p)) ra rp
    (fun x hx => by
      obtain ⟨u, v⟩ := g0.wit eb le2; rw [L x hx]; exact ⟨u, v.append_left _⟩)
    (fun s hs => S s hs ▸ ⟨lt, fun p => by rw [subrefsItems_append]; exact List.mem_append_right _ (sr p)⟩)
  simpa using this

theorem good_oe {G : Env} {k1 k2 nx cnt0 cnt1 cnt2 c0 nx0 cc1 nx1 l1 nx1' cc2 nx2 l2 nx2' : Nat}
    {f1 f2 ψ1 ψ2 φ : Fm} {i0 b1 b1' b2 b2' : List FItem} {R : FRule}
    (g0 : Good G nx (i0, c0, nx0, cnt0)) (eb : envBelow G nx)
    (g1 : Good ((k1, nx0, f1) :: G) (nx0 + 1) (b1, cc1, nx1, cnt1))
    (cs1 : closeSub nx0 ψ1 b1 cc1 nx1 = (b1', l1, nx1'))
    (g2 : Good ((k2, nx1', f2) :: G) (nx1' + 1) (b2, cc2, nx2, cnt2))
    (cs2 : closeSub nx1' ψ2 b2 cc2 nx2 = (b2', l2, nx2'))
    (ra : R ≠ .assume) (rp : R ≠ .premise)
    (L : ∀ x ∈ R.citedLines, x = c0) (S : ∀ s ∈ R.citedSubs, s = (nx0, l1) ∨ s = (nx1', l2)) :
    Good G nx (i0 ++ [.sub nx0 f1 b1', .sub nx1' f2 b2', .line nx2' φ R], nx2', nx2' + 1, cnt2) := by
  obtain ⟨B1, C1, lt1, le1, sr1⟩ := good_sub g1 (envBelow_cons eb g0.le) cs1
  have h01 : nx0 ≤ nx1' := Nat.le_trans (Nat.le_succ _) (Nat.le_trans g1.le le1)
  obtain ⟨B2, C2, lt2, le2, sr2⟩ :=
    good_sub g2 (envBelow_cons eb (Nat.le_trans g0.le h01)) cs2
  have h12 : nx1' ≤ nx2' := Nat.le_trans (Nat.le_succ _) (Nat.le_trans g2.le le2)
  have := good_line (cnt := cnt2) (φ := φ)
    (blockInv_append (blockInv_append g0.1.1 B1) B2)
    (fun p => citeInv_append (citeInv_append (g0.2 p) (C1 p)) (C2 p)) ra rp
    (fun x hx => by
      obtain ⟨u, v⟩ := g0.wit eb (Nat.le_trans h01 h12)
      rw [L x hx]; exact ⟨u, (v.append_left _).append_left _⟩)
    (fun s hs => by
      rcases S s hs with rfl | rfl
      · exact ⟨Nat.lt_of_lt_of_le lt1 h12, fun p => by
          simp only [subrefsItems_append, List.mem_append]; exact .inl (.inr (sr1 p))⟩
      · exact ⟨lt2, fun p => by
          simp only [subrefsItems_append, List.mem_append]; exact .inr (sr2 p)⟩)
  simpa using this

/-! ## The induction: (L2) and (L3) -/

theorem boundIn.sub {G : Env} {d d1 : Deriv}
    (h : ∀ x ∈ (openAsms d1).map Prod.fst, x ∈ (openAsms d).map Prod.fst) (bd : boundIn G d) :
    boundIn G d1 := fun x hx => bd x (h x hx)

theorem boundIn.cons {G : Env} {d d1 : Deriv} {k a : Nat} {f : Fm}
    (h : ∀ x ∈ (openAsms d1).map Prod.fst, x ≠ k → x ∈ (openAsms d).map Prod.fst) (bd : boundIn G d) :
    boundIn ((k, a, f) :: G) d1 := by
  intro x hx
  by_cases e : x = k
  · simp [labels, e]
  · exact List.mem_cons_of_mem _ (bd x (h x hx e))

theorem openAsms_uniD (base cnt : Nat) (G : Env) (φ : Fm) (d : Deriv) :
    (openAsms (uniD base cnt G φ d)).map Prod.fst = (openAsms d).map Prod.fst := by
  unfold uniD; split <;> simp [openAsms_rnD, Function.comp_def]

theorem openAsms_exD (base cnt : Nat) (G : Env) (ex f ψ : Fm) (a : Nat) (d0 d1 : Deriv) :
    (openAsms (exD base cnt G ex f ψ a d0 d1)).map Prod.fst = (openAsms d1).map Prod.fst := by
  unfold exD; split <;> simp [openAsms_rnD, Function.comp_def]

theorem emit_good (base : Nat) (G : Env) (nx cnt : Nat) (d : Deriv) :
    boundIn G d → envBelow G nx → Good G nx (emit base G nx cnt d) := by
  induction G, nx, cnt, d using emit.induct base
  next G nx cnt φ a =>
    intro bd _; rw [emit]; exact good_leaf (bd a (by simp [openAsms]))
  next G nx cnt φ a =>
    intro bd _; rw [emit]; exact good_leaf (bd a (by simp [openAsms]))
  next G nx cnt φ d1 d2 i1 c1 nx1 cnt1 e1 i2 c2 nx2 cnt2 e2 ih1 ih2 =>
    intro bd eb
    have g1 := ih1 (bd.sub (by intros; simp only [openAsms, List.map_append, List.mem_append, mem_map_fst_dropLabel, openAsms_uniD, openAsms_exD] at *; grind)) eb; rw [e1] at g1
    have g2 := ih2 (bd.sub (by intros; simp only [openAsms, List.map_append, List.mem_append, mem_map_fst_dropLabel, openAsms_uniD, openAsms_exD] at *; grind)) (envBelow_mono eb g1.le); rw [e2] at g2
    simp only [emit, e1, e2]
    exact good_line2 g1 g2 eb (by simp) (by simp) (by simp [FRule.citedLines]) rfl
  next G nx cnt φ d1 d2 i1 c1 nx1 cnt1 e1 i2 c2 nx2 cnt2 e2 ih1 ih2 =>
    intro bd eb
    have g1 := ih1 (bd.sub (by intros; simp only [openAsms, List.map_append, List.mem_append, mem_map_fst_dropLabel, openAsms_uniD, openAsms_exD] at *; grind)) eb; rw [e1] at g1
    have g2 := ih2 (bd.sub (by intros; simp only [openAsms, List.map_append, List.mem_append, mem_map_fst_dropLabel, openAsms_uniD, openAsms_exD] at *; grind)) (envBelow_mono eb g1.le); rw [e2] at g2
    simp only [emit, e1, e2]
    exact good_line2 g1 g2 eb (by simp) (by simp) (by simp [FRule.citedLines]) rfl
  next G nx cnt φ d1 d2 i1 c1 nx1 cnt1 e1 i2 c2 nx2 cnt2 e2 ih1 ih2 =>
    intro bd eb
    have g1 := ih1 (bd.sub (by intros; simp only [openAsms, List.map_append, List.mem_append, mem_map_fst_dropLabel, openAsms_uniD, openAsms_exD] at *; grind)) eb; rw [e1] at g1
    have g2 := ih2 (bd.sub (by intros; simp only [openAsms, List.map_append, List.mem_append, mem_map_fst_dropLabel, openAsms_uniD, openAsms_exD] at *; grind)) (envBelow_mono eb g1.le); rw [e2] at g2
    simp only [emit, e1, e2]
    exact good_line2 g1 g2 eb (by simp) (by simp) (by simp [FRule.citedLines]) rfl
  next G nx cnt φ d1 d2 i1 c1 nx1 cnt1 e1 i2 c2 nx2 cnt2 e2 ih1 ih2 =>
    intro bd eb
    have g1 := ih1 (bd.sub (by intros; simp only [openAsms, List.map_append, List.mem_append, mem_map_fst_dropLabel, openAsms_uniD, openAsms_exD] at *; grind)) eb; rw [e1] at g1
    have g2 := ih2 (bd.sub (by intros; simp only [openAsms, List.map_append, List.mem_append, mem_map_fst_dropLabel, openAsms_uniD, openAsms_exD] at *; grind)) (envBelow_mono eb g1.le); rw [e2] at g2
    simp only [emit, e1, e2]
    exact good_line2 g1 g2 eb (by simp) (by simp) (by simp [FRule.citedLines]) rfl
  next G nx cnt φ d1 d2 i1 c1 nx1 cnt1 e1 i2 c2 nx2 cnt2 e2 ih1 ih2 =>
    intro bd eb
    have g1 := ih1 (bd.sub (by intros; simp only [openAsms, List.map_append, List.mem_append, mem_map_fst_dropLabel, openAsms_uniD, openAsms_exD] at *; grind)) eb; rw [e1] at g1
    have g2 := ih2 (bd.sub (by intros; simp only [openAsms, List.map_append, List.mem_append, mem_map_fst_dropLabel, openAsms_uniD, openAsms_exD] at *; grind)) (envBelow_mono eb g1.le); rw [e2] at g2
    simp only [emit, e1, e2]
    exact good_line2 g1 g2 eb (by simp) (by simp) (by simp [FRule.citedLines]) rfl
  next G nx cnt φ d1 i1 c1 nx1 cnt1 e1 ih1 =>
    intro bd eb
    have g1 := ih1 (bd.sub (by intros; simp only [openAsms, List.map_append, List.mem_append, mem_map_fst_dropLabel, openAsms_uniD, openAsms_exD] at *; grind)) eb; rw [e1] at g1
    simp only [emit, e1]
    exact good_line1 g1 eb (by simp) (by simp) (by simp [FRule.citedLines]) rfl
  next G nx cnt φ d1 i1 c1 nx1 cnt1 e1 ih1 =>
    intro bd eb
    have g1 := ih1 (bd.sub (by intros; simp only [openAsms, List.map_append, List.mem_append, mem_map_fst_dropLabel, openAsms_uniD, openAsms_exD] at *; grind)) eb; rw [e1] at g1
    simp only [emit, e1]
    exact good_line1 g1 eb (by simp) (by simp) (by simp [FRule.citedLines]) rfl
  next G nx cnt φ d1 i1 c1 nx1 cnt1 e1 ih1 =>
    intro bd eb
    have g1 := ih1 (bd.sub (by intros; simp only [openAsms, List.map_append, List.mem_append, mem_map_fst_dropLabel, openAsms_uniD, openAsms_exD] at *; grind)) eb; rw [e1] at g1
    simp only [emit, e1]
    exact good_line1 g1 eb (by simp) (by simp) (by simp [FRule.citedLines]) rfl
  next G nx cnt φ d1 i1 c1 nx1 cnt1 e1 ih1 =>
    intro bd eb
    have g1 := ih1 (bd.sub (by intros; simp only [openAsms, List.map_append, List.mem_append, mem_map_fst_dropLabel, openAsms_uniD, openAsms_exD] at *; grind)) eb; rw [e1] at g1
    simp only [emit, e1]
    exact good_line1 g1 eb (by simp) (by simp) (by simp [FRule.citedLines]) rfl
  next G nx cnt φ d1 i1 c1 nx1 cnt1 e1 ih1 =>
    intro bd eb
    have g1 := ih1 (bd.sub (by intros; simp only [openAsms, List.map_append, List.mem_append, mem_map_fst_dropLabel, openAsms_uniD, openAsms_exD] at *; grind)) eb; rw [e1] at g1
    simp only [emit, e1]
    exact good_line1 g1 eb (by simp) (by simp) (by simp [FRule.citedLines]) rfl
  next G nx cnt φ d1 i1 c1 nx1 cnt1 e1 ih1 =>
    intro bd eb
    have g1 := ih1 (bd.sub (by intros; simp only [openAsms, List.map_append, List.mem_append, mem_map_fst_dropLabel, openAsms_uniD, openAsms_exD] at *; grind)) eb; rw [e1] at g1
    simp only [emit, e1]
    exact good_line1 g1 eb (by simp) (by simp) (by simp [FRule.citedLines]) rfl
  next G nx cnt φ d1 i1 c1 nx1 cnt1 e1 ih1 =>
    intro bd eb
    have g1 := ih1 (bd.sub (by intros; simp only [openAsms, List.map_append, List.mem_append, mem_map_fst_dropLabel, openAsms_uniD, openAsms_exD] at *; grind)) eb; rw [e1] at g1
    simp only [emit, e1]
    exact good_line1 g1 eb (by simp) (by simp) (by simp [FRule.citedLines]) rfl
  next G nx cnt φ d1 i1 c1 nx1 cnt1 e1 ih1 =>
    intro bd eb
    have g1 := ih1 (bd.sub (by intros; simp only [openAsms, List.map_append, List.mem_append, mem_map_fst_dropLabel, openAsms_uniD, openAsms_exD] at *; grind)) eb; rw [e1] at g1
    simp only [emit, e1]
    exact good_line1 g1 eb (by simp) (by simp) (by simp [FRule.citedLines]) rfl
  next G nx cnt φ d1 i1 c1 nx1 cnt1 e1 ih1 =>
    intro bd eb
    have g1 := ih1 (bd.sub (by intros; simp only [openAsms, List.map_append, List.mem_append, mem_map_fst_dropLabel, openAsms_uniD, openAsms_exD] at *; grind)) eb; rw [e1] at g1
    simp only [emit, e1]
    exact good_line1 g1 eb (by simp) (by simp) (by simp [FRule.citedLines]) rfl
  next G nx cnt φ d1 i1 c1 nx1 cnt1 e1 ih1 =>
    intro bd eb
    have g1 := ih1 (bd.sub (by intros; simp only [openAsms, List.map_append, List.mem_append, mem_map_fst_dropLabel, openAsms_uniD, openAsms_exD] at *; grind)) eb; rw [e1] at g1
    simp only [emit, e1]
    exact good_line1 g1 eb (by simp) (by simp) (by simp [FRule.citedLines]) rfl
  next G nx cnt φ k fa d1 b1 cc1 nx1 cnt1 e1 b1' l1 nx2 cs ih1 =>
    intro bd eb
    have g1 := ih1 (bd.cons (by intros; simp only [openAsms, List.map_append, List.mem_append, mem_map_fst_dropLabel, openAsms_uniD, openAsms_exD] at *; grind)) (envBelow_cons eb (Nat.le_refl _)); rw [e1] at g1
    simp only [emit, e1, cs]
    exact good_cp g1 eb cs (by simp) (by simp) rfl (by simp [FRule.citedSubs])
  next G nx cnt φ k fa d1 b1 cc1 nx1 cnt1 e1 b1' l1 nx2 cs ih1 =>
    intro bd eb
    have g1 := ih1 (bd.cons (by intros; simp only [openAsms, List.map_append, List.mem_append, mem_map_fst_dropLabel, openAsms_uniD, openAsms_exD] at *; grind)) (envBelow_cons eb (Nat.le_refl _)); rw [e1] at g1
    simp only [emit, e1, cs]
    exact good_cp g1 eb cs (by simp) (by simp) rfl (by simp [FRule.citedSubs])
  next G nx cnt φ d0 k1 f1 d1 k2 f2 d2 i0 c0 nx0 cnt0 e0 b1 cc1 nx1 cnt1 e1 b1' l1 nx1' cs1
      b2 cc2 nx2 cnt2 e2 b2' l2 nx2' cs2 ih0 ih1 ih2 =>
    intro bd eb
    have g0 := ih0 (bd.sub (by intros; simp only [openAsms, List.map_append, List.mem_append, mem_map_fst_dropLabel, openAsms_uniD, openAsms_exD] at *; grind)) eb; rw [e0] at g0
    have g1 := ih1 (bd.cons (by intros; simp only [openAsms, List.map_append, List.mem_append, mem_map_fst_dropLabel, openAsms_uniD, openAsms_exD] at *; grind)) (envBelow_cons eb g0.le); rw [e1] at g1
    have le1 := (good_sub g1 (envBelow_cons eb g0.le) cs1).2.2.2.1
    have g2 := ih2 (bd.cons (by intros; simp only [openAsms, List.map_append, List.mem_append, mem_map_fst_dropLabel, openAsms_uniD, openAsms_exD] at *; grind))
      (envBelow_cons eb (Nat.le_trans g0.le (Nat.le_trans (Nat.le_succ _) (Nat.le_trans g1.le le1))))
    rw [e2] at g2
    simp only [emit, e0, e1, cs1, e2, cs2]
    exact good_oe g0 eb g1 cs1 g2 cs2 (by simp) (by simp) (by simp [FRule.citedLines])
      (by simp [FRule.citedSubs])
  next G nx cnt φ d1 i1 c1 nx1 cnt1 e1 ih1 =>
    intro bd eb
    have g1 := ih1 (bd.sub (by intros; simp only [openAsms, List.map_append, List.mem_append, mem_map_fst_dropLabel, openAsms_uniD, openAsms_exD] at *; grind)) eb; rw [e1] at g1
    simp only [emit, e1]
    exact good_line1 g1 eb (by simp) (by simp) (by simp [FRule.citedLines]) rfl
  next G nx cnt φ d0 k f d1 i0 c0 nx0 cnt0 e0 f' b1 cc1 nx1 cnt1 e1 b1' l1 nx2 cs ih0 ih1 =>
    intro bd eb
    have g0 := ih0 (bd.sub (by intros; simp only [openAsms, List.map_append, List.mem_append, mem_map_fst_dropLabel, openAsms_uniD, openAsms_exD] at *; grind)) eb; rw [e0] at g0
    have g1 := ih1 (bd.cons (by intros; simp only [openAsms, List.map_append, List.mem_append, mem_map_fst_dropLabel, openAsms_uniD, openAsms_exD] at *; grind)) (envBelow_cons eb g0.le); rw [e1] at g1
    simp only [f'] at e1 g1 cs
    simp only [emit, e0, e1, cs]
    exact good_ee g0 eb g1 cs (by simp) (by simp) (by simp [FRule.citedLines]) (by simp [FRule.citedSubs])
  next G nx cnt φ =>
    intro _ _; rw [emit]; exact good_line0

theorem emit_inv {base : Nat} {G : Env} {nx cnt : Nat} {d : Deriv} (bd : boundIn G d)
    (eb : envBelow G nx) :
    emitInv G nx (emit base G nx cnt d).1 (emit base G nx cnt d).2.1 (emit base G nx cnt d).2.2.1 :=
  (emit_good base G nx cnt d bd eb).1

theorem emit_cite {base : Nat} {G : Env} {nx cnt : Nat} {d : Deriv} (bd : boundIn G d)
    (eb : envBelow G nx) (path : List Nat) : citeInv G path (emit base G nx cnt d).1 :=
  (emit_good base G nx cnt d bd eb).2 path

/-! ## The environment the traversal starts from -/

theorem mem_insortKey {α : Type _} (f : α → Nat) (x y : α) :
    ∀ ys : List α, y ∈ insortKey f x ys ↔ y = x ∨ y ∈ ys
  | [] => by simp [insortKey]
  | z :: zs => by
      unfold insortKey; split
      · simp
      · simp [mem_insortKey f x y zs, or_left_comm]

theorem mem_sortKey {α : Type _} (f : α → Nat) (y : α) :
    ∀ xs : List α, y ∈ sortKey f xs ↔ y ∈ xs
  | [] => by simp [sortKey]
  | x :: xs => by
      have := mem_sortKey f y xs
      simp only [sortKey, List.foldr_cons] at this ⊢
      rw [mem_insortKey, this, List.mem_cons]

theorem mem_remdupsI {α : Type _} [DecidableEq α] (y : α) :
    ∀ xs : List α, y ∈ remdupsI xs ↔ y ∈ xs
  | [] => by simp [remdupsI]
  | x :: xs => by
      unfold remdupsI; split
      · rename_i h; rw [mem_remdupsI y xs]; simp only [List.mem_cons]
        constructor
        · exact .inr
        · rintro (rfl | h')
          · exact h
          · exact h'
      · rw [List.mem_cons, List.mem_cons, mem_remdupsI y xs]

/-- The labelled assumptions the premise block lists, in order. -/
def premList (d : Deriv) : List (Nat × Fm) := sortKey Prod.fst (remdupsI (openAsms d))

theorem mem_premList {d : Deriv} {nf : Nat × Fm} : nf ∈ premList d ↔ nf ∈ openAsms d := by
  simp [premList, mem_sortKey, mem_remdupsI]

theorem premEnv_eq (d : Deriv) :
    premEnv d = (premList d).zipIdx.map (fun p => (p.1.1, p.2 + 1, p.1.2)) := rfl

theorem envNums_premEnv (d : Deriv) : envNums (premEnv d) = List.range' 1 (premEnv d).length := by
  have e : envNums (premEnv d) = ((premList d).zipIdx.map Prod.snd).map (· + 1) := by
    rw [envNums, premEnv_eq, List.map_map, List.map_map]; rfl
  have r := List.map_add_range' (a := 1) 0 (premList d).length 1
  rw [e, List.zipIdx_map_snd]
  simpa [Nat.add_comm, premEnv_eq] using r

theorem labels_premEnv (d : Deriv) : labels (premEnv d) = (premList d).map Prod.fst := by
  have e : labels (premEnv d) = ((premList d).zipIdx.map Prod.fst).map Prod.fst := by
    rw [labels, premEnv_eq, List.map_map, List.map_map]; rfl
  rw [e, List.zipIdx_map_fst]

theorem fms_premEnv (d : Deriv) : (premEnv d).map (·.2.2) = (premList d).map Prod.snd := by
  have e : (premEnv d).map (·.2.2) = ((premList d).zipIdx.map Prod.fst).map Prod.snd := by
    rw [premEnv_eq, List.map_map, List.map_map]; rfl
  rw [e, List.zipIdx_map_fst]

theorem boundIn_premEnv (d : Deriv) : boundIn (premEnv d) d := by
  intro x hx
  rw [labels_premEnv]
  obtain ⟨nf, hnf, rfl⟩ := List.mem_map.1 hx
  exact List.mem_map_of_mem (mem_premList.2 hnf)

theorem envBelow_premEnv (d : Deriv) : envBelow (premEnv d) ((premEnv d).length + 1) := by
  intro n hn
  rw [envNums_premEnv, List.mem_range'_1] at hn
  omega

/-! ## The premise block -/

theorem flatItems_premLines (G : Env) (p : List Nat) :
    flatItems (premLines G) p = G.map (fun e => ⟨e.2.1, e.2.2, .premise, p⟩) := by
  induction G with
  | nil => simp [premLines, flatItems]
  | cons e G ih => simp only [premLines, List.map_cons, flatItems, flatItem] at ih ⊢; rw [ih]; rfl

theorem subrefsItems_premLines (G : Env) (p : List Nat) : subrefsItems (premLines G) p = [] := by
  induction G with
  | nil => simp [premLines, subrefsItems]
  | cons e G ih => simp only [premLines, List.map_cons, subrefsItems, subrefsItem] at ih ⊢; simp [ih]

theorem noAssume_premLines (G : Env) : noAssumeLinesItems (premLines G) = true := by
  rw [noAssumeLinesItems_iff]; intro it hit
  obtain ⟨e, -, rfl⟩ := List.mem_map.1 hit; simp [noAssumeLinesItem]

theorem lastIsLine_premLines (G : Env) : lastIsLineItems (premLines G) = true := by
  rw [lastIsLineItems_iff]; intro it hit
  obtain ⟨e, -, rfl⟩ := List.mem_map.1 hit; simp [lastIsLineItem]

/-! ## Well-formedness -/

/-- (L2) and (L3): the construction of Definition 21 yields a well-formed Fitch proof from
any derivation.  Correctness of the source is needed only for (L4). -/
theorem L2_L3 (d : Deriv) : fitchWF (derivationToFitch d) := by
  let G := premEnv d
  let base := maxlen (namesD d) + 1
  let its := (emit base G (G.length + 1) 0 d).1
  have F : derivationToFitch d = premLines G ++ its := rfl
  have E : emitInv G (G.length + 1) its _ _ := emit_inv (base := base) (cnt := 0)
    (boundIn_premEnv d) (envBelow_premEnv d)
  have C : citeInv G [] its := emit_cite (base := base) (cnt := 0)
    (boundIn_premEnv d) (envBelow_premEnv d) []
  obtain ⟨-, na, li, B⟩ := E.1
  obtain ⟨srt, rng⟩ := B []
  have flat : flatten (derivationToFitch d) = flatItems (premLines G) [] ++ flatItems its [] := by
    rw [F, flatten, flatItems_append]
  have pnums : (flatItems (premLines G) []).map FLine.flNum = List.range' 1 G.length := by
    rw [flatItems_premLines, ← envNums_premEnv]; simp [envNums, G]
  have nums_sorted : ((flatten (derivationToFitch d)).map FLine.flNum).Pairwise (· < ·) := by
    rw [flat, List.map_append, List.pairwise_append, pnums]
    refine ⟨List.pairwise_lt_range', srt, fun x hx y hy => ?_⟩
    rw [List.mem_range'_1] at hx
    obtain ⟨fl, hfl, rfl⟩ := List.mem_map.1 hy
    have := (rng fl hfl).1; omega
  have nodup := nums_sorted.imp Nat.ne_of_lt
  have prem : ∀ fl ∈ flatItems (premLines G) [], fl.flRule = .premise ∧ fl.flScope = [] := by
    intro fl hfl; rw [flatItems_premLines] at hfl
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hfl; exact ⟨rfl, rfl⟩
  refine ⟨nums_sorted, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [F, noAssumeLinesItems_append, noAssume_premLines, na]; rfl
  · rw [flat, List.all_eq_true]; intro fl hfl
    rcases List.mem_append.1 hfl with h | h
    · simp [(prem fl h).2]
    · simp [(rng fl h).2.2]
  · unfold premisesFirst
    rw [flat, List.dropWhile_append_of_pos (fun fl h => by simp [(prem fl h).1]), List.all_eq_true]
    intro fl hfl
    simp [(rng fl (mem_of_mem_dropWhile' hfl)).2.2]
  · rw [F, lastIsLineItems_iff]; intro it hit
    rcases List.mem_append.1 hit with h | h
    · exact (lastIsLineItems_iff.1 (lastIsLine_premLines G)) it h
    · exact (lastIsLineItems_iff.1 li) it h
  · rw [F]; unfold concludesAtTop
    rcases E.2 with ⟨he, -⟩ | ⟨-, f, r, hl⟩
    · rw [he, List.append_nil]
      cases hg : (premLines G).getLast? with
      | none => rfl
      | some it =>
          obtain ⟨e, -, rfl⟩ := List.mem_map.1 (List.mem_of_getLast? hg); rfl
    · rw [List.getLast?_append, hl]; rfl
  · rw [List.all_eq_true]; intro fl hfl
    rw [flat] at hfl
    rcases List.mem_append.1 hfl with h | h
    · simp [citationOK, (prem fl h).1, FRule.citedLines, FRule.citedSubs]
    · obtain ⟨A, S⟩ := C fl h
      simp only [citationOK, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
      refine ⟨fun m hm => ⟨(A m hm).1, ?_⟩, fun s hs => ⟨(S s hs).1, ?_⟩⟩
      · obtain ⟨fl', h1, h2, h3⟩ : ∃ fl' ∈ flatten (derivationToFitch d), fl'.flNum = m ∧
            fl'.flScope <+: fl.flScope := by
          rcases (A m hm).2 with ⟨fl', a, b, c⟩ | hm'
          · exact ⟨fl', by rw [flat]; exact List.mem_append_right _ a, b, c⟩
          · rw [envNums_premEnv] at hm'
            rw [← pnums] at hm'
            obtain ⟨fl', a, b⟩ := List.mem_map.1 hm'
            exact ⟨fl', by rw [flat]; exact List.mem_append_left _ a, b,
              by rw [(prem fl' a).2]; exact List.nil_prefix⟩
        subst h2
        rw [findFL_mem nodup h1]
        exact List.isPrefixOf_iff_prefix.2 h3
      · simp only [List.contains_iff_mem, subrefs, F, subrefsItems_append, subrefsItems_premLines,
          List.nil_append]
        exact (S s hs).2

/-! ## The conclusion and premises of the image -/

/-- The last item `emit` writes is the line applying the node's rule, carrying its formula;
a leaf writes nothing. -/
theorem emit_last (base : Nat) (G : Env) (nx cnt : Nat) (d : Deriv) :
    ((emit base G nx cnt d).1 = [] ∧ ∃ a, d = .assume d.form a ∨ d = .premise d.form a) ∨
    ∃ r, (emit base G nx cnt d).1.getLast? = some (.line (emit base G nx cnt d).2.1 d.form r) := by
  induction G, nx, cnt, d using emit.induct base <;> simp_all [emit, Deriv.form]

theorem derivationToFitch_conclusion (d : Deriv) : fitchConclusion (derivationToFitch d) = some d.form := by
  let G := premEnv d
  let base := maxlen (namesD d) + 1
  have F : derivationToFitch d = premLines G ++ (emit base G (G.length + 1) 0 d).1 := rfl
  unfold fitchConclusion
  rw [F, flatten, flatItems_append, List.getLast?_append]
  rcases emit_last base G (G.length + 1) 0 d with ⟨he, a, hd⟩ | ⟨r, hl⟩
  · rw [he]
    have hG : G = [(a, 1, d.form)] := by
      show premEnv d = _
      rcases hd with hd | hd <;>
      · rw [premEnv_eq, premList, hd]; simp [openAsms, remdupsI, sortKey, insortKey]
        rw [← hd]
    rw [hG]; simp [flatItems, premLines, flatItem]
  · rw [flatItems_getLast? _ hl]; simp [flatItem]

theorem derivationToFitch_premises (d : Deriv) (φ : Fm) :
    φ ∈ fitchPremises (derivationToFitch d) ↔ φ ∈ openFms d := by
  let G := premEnv d
  let base := maxlen (namesD d) + 1
  let its := (emit base G (G.length + 1) 0 d).1
  have F : derivationToFitch d = premLines G ++ its := rfl
  have E : emitInv G (G.length + 1) its _ _ := emit_inv (base := base) (cnt := 0)
    (boundIn_premEnv d) (envBelow_premEnv d)
  obtain ⟨srt, rng⟩ := E.1.2.2.2 []
  have p2 : (flatItems its []).filter (fun fl => fl.flRule == .premise) = [] := by
    rw [List.filter_eq_nil_iff]; intro fl hfl; simp [(rng fl hfl).2.2]
  have p1 : (flatItems (premLines G) []).filter (fun fl => fl.flRule == .premise) =
      flatItems (premLines G) [] := by
    rw [List.filter_eq_self]; intro fl hfl
    rw [flatItems_premLines] at hfl; obtain ⟨e, -, rfl⟩ := List.mem_map.1 hfl; rfl
  have : fitchPremises (derivationToFitch d) = (premList d).map Prod.snd := by
    rw [fitchPremises, F, flatten, flatItems_append, List.filter_append, p1, p2, List.append_nil,
      flatItems_premLines, List.map_map, ← fms_premEnv]
    rfl
  rw [this, openFms]
  simp only [List.mem_map]
  exact ⟨fun ⟨nf, h, e⟩ => ⟨nf, mem_premList.1 h, e⟩, fun ⟨nf, h, e⟩ => ⟨nf, mem_premList.2 h, e⟩⟩

end LF
