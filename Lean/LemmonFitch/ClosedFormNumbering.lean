/-
Port of LF_Closed_Form_Numbering.thy: every builder numbers its lines
consecutively.
-/
import LemmonFitch.ClosedFormSource

namespace LF
set_option linter.unusedSimpArgs false

/-! ## Every builder numbers its lines consecutively -/

/-- The output of a builder that starts counting at `cnt` and stops at `c`. -/
def numbered (its : List FItem) (cnt c : Nat) : Prop :=
  cnt ≤ c ∧ (∀ p, (flatItems its p).map FLine.flNum = List.range' cnt (c - cnt)) ∧
    cleanItems its = true

theorem numbered_nil_iff {a b : Nat} : numbered [] a b ↔ a = b := by
  constructor
  · rintro ⟨h1, h2, _⟩
    have := h2 []
    simp only [flatItems, List.map_nil] at this
    have := congrArg List.length this
    simp at this
    omega
  · rintro rfl; exact ⟨Nat.le_refl _, fun _ => by simp [flatItems], rfl⟩

theorem numbered_append {xs ys : List FItem} {a b c : Nat} (h1 : numbered xs a b)
    (h2 : numbered ys b c) : numbered (xs ++ ys) a c := by
  obtain ⟨ab, n1, c1⟩ := h1
  obtain ⟨bc, n2, c2⟩ := h2
  refine ⟨Nat.le_trans ab bc, fun p => ?_, cleanItems_append.2 ⟨c1, c2⟩⟩
  rw [flatItems_append, List.map_append, n1, n2]
  have : c - a = (b - a) + (c - b) := by omega
  rw [this, ← List.range'_append]
  congr 2
  omega

theorem numbered_line {n : Nat} {f : Fm} {r : FRule} (h1 : r ≠ .assume) (h2 : r ≠ .premise) :
    numbered [.line n f r] n (n + 1) := by
  refine ⟨Nat.le_succ n, fun p => by simp [flatItems, flatItem], ?_⟩
  simp [cleanItems, cleanItem, h1, h2]

theorem numbered_cons_line {n c : Nat} {f : Fm} {r : FRule} {its : List FItem}
    (h1 : r ≠ .assume) (h2 : r ≠ .premise) (h : numbered its (n + 1) c) :
    numbered (.line n f r :: its) n c :=
  numbered_append (xs := [.line n f r]) (numbered_line h1 h2) h

theorem numbered_sub {a c : Nat} {f : Fm} {body : List FItem} (h : numbered body (a + 1) c)
    (ne : body ≠ []) (hl : ∃ n g r, body.getLast? = some (.line n g r)) :
    numbered [.sub a f body] a c := by
  obtain ⟨le, nm, cl⟩ := h
  obtain ⟨n, g, r, hl⟩ := hl
  refine ⟨by omega, fun p => ?_, ?_⟩
  · simp only [flatItems, flatItem, List.append_nil, List.map_cons, nm]
    have : c - a = (c - (a + 1)) + 1 := by omega
    rw [this, List.range'_succ]
  · simp [cleanItems, cleanItem, cl, ne, hl, FItem.isLine]

theorem subLastLine_end {a e : Nat} {f g : Fm} {r : FRule} {body : List FItem}
    (hl : body.getLast? = some (.line e g r)) : subLastLine a f body = e := by
  obtain ⟨xs, rfl⟩ : ∃ xs, body = xs ++ [.line e g r] := by
    have ne : body ≠ [] := by intro h; simp [h] at hl
    refine ⟨body.dropLast, ?_⟩
    rw [List.getLast?_eq_some_getLast ne, Option.some.injEq] at hl
    rw [← hl]; exact (List.dropLast_concat_getLast ne).symm
  simp only [subLastLine, flatItem, flatItems_append, flatItems, List.append_nil]
  rw [← List.cons_append, List.getLast?_concat]
  rfl

/-! ## Chains -/

theorem chainMP_shape : ∀ {ps : List Nat} {s cnt : Nat} {f : Fm} {its : List FItem} {e c : Nat}
    {h : Fm}, chainMP s f ps cnt = (its, e, h, c) →
      c = cnt + ps.length ∧ numbered its cnt c ∧
      (ps = [] → its = [] ∧ e = s ∧ h = f) ∧
      (ps ≠ [] → e = c - 1 ∧ ∃ g r, its.getLast? = some (.line e g r))
  | [], s, cnt, f, its, e, c, h, run => by
      simp only [chainMP, Prod.mk.injEq] at run
      obtain ⟨rfl, rfl, rfl, rfl⟩ := run
      exact ⟨rfl, numbered_nil_iff.2 rfl, fun _ => ⟨rfl, rfl, rfl⟩, fun h => absurd rfl h⟩
  | q :: ps, s, cnt, f, its, e, c, h, run => by
      rcases hr : chainMP cnt (consq f) ps (cnt + 1) with ⟨its', e', h', c'⟩
      simp only [chainMP, hr, Prod.mk.injEq] at run
      obtain ⟨rfl, rfl, rfl, rfl⟩ := run
      obtain ⟨hc, hn, hnil, hcons⟩ := chainMP_shape hr
      refine ⟨by simp [hc]; omega, numbered_cons_line (by simp) (by simp) hn,
        fun h => absurd h (by simp), fun _ => ?_⟩
      by_cases hps : ps = []
      · obtain ⟨rfl, rfl, _⟩ := hnil hps
        subst hps
        simp at hc
        exact ⟨by omega, consq f, .mp s q, rfl⟩
      · obtain ⟨h1, g, r, h2⟩ := hcons hps
        refine ⟨h1, g, r, ?_⟩
        rw [List.getLast?_cons, h2]; rfl

theorem chainAE_shape : ∀ {ts : List Nm} {s cnt : Nat} {f : Fm} {its : List FItem} {e c : Nat}
    {h : Fm}, chainAE s f ts cnt = (its, e, h, c) →
      c = cnt + ts.length ∧ numbered its cnt c ∧ h = instAll f ts ∧
      (ts = [] → its = [] ∧ e = s) ∧
      (ts ≠ [] → e = c - 1 ∧ ∃ g r, its.getLast? = some (.line e g r))
  | [], s, cnt, f, its, e, c, h, run => by
      simp only [chainAE, Prod.mk.injEq] at run
      obtain ⟨rfl, rfl, rfl, rfl⟩ := run
      exact ⟨rfl, numbered_nil_iff.2 rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun h => absurd rfl h⟩
  | t :: ts, s, cnt, f, its, e, c, h, run => by
      rcases hr : chainAE cnt (instTop f t) ts (cnt + 1) with ⟨its', e', h', c'⟩
      simp only [chainAE, hr, Prod.mk.injEq] at run
      obtain ⟨rfl, rfl, rfl, rfl⟩ := run
      obtain ⟨hc, hn, hh, hnil, hcons⟩ := chainAE_shape hr
      refine ⟨by simp [hc]; omega, numbered_cons_line (by simp) (by simp) hn, hh,
        fun h => absurd h (by simp), fun _ => ?_⟩
      by_cases hts : ts = []
      · obtain ⟨rfl, rfl⟩ := hnil hts
        subst hts
        simp at hc
        exact ⟨by omega, instTop f t, .forallElim s, rfl⟩
      · obtain ⟨h1, g, r, h2⟩ := hcons hts
        refine ⟨h1, g, r, ?_⟩
        rw [List.getLast?_cons, h2]; rfl

theorem genLines_shape (C : CFCtx) : ∀ {L : List (Nat × Nm)} {s cnt : Nat} {f : Fm}
    {its : List FItem} {e c : Nat} {h : Fm}, C.genLines s f L cnt = (its, e, h, c) →
      c = cnt + L.length ∧ numbered its cnt c ∧ h = L.foldl (fun g ie => C.genStep ie g) f ∧
      (L = [] → its = [] ∧ e = s) ∧
      (L ≠ [] → e = c - 1 ∧ ∃ r, its.getLast? = some (.line e h r))
  | [], s, cnt, f, its, e, c, h, run => by
      simp only [CFCtx.genLines, Prod.mk.injEq] at run
      obtain ⟨rfl, rfl, rfl, rfl⟩ := run
      exact ⟨rfl, numbered_nil_iff.2 rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun h => absurd rfl h⟩
  | ie :: L, s, cnt, f, its, e, c, h, run => by
      rcases hr : C.genLines cnt (C.genStep ie f) L (cnt + 1) with ⟨its', e', h', c'⟩
      simp only [CFCtx.genLines, hr, Prod.mk.injEq] at run
      obtain ⟨rfl, rfl, rfl, rfl⟩ := run
      obtain ⟨hc, hn, hh, hnil, hcons⟩ := genLines_shape C hr
      refine ⟨by simp [hc]; omega, numbered_cons_line (by simp) (by simp) hn, by simp [hh],
        fun h => absurd h (by simp), fun _ => ?_⟩
      by_cases hL : L = []
      · obtain ⟨rfl, rfl⟩ := hnil hL
        subst hL
        simp at hc hh
        exact ⟨by omega, .forallIntro s, by rw [hh]; rfl⟩
      · obtain ⟨h1, r, h2⟩ := hcons hL
        refine ⟨h1, r, ?_⟩
        rw [List.getLast?_cons, h2]; rfl

/-! ## Citations, subproofs, and parts -/

theorem cite_shape {C : CFCtx} {bk : Bank} {τ : Nm → Nm} {k : Nat} {pv : Prov}
    {cnt : Nat} {its : List FItem} {e c : Nat} {f : Fm}
    (run : C.cite bk τ k pv cnt = (its, e, f, c)) :
    cnt ≤ c ∧ numbered its cnt c ∧ (its ≠ [] → e = c - 1) := by
  by_cases ha : C.isAsm k = true
  · simp only [CFCtx.cite, ha, ite_true, Prod.mk.injEq] at run
    obtain ⟨rfl, _, _, rfl⟩ := run
    exact ⟨Nat.le_refl _, numbered_nil_iff.2 rfl, fun h => absurd rfl h⟩
  · rcases r1 : chainAE (bankLine bk k) (C.closedGen k) (C.cfE.reverse.map τ) cnt with
      ⟨its1, e1, f1, c1⟩
    rcases r2 : chainMP e1 f1 ((C.cfDeps k).map (fun a => (provLine pv a).1)) c1 with
      ⟨its2, e2, f2, c2⟩
    simp only [CFCtx.cite, ha, r1, r2, Prod.mk.injEq] at run
    obtain ⟨rfl, rfl, rfl, rfl⟩ := run
    obtain ⟨a1, a2, _, _, a4⟩ := chainAE_shape r1
    obtain ⟨m1, m2, m3, m4⟩ := chainMP_shape r2
    refine ⟨by omega, numbered_append a2 m2, fun ne => ?_⟩
    by_cases hd : (C.cfDeps k).map (fun a => (provLine pv a).1) = []
    · obtain ⟨rfl, rfl, _⟩ := m3 hd
      have : its1 ≠ [] := by simpa using ne
      have hE : C.cfE.reverse.map τ ≠ [] := by
        intro h; obtain ⟨h', _⟩ := (chainAE_shape r1).2.2.2.1 h; exact this h'
      rw [hd] at m1
      simp at m1
      have := (a4 hE).1
      omega
    · exact (m4 hd).1

theorem dsub_shape {C : CFCtx} {bk : Bank} {τ : Nm → Nm} {a k : Nat} {pv : Prov} {cnt : Nat}
    {s : FItem} {h e c : Nat} (run : C.dsub bk τ a k pv cnt = (s, h, e, c)) :
    h = cnt ∧ h < e ∧ c = e + 1 ∧ numbered [s] cnt c ∧
      ∃ body, s = .sub cnt ((C.cfFm a).mapn τ) body ∧
        subLastLine cnt ((C.cfFm a).mapn τ) body = e := by
  rcases r : C.cite bk τ k ((a, cnt, (C.cfFm a).mapn τ) :: pv) (cnt + 1) with ⟨its, e1, f1, c1⟩
  simp only [CFCtx.dsub, r, Prod.mk.injEq] at run
  obtain ⟨rfl, rfl, rfl, rfl⟩ := run
  obtain ⟨le, nb, _⟩ := cite_shape r
  have nb' : numbered (its ++ [.line c1 f1 (.reit e1)]) (cnt + 1) (c1 + 1) :=
    numbered_append nb (numbered_line (by simp) (by simp))
  refine ⟨rfl, by omega, rfl, numbered_sub nb' (by simp) ⟨c1, f1, .reit e1, by simp⟩, _, rfl, ?_⟩
  exact subLastLine_end (g := f1) (r := .reit e1) (by simp)

theorem parts_shape {C : CFCtx} {bk : Bank} {τ : Nm → Nm} {pv : Prov} :
    ∀ {ps : List Part} {cnt : Nat} {its : List FItem} {rs : List Nat} {c : Nat},
      C.parts bk τ ps pv cnt = (its, rs, c) → cnt ≤ c ∧ numbered its cnt c
  | [], cnt, its, rs, c, run => by
      simp only [CFCtx.parts, Prod.mk.injEq] at run
      obtain ⟨rfl, rfl, rfl⟩ := run
      exact ⟨Nat.le_refl _, numbered_nil_iff.2 rfl⟩
  | .cite i :: ps, cnt, its, rs, c, run => by
      rcases r : C.cite bk τ i pv cnt with ⟨a, e, f, c1⟩
      rcases r2 : C.parts bk τ ps pv c1 with ⟨b, rs', c2⟩
      simp only [CFCtx.parts, r, r2, Prod.mk.injEq] at run
      obtain ⟨rfl, rfl, rfl⟩ := run
      obtain ⟨l1, n1, _⟩ := cite_shape r
      obtain ⟨l2, n2⟩ := parts_shape r2
      exact ⟨by omega, numbered_append n1 n2⟩
  | .sub a k :: ps, cnt, its, rs, c, run => by
      rcases r : C.dsub bk τ a k pv cnt with ⟨s, h, e, c1⟩
      rcases r2 : C.parts bk τ ps pv c1 with ⟨b, rs', c2⟩
      simp only [CFCtx.parts, r, r2, Prod.mk.injEq] at run
      obtain ⟨rfl, rfl, rfl⟩ := run
      obtain ⟨_, _, _, n1, _⟩ := dsub_shape r
      obtain ⟨l2, n2⟩ := parts_shape r2
      exact ⟨Nat.le_trans n1.1 l2, numbered_append (xs := [s]) n1 n2⟩

/-! ## Lines and blocks -/

/-- A block ends in a line at its own level, and that line carries its result. -/
def block (its : List FItem) (e : Nat) (f : Fm) (c cnt : Nat) : Prop :=
  numbered its cnt c ∧ its ≠ [] ∧ cnt ≤ e ∧ c = e + 1 ∧ ∃ r, its.getLast? = some (.line e f r)

theorem reJ_toFitch_clean {j : Just} (hj : j ≠ .assumption) (rs : List Nat) :
    (reJ j rs).toFitch ≠ .assume ∧ (reJ j rs).toFitch ≠ .premise := by
  cases j <;> simp_all [reJ, Just.toFitch]

theorem lineBody_shape {C : CFCtx} {bk : Bank} {τ : Nm → Nm} {m : Nat} {pv : Prov} {cnt : Nat}
    {its : List FItem} {e : Nat} {f : Fm} {c : Nat}
    (run : C.lineBody bk τ m pv cnt = (its, e, f, c)) : block its e f c cnt := by
  by_cases hj : (C.srcLine m).justification = .assumption
  · simp only [CFCtx.lineBody, hj, ite_true, Prod.mk.injEq] at run
    obtain ⟨rfl, rfl, rfl, rfl⟩ := run
    exact ⟨numbered_line (by simp) (by simp), by simp, Nat.le_refl _, rfl, _, rfl⟩
  · rcases r : C.parts bk (C.eigW τ (lineEigen C.cfP (C.srcLine m).formula
        (C.srcLine m).justification)) (partsOf (C.srcLine m).justification) pv cnt with
      ⟨pits, rs, c1⟩
    simp only [CFCtx.lineBody, hj, ite_false, r, Prod.mk.injEq] at run
    obtain ⟨rfl, rfl, rfl, rfl⟩ := run
    obtain ⟨le, np⟩ := parts_shape r
    obtain ⟨n1, n2⟩ := reJ_toFitch_clean hj rs
    exact ⟨numbered_append np (numbered_line n1 n2), by simp, le, rfl,
      (reJ (C.srcLine m).justification rs).toFitch, by simp⟩

theorem nest_shape {C : CFCtx} {bk : Bank} {τ : Nm → Nm} {m : Nat} :
    ∀ {as : List Nat} {pv : Prov} {cnt : Nat} {its : List FItem} {e : Nat} {f : Fm} {c : Nat},
      C.nest bk τ m as pv cnt = (its, e, f, c) → block its e f c cnt
  | [], pv, cnt, its, e, f, c, run => by
      simp only [CFCtx.nest] at run
      exact lineBody_shape run
  | a :: as, pv, cnt, its, e, f, c, run => by
      rcases r : C.nest bk τ m as ((a, cnt, (C.cfFm a).mapn τ) :: pv) (cnt + 1) with
        ⟨inner, e', f', c1⟩
      simp only [CFCtx.nest, r, Prod.mk.injEq] at run
      obtain ⟨rfl, rfl, rfl, rfl⟩ := run
      obtain ⟨ni, ne, le, hc, r', hl⟩ := nest_shape r
      have ns : numbered [.sub cnt ((C.cfFm a).mapn τ) inner] cnt c1 :=
        numbered_sub ni ne ⟨e', f', r', hl⟩
      exact ⟨numbered_append (xs := [_]) ns (numbered_line (by simp) (by simp)), by simp,
        by omega, rfl, .cp (cnt, e'), by simp⟩

end LF
