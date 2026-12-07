/-
Port of LF_Closed_Form_Size.thy: how many lines each step adds, and the sizes of
the context.
-/
import LemmonFitch.ClosedFormKept

namespace LF
set_option linter.unusedSimpArgs false

/-! ## How many lines each step adds -/

theorem cite_count {C : CFCtx} {bk : Bank} {τ : Nm → Nm} {k : Nat} {pv : Prov} {cnt : Nat}
    {its : List FItem} {e : Nat} {f : Fm} {c : Nat}
    (run : C.cite bk τ k pv cnt = (its, e, f, c)) :
    c ≤ cnt + C.cfE.length + (C.cfDeps k).length := by
  by_cases ha : C.isAsm k = true
  · simp only [CFCtx.cite, ha, ite_true, Prod.mk.injEq] at run
    obtain ⟨_, _, _, rfl⟩ := run
    omega
  · rcases r1 : chainAE (bankLine bk k) (C.closedGen k) (C.cfE.reverse.map τ) cnt with
      ⟨its1, e1, f1, c1⟩
    rcases r2 : chainMP e1 f1 ((C.cfDeps k).map (fun a => (provLine pv a).1)) c1 with
      ⟨its2, e2, f2, c2⟩
    simp only [CFCtx.cite, ha, r1, r2, Prod.mk.injEq] at run
    obtain ⟨_, _, _, rfl⟩ := run
    have h1 := (chainAE_shape r1).1
    have h2 := (chainMP_shape r2).1
    simp only [List.length_map, List.length_reverse] at h1 h2
    omega

theorem dsub_count {C : CFCtx} {bk : Bank} {τ : Nm → Nm} {a k : Nat} {pv : Prov} {cnt : Nat}
    {s : FItem} {h e c : Nat} (run : C.dsub bk τ a k pv cnt = (s, h, e, c)) :
    c ≤ cnt + 2 + C.cfE.length + (C.cfDeps k).length := by
  rcases r : C.cite bk τ k ((a, cnt, (C.cfFm a).mapn τ) :: pv) (cnt + 1) with ⟨its, e1, f1, c1⟩
  simp only [CFCtx.dsub, r, Prod.mk.injEq] at run
  obtain ⟨_, _, _, rfl⟩ := run
  have := cite_count r
  omega

theorem partsOf_length (j : Just) : (partsOf j).length ≤ 3 := by
  cases j <;> simp [partsOf, Just.citedLines]

theorem parts_count {C : CFCtx} {bk : Bank} {τ : Nm → Nm} {pv : Prov} {N : Nat}
    (dN : ∀ k, (C.cfDeps k).length ≤ N) (eN : C.cfE.length ≤ N) :
    ∀ {ps : List Part} {cnt : Nat} {its : List FItem} {rs : List Nat} {c : Nat},
      C.parts bk τ ps pv cnt = (its, rs, c) → c ≤ cnt + ps.length * (2 * N + 2)
  | [], cnt, its, rs, c, run => by
      simp only [CFCtx.parts, Prod.mk.injEq] at run
      obtain ⟨_, _, rfl⟩ := run
      omega
  | .cite i :: ps, cnt, its, rs, c, run => by
      rcases r : C.cite bk τ i pv cnt with ⟨a, e, f, c1⟩
      rcases r2 : C.parts bk τ ps pv c1 with ⟨b, rs', c2⟩
      simp only [CFCtx.parts, r, r2, Prod.mk.injEq] at run
      obtain ⟨_, _, rfl⟩ := run
      have h1 := cite_count r
      have h2 := parts_count dN eN r2
      have := dN i
      rw [List.length_cons, Nat.add_mul]
      omega
  | .sub a k :: ps, cnt, its, rs, c, run => by
      rcases r : C.dsub bk τ a k pv cnt with ⟨s, h, e, c1⟩
      rcases r2 : C.parts bk τ ps pv c1 with ⟨b, rs', c2⟩
      simp only [CFCtx.parts, r, r2, Prod.mk.injEq] at run
      obtain ⟨_, _, rfl⟩ := run
      have h1 := dsub_count r
      have h2 := parts_count dN eN r2
      have := dN k
      rw [List.length_cons, Nat.add_mul]
      omega

theorem lineBody_count {C : CFCtx} {bk : Bank} {τ : Nm → Nm} {m : Nat} {pv : Prov} {cnt : Nat}
    {its : List FItem} {e : Nat} {f : Fm} {c : Nat} {N : Nat}
    (run : C.lineBody bk τ m pv cnt = (its, e, f, c))
    (dN : ∀ k, (C.cfDeps k).length ≤ N) (eN : C.cfE.length ≤ N) :
    c ≤ cnt + 6 * N + 7 := by
  by_cases hj : (C.srcLine m).justification = .assumption
  · simp only [CFCtx.lineBody, hj, ↓reduceIte, Prod.mk.injEq] at run
    obtain ⟨_, _, _, rfl⟩ := run
    omega
  · rcases r : C.parts bk (C.eigW τ (lineEigen C.cfP (C.srcLine m).formula
        (C.srcLine m).justification)) (partsOf (C.srcLine m).justification) pv cnt with
      ⟨pits, rs, c1⟩
    simp only [CFCtx.lineBody, hj, ↓reduceIte, r, Prod.mk.injEq] at run
    obtain ⟨_, _, _, rfl⟩ := run
    have h1 := parts_count dN eN r
    have h2 := Nat.mul_le_mul_right (2 * N + 2) (partsOf_length (C.srcLine m).justification)
    omega

theorem nest_count {C : CFCtx} {bk : Bank} {τ : Nm → Nm} {m : Nat} {N : Nat}
    (dN : ∀ k, (C.cfDeps k).length ≤ N) (eN : C.cfE.length ≤ N) :
    ∀ {as : List Nat} {pv : Prov} {cnt : Nat} {its : List FItem} {e : Nat} {f : Fm} {c : Nat},
      C.nest bk τ m as pv cnt = (its, e, f, c) → c ≤ cnt + 2 * as.length + 6 * N + 7
  | [], pv, cnt, its, e, f, c, run => by
      simp only [CFCtx.nest] at run
      have := lineBody_count run dN eN
      simp only [List.length_nil]
      omega
  | a :: as, pv, cnt, its, e, f, c, run => by
      rcases r : C.nest bk τ m as ((a, cnt, (C.cfFm a).mapn τ) :: pv) (cnt + 1) with
        ⟨inner, e', f', c1⟩
      simp only [CFCtx.nest, r, Prod.mk.injEq] at run
      obtain ⟨_, _, _, rfl⟩ := run
      have := nest_count dN eN r
      simp only [List.length_cons]
      omega

theorem bankStep_count {C : CFCtx} {bk : Bank} {m cnt : Nat} {its : List FItem} {bk' : Bank}
    {c N : Nat} (run : C.bankStep bk m cnt = (its, bk', c))
    (dN : ∀ k, (C.cfDeps k).length ≤ N) (eN : C.cfE.length ≤ N) :
    c ≤ cnt + 9 * N + 7 := by
  by_cases ha : C.isAsm m = true
  · simp only [CFCtx.bankStep, ha, ite_true, Prod.mk.injEq] at run
    obtain ⟨_, _, rfl⟩ := run
    omega
  · rcases r1 : C.nest bk C.sig m (C.cfDeps m) [] cnt with ⟨b, e, f, c1⟩
    rcases r2 : C.genLines e f (enumerate 0 C.cfE) c1 with ⟨g, u, h, c2⟩
    simp only [CFCtx.bankStep, ha, r1, r2, Prod.mk.injEq] at run
    obtain ⟨_, _, rfl⟩ := run
    have h1 := nest_count dN eN r1
    have h2 := (genLines_shape C r2).1
    have := dN m
    rw [length_enumerate] at h2
    omega

theorem srcStep_count {C : CFCtx} {pv0 : Prov} {bk : Bank} {m cnt : Nat} {its : List FItem}
    {c N : Nat} (run : C.srcStep pv0 bk m cnt = (its, c))
    (dN : ∀ k, (C.cfDeps k).length ≤ N) (eN : C.cfE.length ≤ N) :
    c ≤ cnt + 8 * N + 7 := by
  by_cases hm : m ∈ C.cfPrem
  · simp only [CFCtx.srcStep, hm, ↓reduceIte, Prod.mk.injEq] at run
    obtain ⟨_, rfl⟩ := run
    omega
  · rcases r : C.nest bk id m ((C.cfDeps m).filter (fun a => a ∉ C.cfPrem)) pv0 cnt with
      ⟨s, e, f, c'⟩
    simp only [CFCtx.srcStep, hm, ↓reduceIte, r, Prod.mk.injEq] at run
    obtain ⟨_, rfl⟩ := run
    have h1 := nest_count dN eN r
    have h2 := List.length_filter_le (fun a => decide (a ∉ C.cfPrem)) (C.cfDeps m)
    have := dN m
    omega

theorem cfSteps_count {C : CFCtx} {pv0 : Prov} {N : Nat}
    (dN : ∀ k, (C.cfDeps k).length ≤ N) (eN : C.cfE.length ≤ N) :
    ∀ {ls : LemmonProof} {bk : Bank} {cnt : Nat} {its : List FItem} {c : Nat},
      C.cfSteps pv0 bk cnt ls = (its, c) → c ≤ cnt + ls.length * (17 * N + 14)
  | [], bk, cnt, its, c, run => by
      simp only [CFCtx.cfSteps, Prod.mk.injEq] at run
      obtain ⟨_, rfl⟩ := run
      omega
  | l :: ls, bk, cnt, its, c, run => by
      rcases r1 : C.bankStep bk l.lineNumber cnt with ⟨b, bk1, c1⟩
      rcases r2 : C.srcStep pv0 bk1 l.lineNumber c1 with ⟨s, c2⟩
      rcases r3 : C.cfSteps pv0 bk1 c2 ls with ⟨rest, c3⟩
      simp only [CFCtx.cfSteps, r1, r2, r3, Prod.mk.injEq] at run
      obtain ⟨_, rfl⟩ := run
      have h1 := bankStep_count r1 dN eN
      have h2 := srcStep_count r2 dN eN
      have h3 := cfSteps_count dN eN r3
      rw [List.length_cons, Nat.add_mul]
      omega

/-! ## The sizes of the context -/

theorem refs_length {P : LemmonProof} (cor : lemmonCorrect P) {l : PLine} (hl : l ∈ P) :
    l.references.toList.length ≤ P.length := by
  have nd : l.references.toList.Nodup := l.references.sorted.imp (fun h => Nat.ne_of_lt h)
  have sub : l.references.toList ⊆ P.map PLine.lineNumber :=
    fun x hx => (src_facts cor hl).2.2.1 x hx
  have := List.Nodup.length_le_of_subset nd sub
  simpa using this

theorem length_cfDeps {P : LemmonProof} (cor : lemmonCorrect P) (k : Nat) :
    ((mkCtx P).cfDeps k).length ≤ P.length := by
  show (depsAt P k).toList.length ≤ P.length
  unfold depsAt
  cases h : lookupLine P k with
  | none => simp [EmptyCollection.emptyCollection, NSet.empty]
  | some l =>
      obtain ⟨_, hl⟩ := lookupLine_some h
      exact refs_length cor hl

theorem length_cfE (P : LemmonProof) : (mkCtx P).cfE.length ≤ P.length :=
  Nat.le_trans (length_remdups_le _) (List.length_filterMap_le _ _)

theorem length_cfPrem {P : LemmonProof} (cor : lemmonCorrect P) :
    (mkCtx P).cfPrem.length ≤ P.length := by
  show (match P.getLast? with
    | none => []
    | some l => l.references.toList).length ≤ P.length
  cases h : P.getLast? with
  | none => simp
  | some l =>
      obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.1 h
      exact refs_length cor (by simp)

end LF
