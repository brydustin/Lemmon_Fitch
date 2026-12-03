/-
Port of LF_Direct.thy: Section 4.  The positional translation from Lemmon to
Fitch and the seven checks it runs before building the image.
-/
import LemmonFitch.Delta

namespace LF

inductive TranslationError where
  | notNested : Nat → Nat → List Nat → TranslationError   -- line, assumption, boxes open
  | outOfScope : Nat → Nat → Nat → TranslationError       -- line, line cited, box closed over it
  | premiseInBox : Nat → Nat → TranslationError           -- line, box it was written inside
  | premiseLate : Nat → Nat → TranslationError            -- premise, earlier non-premise
  | boxReversed : Nat → Nat → TranslationError            -- assumption, discharging line
  | assumptionReused : Nat → Nat → Nat → TranslationError -- assumption, two discharging lines
  | notCorrect : Nat → TranslationError
  deriving DecidableEq, Repr

/-! ## The rule correspondence, the other way -/

def Just.toFitch : Just → FRule
  | .assumption => .premise
  | .mp i j => .mp i j
  | .cp a c => .cp (a, c)
  | .raa a c => .raa (a, c)
  | .dn i => .dn i
  | .botI i j => .botI i j
  | .andIntro i j => .andIntro i j
  | .andElimL i => .andElimL i
  | .andElimR i => .andElimR i
  | .orIntroL i => .orIntroL i
  | .orIntroR i => .orIntroR i
  | .orElim d a1 c1 a2 c2 => .orElim d (a1, c1) (a2, c2)
  | .iffIntro i j => .iffIntro i j
  | .iffElimL i => .iffElimL i
  | .iffElimR i => .iffElimR i
  | .forallElim i => .forallElim i
  | .forallIntro i => .forallIntro i
  | .existsIntro i => .existsIntro i
  | .existsElim m a c => .existsElim m (a, c)
  | .eqIntro => .eqIntro
  | .eqElim i j => .eqElim i j
  | .reit i => .reit i

@[simp] theorem toLemmon_toFitch (j : Just) : j.toFitch.toLemmon = j := by
  cases j <;> rfl

theorem citedSubs_toFitch (j : Just) : j.toFitch.citedSubs = j.dischargePairs := by
  cases j <;> rfl

/-! ## Boxes -/

def boxesOf (P : LemmonProof) : List (Nat × Nat) :=
  (P.map (fun l => l.justification.dischargePairs)).flatten

def dischargedAssumps (P : LemmonProof) : List Nat := (boxesOf P).map Prod.fst

def dischargerOf (P : LemmonProof) (ac : Nat × Nat) : Nat :=
  match P.find? (fun l => l.justification.dischargePairs.contains ac) with
  | some l => l.lineNumber
  | none => 0

/-- Insertion sort (structural, so the kernel evaluates it). -/
def isort : List Nat → List Nat
  | [] => []
  | x :: xs => sinsertDup x (isort xs)
where
  sinsertDup (x : Nat) : List Nat → List Nat
    | [] => [x]
    | y :: ys => if x ≤ y then x :: y :: ys else y :: sinsertDup x ys

/-- The boxes a line sits inside, outermost first. -/
def boxPath (P : LemmonProof) (m : Nat) : List Nat :=
  isort (((boxesOf P).filter (fun ac => decide (ac.1 ≤ m) && decide (m ≤ ac.2))).map Prod.fst)

/-! ## The obstructions -/

def boxOrderError (P : LemmonProof) : Option TranslationError :=
  match (boxesOf P).filter (fun ac => decide (ac.2 < ac.1)) with
  | [] => none
  | ac :: _ => some (.boxReversed ac.1 ac.2)

theorem boxOrderError_none {P : LemmonProof} {ac : Nat × Nat} (h : boxOrderError P = none)
    (hac : ac ∈ boxesOf P) : ac.1 ≤ ac.2 := by
  unfold boxOrderError at h
  split at h
  · rename_i heq
    have : ac ∉ (boxesOf P).filter (fun ac => decide (ac.2 < ac.1)) := by rw [heq]; simp
    simp only [List.mem_filter, decide_eq_true_eq, not_and, Nat.not_lt] at this
    exact this hac
  · simp at h

def boxHeadError (P : LemmonProof) : Option TranslationError :=
  match ((boxesOf P).flatMap (fun x => (boxesOf P).map (fun y => (x, y)))).filter
      (fun xy => decide (xy.1.1 = xy.2.1) && decide (xy.1.2 ≠ xy.2.2)) with
  | [] => none
  | xy :: _ => some (.assumptionReused xy.1.1 xy.1.2 xy.2.2)

theorem boxHeadError_none {P : LemmonProof} {ac b : Nat × Nat} (h : boxHeadError P = none)
    (hac : ac ∈ boxesOf P) (hb : b ∈ boxesOf P) (he : ac.1 = b.1) : ac.2 = b.2 := by
  unfold boxHeadError at h
  split at h
  · rename_i heq
    have hm : (ac, b) ∈ (boxesOf P).flatMap (fun x => (boxesOf P).map (fun y => (x, y))) := by
      simp only [List.mem_flatMap, List.mem_map]; exact ⟨ac, hac, b, hb, rfl⟩
    have : (ac, b) ∉ ((boxesOf P).flatMap (fun x => (boxesOf P).map (fun y => (x, y)))).filter
        (fun xy => decide (xy.1.1 = xy.2.1) && decide (xy.1.2 ≠ xy.2.2)) := by rw [heq]; simp
    simp only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, not_and] at this
    exact Classical.byContradiction (fun hne => this hm he hne)
  · simp at h

/-- Two boxes overlap improperly: neither contains the other, not disjoint. -/
def overlapping (ac b : Nat × Nat) : Bool := decide (ac.1 < b.1) && decide (b.1 ≤ ac.2) && decide (ac.2 < b.2)

def nestingError (P : LemmonProof) : Option TranslationError :=
  match (boxesOf P).filter (fun ac => (boxesOf P).any (overlapping ac)) with
  | [] => none
  | ac :: _ => some (.notNested (dischargerOf P ac) ac.1 (((boxesOf P).filter (overlapping ac)).map Prod.fst))

def premiseError (P : LemmonProof) : Option TranslationError :=
  match P.filter (fun l => l.justification == .assumption &&
                   !(dischargedAssumps P).contains l.lineNumber &&
                   !(boxPath P l.lineNumber).isEmpty) with
  | [] => none
  | l :: _ => some (.premiseInBox l.lineNumber ((boxPath P l.lineNumber).getLast?.getD 0))

def firstDiff : List Nat → List Nat → Nat
  | [], _ => 0
  | x :: _, [] => x
  | x :: xs, y :: ys => if x = y then firstDiff xs ys else x

def badCitations (P : LemmonProof) : List (Nat × Nat) :=
  (P.map (fun l => (l.justification.toFitch.citedLines.filter
      (fun m => !(boxPath P m).isPrefixOf (boxPath P l.lineNumber))).map (Prod.mk l.lineNumber))).flatten

def scopeError (P : LemmonProof) : Option TranslationError :=
  match badCitations P with
  | [] => none
  | (n, m) :: _ => some (.outOfScope n m (firstDiff (boxPath P m) (boxPath P n)))

def subLevel (P : LemmonProof) (ac : Nat × Nat) : List Nat := (boxPath P ac.1).filter (· ≠ ac.1)

def badSubCitations (P : LemmonProof) : List (Nat × Nat × Nat) :=
  (P.map (fun l => (l.justification.dischargePairs.filter
      (fun ac => boxPath P l.lineNumber != subLevel P ac)).map (fun ac => (l.lineNumber, ac.2, ac.1)))).flatten

def subScopeError (P : LemmonProof) : Option TranslationError :=
  match badSubCitations P with
  | [] => none
  | (n, c, a) :: _ => some (.outOfScope n c a)

def isPremiseLine (P : LemmonProof) (l : PLine) : Bool :=
  l.justification == .assumption && !(dischargedAssumps P).contains l.lineNumber

def premiseOrderError (P : LemmonProof) : Option TranslationError :=
  let rest := P.dropWhile (isPremiseLine P)
  match rest.filter (isPremiseLine P) with
  | [] => none
  | l :: _ =>
      match rest with
      | [] => none
      | e :: _ => some (.premiseLate l.lineNumber e.lineNumber)

/-! ## Building the image -/

theorem length_dropWhile_le {α : Type _} (p : α → Bool) : ∀ l : List α, (l.dropWhile p).length ≤ l.length
  | [] => by simp
  | x :: xs => by
      simp only [List.dropWhile]; split
      · have := length_dropWhile_le p xs; simp; omega
      · simp

theorem length_takeWhile_le {α : Type _} (p : α → Bool) : ∀ l : List α, (l.takeWhile p).length ≤ l.length
  | [] => by simp
  | x :: xs => by
      simp only [List.takeWhile]; split
      · have := length_takeWhile_le p xs; simp; omega
      · simp

def buildItems (boxes : List (Nat × Nat)) : LemmonProof → List FItem
  | [] => []
  | l :: ls =>
      match boxes.find? (fun ac => ac.1 == l.lineNumber) with
      | none => .line l.lineNumber l.formula l.justification.toFitch :: buildItems boxes ls
      | some ac =>
          .sub l.lineNumber l.formula (buildItems boxes (ls.takeWhile (fun l' => decide (l'.lineNumber ≤ ac.2))))
            :: buildItems boxes (ls.dropWhile (fun l' => decide (l'.lineNumber ≤ ac.2)))
termination_by ls => ls.length
decreasing_by
  all_goals simp only [List.length_cons]
  all_goals first
    | exact Nat.lt_succ_of_le (length_takeWhile_le _ _)
    | exact Nat.lt_succ_of_le (length_dropWhile_le _ _)
    | omega

def lemmonToFitchDirect (P : LemmonProof) : Sum TranslationError FitchProof :=
  if ¬ lemmonCorrect P then .inl (.notCorrect 0)
  else match boxOrderError P with
  | some e => .inl e
  | none => match boxHeadError P with
  | some e => .inl e
  | none => match nestingError P with
  | some e => .inl e
  | none => match premiseError P with
  | some e => .inl e
  | none => match scopeError P with
  | some e => .inl e
  | none => match subScopeError P with
  | some e => .inl e
  | none => match premiseOrderError P with
  | some e => .inl e
  | none => .inr (buildItems (boxesOf P) P)

/-- A positional image preserves the sequence of lines. -/
theorem buildItems_positional (boxes : List (Nat × Nat)) (ls : LemmonProof) (path : List Nat) :
    (flatItems (buildItems boxes ls) path).map (fun fl => (fl.flNum, fl.flFm)) =
      ls.map (fun l => (l.lineNumber, l.formula)) := by
  induction ls using buildItems.induct boxes generalizing path with
  | case1 => simp [buildItems, flatItems]
  | case2 l ls h ih =>
      rw [buildItems, h]; simp [flatItems, flatItem, ih]
  | case3 l ls ac h ih1 ih2 =>
      rw [buildItems, h]
      simp only [flatItems, flatItem, List.cons_append, List.map_cons]
      rw [List.map_append, ih1, ih2, ← List.map_append, List.takeWhile_append_dropWhile]

/-- What acceptance by the direct translation means. -/
theorem lemmonToFitchDirect_inr {P : LemmonProof} {F : FitchProof}
    (h : lemmonToFitchDirect P = .inr F) :
    lemmonCorrect P ∧ boxOrderError P = none ∧ boxHeadError P = none ∧ nestingError P = none ∧
      premiseError P = none ∧ scopeError P = none ∧ subScopeError P = none ∧
      premiseOrderError P = none ∧ F = buildItems (boxesOf P) P := by
  unfold lemmonToFitchDirect at h
  by_cases hc : lemmonCorrect P
  · simp only [hc, not_true_eq_false, ite_false] at h
    refine ⟨hc, ?_⟩
    cases h1 : boxOrderError P <;> simp only [h1, reduceCtorEq] at h
    cases h2 : boxHeadError P <;> simp only [h2, reduceCtorEq] at h
    cases h3 : nestingError P <;> simp only [h3, reduceCtorEq] at h
    cases h4 : premiseError P <;> simp only [h4, reduceCtorEq] at h
    cases h5 : scopeError P <;> simp only [h5, reduceCtorEq] at h
    cases h6 : subScopeError P <;> simp only [h6, reduceCtorEq] at h
    cases h7 : premiseOrderError P <;> simp only [h7, reduceCtorEq, Sum.inr.injEq] at h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, h.symm⟩
  · simp only [hc, not_false_eq_true, ite_true, reduceCtorEq] at h

theorem lemmonToFitchDirect_positional {P : LemmonProof} {F : FitchProof}
    (h : lemmonToFitchDirect P = .inr F) :
    (flatten F).map (fun fl => (fl.flNum, fl.flFm)) = P.map (fun l => (l.lineNumber, l.formula)) := by
  obtain ⟨-, -, -, -, -, -, -, -, rfl⟩ := lemmonToFitchDirect_inr h
  exact buildItems_positional _ _ _

end LF
