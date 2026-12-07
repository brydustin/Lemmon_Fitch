/-
Port of LF_Closed_Form.thy: a translation that keeps every source line and
redirects citations to auxiliary lines.  Each derived line is first proved in
closed form, as an implication from the assumptions it rests on, with fresh
copies of the eigenvariables generalised.  Citations of a derived line become
instances of its closed form, detached by modus ponens.
-/
import LemmonFitch.Conjecture27
import LemmonFitch.Check

namespace LF

/-! ## Renaming names, and abstracting a name to a variable -/

def Trm.mapn (f : Nm → Nm) : Trm → Trm
  | .nm a => .nm (f a)
  | .vr x => .vr x

def Fm.mapn (f : Nm → Nm) : Fm → Fm
  | .atom p ts => .atom p (ts.map (Trm.mapn f))
  | .eqf t u => .eqf (t.mapn f) (u.mapn f)
  | .bot => .bot
  | .neg p => .neg (p.mapn f)
  | .conj p q => .conj (p.mapn f) (q.mapn f)
  | .disj p q => .disj (p.mapn f) (q.mapn f)
  | .impl p q => .impl (p.mapn f) (q.mapn f)
  | .iff p q => .iff (p.mapn f) (q.mapn f)
  | .uni x p => .uni x (p.mapn f)
  | .exi x p => .exi x (p.mapn f)

def Trm.abst (a : Nm) (z : Vr) : Trm → Trm
  | .nm b => if b = a then .vr z else .nm b
  | .vr x => .vr x

def Fm.abst (a : Nm) (z : Vr) : Fm → Fm
  | .atom p ts => .atom p (ts.map (Trm.abst a z))
  | .eqf t u => .eqf (t.abst a z) (u.abst a z)
  | .bot => .bot
  | .neg p => .neg (p.abst a z)
  | .conj p q => .conj (p.abst a z) (q.abst a z)
  | .disj p q => .disj (p.abst a z) (q.abst a z)
  | .impl p q => .impl (p.abst a z) (q.abst a z)
  | .iff p q => .iff (p.abst a z) (q.abst a z)
  | .uni x p => .uni x (p.abst a z)
  | .exi x p => .exi x (p.abst a z)

def Trm.vars : Trm → List Vr
  | .nm _ => []
  | .vr x => [x]

/-- Every variable of a formula, bound or free. -/
def Fm.allVars : Fm → List Vr
  | .atom _ ts => (ts.map Trm.vars).flatten
  | .eqf t u => t.vars ++ u.vars
  | .bot => []
  | .neg p => p.allVars
  | .conj p q | .disj p q | .impl p q | .iff p q => p.allVars ++ q.allVars
  | .uni x p | .exi x p => x :: p.allVars

def imps (As : List Fm) (B : Fm) : Fm := As.foldr .impl B

/-- Isabelle's `remdups`: the last occurrence of each element is kept. -/
def remdups [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => if x ∈ xs then remdups xs else x :: remdups xs

/-- Isabelle's `enumerate`: each element with its position, counting from `n`. -/
def enumerate (n : Nat) (xs : List α) : List (Nat × α) :=
  (List.range' n xs.length).zip xs

/-! ## Rules with their citations replaced -/

/-- The rule `j` citing the lines `rs`, position by position. -/
def reJ (j : Just) (rs : List Nat) : Just :=
  let r (k : Nat) : Nat := rs.getD k 0
  match j with
  | .assumption => .assumption
  | .mp _ _ => .mp (r 0) (r 1)
  | .cp _ _ => .cp (r 0) (r 1)
  | .raa _ _ => .raa (r 0) (r 1)
  | .dn _ => .dn (r 0)
  | .botI _ _ => .botI (r 0) (r 1)
  | .andIntro _ _ => .andIntro (r 0) (r 1)
  | .andElimL _ => .andElimL (r 0)
  | .andElimR _ => .andElimR (r 0)
  | .orIntroL _ => .orIntroL (r 0)
  | .orIntroR _ => .orIntroR (r 0)
  | .orElim _ _ _ _ _ => .orElim (r 0) (r 1) (r 2) (r 3) (r 4)
  | .iffIntro _ _ => .iffIntro (r 0) (r 1)
  | .iffElimL _ => .iffElimL (r 0)
  | .iffElimR _ => .iffElimR (r 0)
  | .forallElim _ => .forallElim (r 0)
  | .forallIntro _ => .forallIntro (r 0)
  | .existsIntro _ => .existsIntro (r 0)
  | .existsElim _ _ _ => .existsElim (r 0) (r 1) (r 2)
  | .eqIntro => .eqIntro
  | .eqElim _ _ => .eqElim (r 0) (r 1)
  | .reit _ => .reit (r 0)

/-- How the construction treats the citations of a rule: a discharged assumption
and the line it ends at become a subproof, every other citation a line. -/
inductive Part where
  | cite : Nat → Part
  | sub : Nat → Nat → Part
  deriving DecidableEq, Repr

def partsOf (j : Just) : List Part :=
  match j with
  | .cp a c => [.sub a c]
  | .raa a c => [.sub a c]
  | .orElim d a1 c1 a2 c2 => [.cite d, .sub a1 c1, .sub a2 c2]
  | .existsElim m a c => [.cite m, .sub a c]
  | _ => j.citedLines.map .cite

/-! ## The construction -/

/-- The name a universal introduction generalises on, or an existential
elimination takes as its witness. -/
def lineEigen (P : LemmonProof) (phi : Fm) (j : Just) : Option Nm :=
  match j with
  | .forallIntro i =>
      match phi, fmAt P i with
      | .uni x p, some psi => (instWitnesses x p psi).head?
      | _, _ => none
  | .existsElim m a _ =>
      match fmAt P m, fmAt P a with
      | some (.exi x p), some psi => (instWitnesses x p psi).head?
      | _, _ => none
  | _ => none

/-- What the construction reads off the source: the source, its eigenvariables,
a prefix that makes a name fresh, a bound on the length of its variables, and the
assumptions its conclusion rests on. -/
structure CFCtx where
  cfP : LemmonProof
  cfE : List Nm
  cfPre : Nm
  cfVb : Nat
  cfPrem : List Nat

namespace CFCtx

def sig (C : CFCtx) (a : Nm) : Nm := if a ∈ C.cfE then C.cfPre ++ a else a

def zv (C : CFCtx) (i : Nat) : Vr := String.ofList (List.replicate (C.cfVb + 1 + i) 'z')

def cfFm (C : CFCtx) (k : Nat) : Fm := (fmAt C.cfP k).getD .bot

def cfDeps (C : CFCtx) (k : Nat) : List Nat := (depsAt C.cfP k).toList

def isAsm (C : CFCtx) (k : Nat) : Bool := isAssumptionLine C.cfP k

/-- The closed form of line `k` with fresh eigenvariables, and its generalisation
over them. -/
def closedCopy (C : CFCtx) (k : Nat) : Fm :=
  imps ((C.cfDeps k).map (fun a => (C.cfFm a).mapn C.sig)) ((C.cfFm k).mapn C.sig)

def genStep (C : CFCtx) (ie : Nat × Nm) (f : Fm) : Fm :=
  .uni (C.zv ie.1) (f.abst (C.sig ie.2) (C.zv ie.1))

def closedGen (C : CFCtx) (k : Nat) : Fm :=
  (enumerate 0 C.cfE).foldl (fun g ie => C.genStep ie g) (C.closedCopy k)

end CFCtx

abbrev Prov := List (Nat × Nat × Fm)
abbrev Bank := List (Nat × Nat)
abbrev CFOut := List FItem × Nat × Fm × Nat

def provLine (pv : Prov) (a : Nat) : Nat × Fm := (pv.lookup a).getD (0, .bot)

def bankLine (bk : Bank) (k : Nat) : Nat := (bk.lookup k).getD 0

def consq (f : Fm) : Fm :=
  match f with
  | .impl _ b => b
  | _ => f

def instTop (f : Fm) (t : Nm) : Fm :=
  match f with
  | .uni z b => b.inst z t
  | _ => f

def chainMP : Nat → Fm → List Nat → Nat → CFOut
  | s, f, [], cnt => ([], s, f, cnt)
  | s, f, p :: ps, cnt =>
    let (its, e, h, c) := chainMP cnt (consq f) ps (cnt + 1)
    (.line cnt (consq f) (.mp s p) :: its, e, h, c)

def chainAE : Nat → Fm → List Nm → Nat → CFOut
  | s, f, [], cnt => ([], s, f, cnt)
  | s, f, t :: ts, cnt =>
    let (its, e, h, c) := chainAE cnt (instTop f t) ts (cnt + 1)
    (.line cnt (instTop f t) (.forallElim s) :: its, e, h, c)

namespace CFCtx

/-- A line with the formula of source line `k`, renamed by `τ`: the provider of an
assumption, or the generalised closed form of `k` instantiated by `τ` and
detached. -/
def cite (C : CFCtx) (bk : Bank) (τ : Nm → Nm) (k : Nat) (pv : Prov) (cnt : Nat) : CFOut :=
  if C.isAsm k then ([], (provLine pv k).1, (provLine pv k).2, cnt)
  else
    let (its1, e1, f1, c1) := chainAE (bankLine bk k) (C.closedGen k) (C.cfE.reverse.map τ) cnt
    let (its2, e2, f2, c2) := chainMP e1 f1 ((C.cfDeps k).map (fun a => (provLine pv a).1)) c1
    (its1 ++ its2, e2, f2, c2)

/-- The subproof a discharge cites: an assumption with the formula of source line
`a`, a line with the formula of `c`, and its reiteration. -/
def dsub (C : CFCtx) (bk : Bank) (τ : Nm → Nm) (a c : Nat) (pv : Prov) (cnt : Nat) :
    FItem × Nat × Nat × Nat :=
  let hf := (C.cfFm a).mapn τ
  let (its, e, f, c1) := C.cite bk τ c ((a, cnt, hf) :: pv) (cnt + 1)
  (.sub cnt hf (its ++ [.line c1 f (.reit e)]), cnt, c1, c1 + 1)

def parts (C : CFCtx) (bk : Bank) (τ : Nm → Nm) : List Part → Prov → Nat →
    List FItem × List Nat × Nat
  | [], _, cnt => ([], [], cnt)
  | .cite i :: ps, pv, cnt =>
    let (a, e, _, c1) := C.cite bk τ i pv cnt
    let (b, rs, c2) := C.parts bk τ ps pv c1
    (a ++ b, e :: rs, c2)
  | .sub a c :: ps, pv, cnt =>
    let (s, h, e, c1) := C.dsub bk τ a c pv cnt
    let (b, rs, c2) := C.parts bk τ ps pv c1
    (s :: b, h :: e :: rs, c2)

def srcLine (C : CFCtx) (m : Nat) : PLine :=
  (lookupLine C.cfP m).getD ⟨0, .bot, .assumption, ∅⟩

def eigW (C : CFCtx) (τ : Nm → Nm) (c : Option Nm) : Nm → Nm :=
  match c with
  | none => τ
  | some e => fun b => if b = e then C.sig e else τ b

/-- Source line `m` renamed by `τ`, with its eigenvariable made fresh. -/
def lineBody (C : CFCtx) (bk : Bank) (τ : Nm → Nm) (m : Nat) (pv : Prov) (cnt : Nat) : CFOut :=
  let l := C.srcLine m
  let j := l.justification
  let τ' := C.eigW τ (lineEigen C.cfP l.formula j)
  let phi := l.formula.mapn τ'
  if j = .assumption then ([.line cnt phi (.reit (provLine pv m).1)], cnt, phi, cnt + 1)
  else
    let (its, rs, c1) := C.parts bk τ' (partsOf j) pv cnt
    (its ++ [.line c1 phi (reJ j rs).toFitch], c1, phi, c1 + 1)

/-- Open a subproof for each assumption in the list, build the body, and discharge
them in turn. -/
def nest (C : CFCtx) (bk : Bank) (τ : Nm → Nm) (m : Nat) : List Nat → Prov → Nat → CFOut
  | [], pv, cnt => C.lineBody bk τ m pv cnt
  | a :: as, pv, cnt =>
    let hf := (C.cfFm a).mapn τ
    let (inner, e, f, c1) := C.nest bk τ m as ((a, cnt, hf) :: pv) (cnt + 1)
    ([.sub cnt hf inner, .line c1 (.impl hf f) (.cp (cnt, e))], c1, .impl hf f, c1 + 1)

def genLines (C : CFCtx) : Nat → Fm → List (Nat × Nm) → Nat → CFOut
  | s, f, [], cnt => ([], s, f, cnt)
  | s, f, ie :: rest, cnt =>
    let (its, e, h, c) := C.genLines cnt (C.genStep ie f) rest (cnt + 1)
    (.line cnt (C.genStep ie f) (.forallIntro s) :: its, e, h, c)

/-- The closed form of a derived line, proved with fresh eigenvariables and
generalised; then the line itself, under the assumptions it rests on that are not
premises. -/
def bankStep (C : CFCtx) (bk : Bank) (m : Nat) (cnt : Nat) : List FItem × Bank × Nat :=
  if C.isAsm m then ([], bk, cnt)
  else
    let (b, e, f, c1) := C.nest bk C.sig m (C.cfDeps m) [] cnt
    let (g, u, _, c2) := C.genLines e f (enumerate 0 C.cfE) c1
    (b ++ g, (m, u) :: bk, c2)

def srcStep (C : CFCtx) (pv0 : Prov) (bk : Bank) (m : Nat) (cnt : Nat) : List FItem × Nat :=
  if m ∈ C.cfPrem then ([], cnt)
  else
    let (s, _, _, c) := C.nest bk id m ((C.cfDeps m).filter (fun a => a ∉ C.cfPrem)) pv0 cnt
    (s, c)

def cfSteps (C : CFCtx) (pv0 : Prov) : Bank → Nat → LemmonProof → List FItem × Nat
  | _, cnt, [] => ([], cnt)
  | bk, cnt, l :: ls =>
    let (b, bk1, c1) := C.bankStep bk l.lineNumber cnt
    let (s, c2) := C.srcStep pv0 bk1 l.lineNumber c1
    let (rest, c3) := C.cfSteps pv0 bk1 c2 ls
    (b ++ s ++ rest, c3)

end CFCtx

def mkCtx (P : LemmonProof) : CFCtx :=
  { cfP := P
    cfE := remdups (P.filterMap (fun l => lineEigen P l.formula l.justification))
    cfPre := freshFor (P.flatMap (fun l => l.formula.names))
    cfVb := maxlen (P.flatMap (fun l => l.formula.allVars))
    cfPrem := match P.getLast? with
      | none => []
      | some l => l.references.toList }

def premProv (C : CFCtx) : Prov :=
  (enumerate 0 C.cfPrem).map (fun (i, a) => (a, i + 1, C.cfFm a))

def closedFormTranslation (P : LemmonProof) : FitchProof :=
  let C := mkCtx P
  let (bodyItems, cnt) := C.cfSteps (premProv C) [] (C.cfPrem.length + 1) P
  let tail : List FItem := match P.getLast? with
    | some l =>
        if C.isAsm l.lineNumber then
          [.line cnt (C.cfFm l.lineNumber) (.reit (provLine (premProv C) l.lineNumber).1)]
        else []
    | none => []
  (enumerate 0 C.cfPrem).map (fun (i, a) => FItem.line (i + 1) (C.cfFm a) .premise)
    ++ bodyItems ++ tail

end LF
