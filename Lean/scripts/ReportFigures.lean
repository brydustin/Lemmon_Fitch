/-
Prints the proofs displayed in dependency-and-scope.tex, from their Lean definitions, into
../figures/proofs/.  Run from Lean/:  lake env lean scripts/ReportFigures.lean
Notation follows the paper: Lemmon rows cite before the rule, Fitch rows after it.
-/
import LemmonFitch

namespace LF.ReportFigures

/-- A name longer than one letter is set with `\mathit`, so `cc` is not read as a product. -/
def ident (a : String) : String := if a.length ≤ 1 then a else "\\mathit{" ++ a ++ "}"

def trm : Trm → String
  | .nm a => ident a
  | .vr x => ident x

def wrap (paren : Bool) (s : String) : String := if paren then "(" ++ s ++ ")" else s

/-- A formula; `paren` asks for parentheses around a binary connective. -/
def fm (paren : Bool) : Fm → String
  | .atom p [] => p
  | .atom p ts => p ++ "(" ++ ", ".intercalate (ts.map trm) ++ ")"
  | .eqf t u => trm t ++ " = " ++ trm u
  | .bot => "\\bot"
  | .neg p => "\\neg " ++ fm true p
  | .conj p q => wrap paren (fm true p ++ " \\wedge " ++ fm true q)
  | .disj p q => wrap paren (fm true p ++ " \\vee " ++ fm true q)
  | .impl p q => wrap paren (fm true p ++ " \\to " ++ fm true q)
  | .iff p q => wrap paren (fm true p ++ " \\leftrightarrow " ++ fm true q)
  | .uni x p => "\\forall " ++ x ++ "\\, " ++ fm true p
  | .exi x p => "\\exists " ++ x ++ "\\, " ++ fm true p

def math (p : Fm) : String := "$" ++ fm false p ++ "$"

def nums (l : List Nat) : String := ",".intercalate (l.map toString)

def pair (s : Subref) : String := s!"{s.1}--{s.2}"

/-- A Lemmon justification: cited lines, then the rule. -/
def just : Just → String
  | .assumption => "A"
  | .mp i j => s!"{i},{j} MP"
  | .cp a c => s!"{a},{c} CP"
  | .raa a c => s!"{a},{c} RAA"
  | .dn i => s!"{i} DN"
  | .botI i j => s!"{i},{j} $\\bot$I"
  | .andIntro i j => s!"{i},{j} $\\wedge$I"
  | .andElimL i | .andElimR i => s!"{i} $\\wedge$E"
  | .orIntroL i | .orIntroR i => s!"{i} $\\vee$I"
  | .orElim d a1 c1 a2 c2 => s!"{nums [d, a1, c1, a2, c2]} $\\vee$E"
  | .iffIntro i j => s!"{i},{j} $\\leftrightarrow$I"
  | .iffElimL i | .iffElimR i => s!"{i} $\\leftrightarrow$E"
  | .forallElim i => s!"{i} $\\forall$E"
  | .forallIntro i => s!"{i} $\\forall$I"
  | .existsIntro i => s!"{i} $\\exists$I"
  | .existsElim m a c => s!"{nums [m, a, c]} $\\exists$E"
  | .eqIntro => "=I"
  | .eqElim i j => s!"{i},{j} =E"
  | .reit i => s!"{i} R"

/-- A Fitch rule: the rule, then what it cites. -/
def rule : FRule → String
  | .premise => "Premise"
  | .assume => "Assume"
  | .mp i j => s!"MP {i},{j}"
  | .cp s => s!"CP {pair s}"
  | .raa s => s!"RAA {pair s}"
  | .dn i => s!"DN {i}"
  | .botI i j => s!"$\\bot$I {i},{j}"
  | .andIntro i j => s!"$\\wedge$I {i},{j}"
  | .andElimL i | .andElimR i => s!"$\\wedge$E {i}"
  | .orIntroL i | .orIntroR i => s!"$\\vee$I {i}"
  | .orElim d s t => s!"$\\vee$E {d}, {pair s}, {pair t}"
  | .iffIntro i j => s!"$\\leftrightarrow$I {i},{j}"
  | .iffElimL i | .iffElimR i => s!"$\\leftrightarrow$E {i}"
  | .forallElim i => s!"$\\forall$E {i}"
  | .forallIntro i => s!"$\\forall$I {i}"
  | .existsIntro i => s!"$\\exists$I {i}"
  | .existsElim m s => s!"$\\exists$E {m}, {pair s}"
  | .eqIntro => "=I"
  | .eqElim i j => s!"=E {i},{j}"
  | .reit i => s!"R {i}"

def lemmon (P : LemmonProof) : String :=
  let row (l : PLine) : String :=
    s!"\\dep\{{nums l.references.toList}} & ({l.lineNumber}) & {math l.formula} & {just l.justification} \\\\\n"
  "\\begin{lemmonproof}\n" ++ String.join (P.map row) ++ "\\end{lemmonproof}\n"

def bars (d : Nat) : String := String.join (List.replicate d "\\fbar")

partial def fitchRows (d : Nat) : List FItem → String
  | [] => ""
  | .line n φ r :: rest => s!"{n} & {bars d}{math φ} & {rule r} \\\\\n" ++ fitchRows d rest
  | .sub a φ body :: rest =>
      s!"{a} & {bars (d + 1)}{math φ} & Assume \\\\\n" ++ fitchRows (d + 1) body ++ fitchRows d rest

def fitch (F : FitchProof) : String :=
  "\\begin{fitchproof}\n" ++ fitchRows 0 F ++ "\\end{fitchproof}\n"

/-- A general subproof opens with its name in a box. -/
partial def genRows (d : Nat) : List GenItem → String
  | [] => ""
  | .line n φ r :: rest => s!"{n} & {bars d}{math φ} & {rule r} \\\\\n" ++ genRows d rest
  | .asm a φ body :: rest =>
      s!"{a} & {bars (d + 1)}{math φ} & Assume \\\\\n" ++ genRows (d + 1) body ++ genRows d rest
  | .gen a body :: rest =>
      s!" & {bars (d + 1)}\\fbox\{${ident a}$} & \\\\\n" ++ genRows (d + 1) body ++ genRows d rest

def general (G : GenProof) : String :=
  "\\begin{fitchproof}\n" ++ genRows 0 G ++ "\\end{fitchproof}\n"

/-- A derivation tree in `bussproofs`: discharged leaves in brackets, each leaf
labelled with its line, each discharge with the label it closes. -/
partial def tree : Deriv → String
  | .assume φ n => s!"\\AxiomC\{$[{fm false φ}]^\{{n}}$}\n"
  | .premise φ n => s!"\\AxiomC\{${fm false φ}^\{{n}}$}\n"
  | d =>
      let (lab, kids) : String × List Deriv := match d with
        | .mp _ a b => ("MP", [a, b])
        | .cp _ k _ a => (s!"CP {k}", [a])
        | .raa _ k _ a => (s!"RAA {k}", [a])
        | .dn _ a => ("DN", [a])
        | .botI _ a b => ("$\\bot$I", [a, b])
        | .andIntro _ a b => ("$\\wedge$I", [a, b])
        | .andElimL _ a | .andElimR _ a => ("$\\wedge$E", [a])
        | .orIntroL _ a | .orIntroR _ a => ("$\\vee$I", [a])
        | .orElim _ a k1 _ b k2 _ c => (s!"$\\vee$E {k1},{k2}", [a, b, c])
        | .iffIntro _ a b => ("$\\leftrightarrow$I", [a, b])
        | .iffElimL _ a | .iffElimR _ a => ("$\\leftrightarrow$E", [a])
        | .forallElim _ a => ("$\\forall$E", [a])
        | .forallIntro _ a => ("$\\forall$I", [a])
        | .existsIntro _ a => ("$\\exists$I", [a])
        | .existsElim _ a k _ b => (s!"$\\exists$E {k}", [a, b])
        | .eqElim _ a b => ("=E", [a, b])
        | .reit _ a => ("R", [a])
        | _ => ("=I", [])
      let inf := match kids.length with
        | 0 => "\\AxiomC" | 1 => "\\UnaryInfC" | 2 => "\\BinaryInfC" | _ => "\\TrinaryInfC"
      String.join (kids.map tree) ++ s!"\\RightLabel\{\\small {lab}}\n{inf}\{{math d.form}}\n"

def derivation (d : Deriv) : String :=
  "\\begin{prooftree}\n" ++ tree d ++ "\\end{prooftree}\n"

def out : List (String × String) :=
  [ ("sec2-lemmon", lemmon sec2Lemmon), ("sec2-fitch", fitch sec2Fitch)
  , ("ex11-lemmon", lemmon ex11), ("ex11-deriv", derivation ex11Deriv), ("ex11-tree", fitch ex11Tree)
  , ("ex12-lemmon", lemmon ex12), ("ex12-deriv", derivation ex12Deriv), ("ex12-tree", fitch ex12Tree)
  , ("c27-lemmon", lemmon c27)
  , ("cor6-wide", fitch cor6Wide), ("cor6-narrow", fitch cor6Narrow), ("cor6-delta", lemmon (δ cor6Wide))
  , ("premMid-lemmon", lemmon premMid), ("premMid-image", fitch premMidImage)
  , ("premMid-tree", fitch premMidTree)
  , ("thm22-lemmon", lemmon thm22Lemmon), ("thm22-fitch-bad", fitch thm22FitchBad)
  , ("thm22-fitch-tree", fitch thm22FitchTree), ("thm22-fitch-good", fitch thm22FitchGood)
  , ("c27-closed-a", fitch ((closedFormTranslation c27).take 9))
  , ("c27-closed-b", fitch ((closedFormTranslation c27).drop 9))
  , ("shared-lemmon", lemmon sharedInstance), ("shared-fitch", fitch sharedInstanceFitch)
  , ("thm22-general", general thm22General)
  , ("exE-lemmon", lemmon exELemmon)
  , ("exE-fitch-bad", match lemmonToFitchDirect exELemmon with | .inr F => fitch F | .inl _ => "")
  , ("exE-fitch-tree", match lemmonToFitchChecked exELemmon with | .inr (_, F) => fitch F | .inl _ => "")
  , ("open-assumption", fitch openAssumptionFitch)
  , ("doubling2-lemmon", lemmon (doubling 2))
  , ("doubling2-tree", match lemmonToFitchChecked (doubling 2) with | .inr (_, F) => fitch F | .inl _ => "") ]

end LF.ReportFigures

open LF.ReportFigures in
#eval do
  IO.FS.createDirAll "../figures/proofs"
  for (name, body) in out do
    IO.FS.writeFile s!"../figures/proofs/{name}.tex"
      ("% Generated by Lean/scripts/ReportFigures.lean; do not edit.\n" ++ body)
  IO.println s!"wrote {out.length} files"
