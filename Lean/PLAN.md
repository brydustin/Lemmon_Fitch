# Lean 4 port of the Isabelle Lemmon_Fitch development

Source: `~/Desktop/Lemmon_Fitch` (Isabelle2025-2, 49 theories, ~33k lines). Do not edit it.
Target: this directory, Lean 4.35.0, core only (no Mathlib). Build: `lake build`.

Started 2026-12-02 under `/loop` (self-paced). Each iteration: take the next
unchecked item, port it, `lake build` clean, tick it here, add a DIARY.md line.

## Design decisions
- Names/vars/preds are `String`.
- Isabelle `nat set` dependency sets -> `NSet` (strictly sorted `List Nat`), so
  that equality is set equality and Prop 7 holds literally.
- Checkers are `Bool` functions; theorems say `f x = true`. Witness facts
  (Isabelle `by eval`) by `decide` where the kernel copes, else `native_decide`
  (record which in DIARY.md).

## Phases (compact layer first: that is where the paper's statements live)
- [x] Formula.lean      <- LF_Formula
- [x] NSet.lean         (support)
- [x] Lemmon.lean       <- LF_Lemmon
- [x] Fitch.lean        <- LF_Fitch
- [x] Delta.lean        <- LF_Delta (Prop 5, Thm 4 forward, Prop 7)
- [x] Direct.lean       <- LF_Direct (positional translation + checks)
- [x] Examples.lean     <- LF_Examples (sec2, ex11, ex12, thm22, ...)
- [x] Conjecture27.lean <- LF_Conjecture27 (C27, C28 false)
- [x] Span.lean, Theorem10.lean <- LF_Span, LF_Theorem10 (Thm 10, Prop 20, all six rejections imageless, checks not necessary)
- [x] Positional.lean <- LF_Positional (soundness: accepted source => fitchWF image)
- [x] Derivation.lean  <- LF_Derivation (Deriv tree, derivOK, Lemma 23 renaming_lemma, Cor 24)
- [x] Unfold.lean      <- LF_Unfold (unfoldD, Prop 18, derivationToFitch; citesDown already in Positional)
- [x] Faithful.lean    <- LF_Faithful (toDerivation_sound)
- [x] WellFormed.lean  <- LF_WellFormed (L2_L3: fitchWF (derivationToFitch d))
- [x] Check.lean, Conjecture26.lean <- LF_Check (L4_derivation), LF_Conjecture (conjecture_26, translation_total, conjecture_26_sequent)
- [x] Semantics.lean    <- LF_Semantics (derivOK_sound, lemmon_semantic_soundness, fitch_semantic_soundness, root-scope witnesses)
- [x] HL exact layer    <- LF_HLW_* (see section below)

## HL exact layer (user approved full port 2026-12-02), in import order; files LemmonFitch/HL/<Name>.lean
- [x] HL/Formula.lean <- LF_HLW_Formula.thy
- [x] HL/HLW.lean (+ HL/ISet.lean) <- LF_HLW.thy
- [x] HL/Canonical.lean <- LF_HLW_Canonical.thy
- [x] HL/Fitch.lean <- LF_HLW_Fitch.thy
- [x] HL/Scope.lean <- LF_HLW_Scope.thy
- [x] HL/Semantics.lean <- LF_HLW_Semantics.thy
- [x] HL/FitchSemantics.lean <- LF_HLW_Fitch_Semantics.thy
- [x] HL/DNF.lean <- LF_HLW_DNF.thy
- [x] HL/CheckerSound.lean <- LF_HLW_Checker_Sound.thy
- [x] HL/Translate.lean <- LF_HLW_Translate.thy
- [x] HL/Unfold.lean <- LF_HLW_Unfold.thy
- [x] HL/Examples.lean <- LF_HLW_Examples.thy
- [x] HL/Delta.lean <- LF_HLW_Delta.thy
- [x] HL/Regression.lean <- LF_HLW_Regression.thy
- [x] HL/Report.lean <- LF_HLW_Report.thy
- [x] HL/TranslationProofs.lean <- LF_HLW_Translation_Proofs.thy
- [x] HL/Renaming.lean <- LF_HLW_Renaming.thy
- [x] HL/Witnesses.lean <- LF_HLW_Witnesses.thy
- [x] HL/Derivation.lean <- LF_HLW_Derivation.thy
- [x] HL/Quantifier_Renaming.lean (as HL/QuantifierRenaming.lean) <- LF_HLW_Quantifier_Renaming.thy
- [x] HL/Derivation_Renaming.lean (as HL/DerivationRenaming.lean) <- LF_HLW_Derivation_Renaming.thy
- [x] HL/Layout.lean <- LF_HLW_Layout.thy
- [x] HL/Fuel.lean <- LF_HLW_Fuel.thy
- [x] HL/Conclusion.lean <- LF_HLW_Conclusion.thy
- [x] HL/Theorem10.lean <- LF_HLW_Theorem10.thy
- [x] HL/Premise_Layout.lean (as HL/PremiseLayout.lean) <- LF_HLW_Premise_Layout.thy
- [x] HL/Nesting.lean <- LF_HLW_Nesting.thy
- [x] HL/Fresh.lean <- LF_HLW_Fresh.thy
- [x] HL/Erasure.lean (+ HL/ErasureDeps.lean, HL/ErasureRules.lean) <- LF_HLW_Erasure.thy
- [x] HL/RuleTransfer.lean <- LF_HLW_Rule_Transfer.thy
- [x] HL/Faithful.lean <- LF_HLW_Faithful.thy
- [x] HL/Construct.lean + ConstructScope.lean + ConstructCorrect.lean <- LF_HLW_Construct.thy
- [x] HL/Theorem4.lean <- LF_HLW_Theorem4.thy

## Beyond the port (Lean first, then mirrored in Isabelle)

- [x] RoundTrip.lean -> LF_Round_Trip.thy (Lean done; Isabelle mirror done)
- [x] Graph.lean -> LF_Graph.thy (Lean done; Isabelle mirror done)
- [x] CitationGraph.lean -> LF_Citation_Graph.thy (Lean done; Isabelle mirror done)
- [x] ScopeTree.lean -> LF_Scope_Tree.thy (Lean done; Isabelle mirror done)

## Written in Isabelle first, then ported

- [x] LF_Closed_Form.thy -> ClosedForm.lean (construction)
- [x] LF_Closed_Form_{Renaming,Scope,Fresh,Source,Numbering,Builders,Lines,Steps,Kept,Size,Correct}.thy -> ClosedForm{Renaming,...,Correct}.lean (proof)
