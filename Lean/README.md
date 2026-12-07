# Dependency and Scope, in Lean 4

**This folder is the Lean 4 port.** Everything outside `Lean/` is the original
Isabelle/HOL development; this folder is self-contained and shares no files
with it.

The port restates and reproves the Isabelle results in Lean 4 (v4.35.0, core
library only, no Mathlib). It contains no `sorry` and no `native_decide`:
Isabelle's `by eval` checks become `decide +kernel`, checked by the kernel.

## Building

```
cd Lean
lake build
```

## Layout

| Lean | Isabelle counterpart |
|---|---|
| `LemmonFitch/*.lean` (compact layer) | `LF_*.thy` |
| `LemmonFitch/HL/*.lean` (exact `HL_` layer) | `LF_HLW_*.thy` |
| `LemmonFitch.lean` (imports everything) | `Lemmon_Fitch.thy` |

`LemmonFitch/ConstructionExamples.lean` states what the checked translation
returns on the examples that `../dependency-and-scope.tex` displays. Five files were written in
Lean first and then mirrored in Isabelle: `RoundTrip.lean` (the two maps
together), `Graph.lean` (graphs and unfolding), `CitationGraph.lean` (the
citation graph of a Lemmon proof), `ScopeTree.lean` (the scope tree of a
Fitch proof), and `ConstructionExamples.lean` (`LF_Construction_Examples.thy`).
`scripts/ReportFigures.lean` prints those displays from the Lean definitions
into `../figures/proofs/`; run it from this folder with
`lake env lean scripts/ReportFigures.lean`.

`PLAN.md` is the theory-by-theory checklist of the port, and `DIARY.md` is its
log.

## Headline results

| Result | Lean name | File |
|---|---|---|
| Construction theorem (every nonempty paper-correct Lemmon proof translates to a correct Fitch proof with the same conclusion and no new premises) | `hlPaperCorrect_toFitch` | `LemmonFitch/HL/ConstructCorrect.lean` |
| Theorem 4, forward direction | `hl_theorem_4_forward` | `LemmonFitch/HL/Theorem4.lean` |
| Proposition 5, and its containment is proper | `hl_proposition_5`, `hl_proposition_5_proper` | `LemmonFitch/HL/Theorem4.lean` |
| Corollary 6 (the erasure is not injective) | `hl_corollary_6` | `LemmonFitch/HL/Theorem4.lean` |
| Theorem 10 | `hl_theorem_10` | `LemmonFitch/HL/Theorem10.lean` |
| Conjectures 27 and 28 are false | `hl_conjecture_27_false`, `hl_conjecture_28_false` | `LemmonFitch/HL/Theorem10.lean` |
| Conjecture 26, corrected (Γ ⊢L ψ implies Γ ⊢F ψ) | `conjecture_26_sequent` | `LemmonFitch/Conjecture26.lean` |
| Soundness of both turnstiles | `lemmon_semantic_soundness`, `fitch_semantic_soundness` | `LemmonFitch/Semantics.lean` |
| δ and the checked translation T are mutually inverse between the correct, fully discharged Fitch proofs and the Lemmon proofs T translates by the direct route | `checked_direct_iff` | `LemmonFitch/RoundTrip.lean` |
| T δ T = T, while δ T δ = δ fails | `checked_delta_checked`, `delta_checked_delta_fails` | `LemmonFitch/RoundTrip.lean` |
| T δ and δ T are retractions | `normalise_retraction`, `erase_translate_retraction` | `LemmonFitch/RoundTrip.lean` |
| The preimage translation T⁺ satisfies both laws | `preimage_delta_preimage`, `delta_preimage_delta` | `LemmonFitch/RoundTrip.lean` |
| The derivation is the unfolding of the corrected citation graph | `toDerivation_unfolds` | `LemmonFitch/CitationGraph.lean` |
| Proposition 18 (citation graph is a DAG; every line stays available) | `citationGraph_dag`, `lemmon_line_available` | `LemmonFitch/CitationGraph.lean` |
| Proposition 20, corrected (and the literal statement fails) | `proposition_20_graph`, `proposition_20_literal_fails` | `LemmonFitch/ScopeTree.lean` |
| Unfolding a tree, sharing, exponential growth | `Graph.tree_unfold_perm`, `Graph.shared_not_nodup`, `Graph.ladder_unfold_size` | `LemmonFitch/Graph.lean` |
| Crossing discharges have no image; correct Lemmon proofs with 2n+5 lines whose checked translation has 2^(n+1)+3 lines | `crossing_no_image`, `doubling_translation_size` | `LemmonFitch/UnfoldingCost.lean` |
| A positional image passes every test of the direct translation but the two on undischarged assumptions; with those assumptions first, the direct translation is complete for positional images | `image_passes_box_tests`, `direct_complete`, `positional_image_iff_direct` | `LemmonFitch/PositionalComplete.lean` |
| Under general subproofs: a correct Lemmon proof with a correct direct translation has no positional image; the proof of Theorem 22 has one, but none in the strict form | `sharedInstance_direct`, `sharedInstance_no_general_image`, `thm22_general_image`, `thm22_no_strict_image` | `LemmonFitch/GeneralSubproof.lean` |
| Every correct Lemmon proof with n lines has a correct Fitch translation with at most 17(n+1)² lines, the same conclusion, and as premises the assumptions its conclusion depends on, which keeps each source line by its own line and changes only the lines a rule cites | `closedFormTranslation_correct`, `keepsLines_inj` | `LemmonFitch/ClosedFormCorrect.lean` |
