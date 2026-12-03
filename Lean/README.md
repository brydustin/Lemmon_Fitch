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

`PLAN.md` is the theory-by-theory checklist of the port, and `DIARY.md` is its
log.

## Headline results

| Result | Lean name | File |
|---|---|---|
| Construction theorem (every nonempty paper-correct Lemmon proof translates to a correct Fitch proof with the same conclusion and no new premises) | `hlPaperCorrect_toFitch` | `LemmonFitch/HL/ConstructCorrect.lean` |
| Theorem 4, forward direction | `hl_theorem_4_forward` | `LemmonFitch/HL/Theorem4.lean` |
| Proposition 5, and its containment is proper | `hl_proposition_5`, `hl_proposition_5_proper` | `LemmonFitch/HL/Theorem4.lean` |
| Corollary 6 (the erasure is not injective) | `hl_corollary_6` | `LemmonFitch/HL/Theorem4.lean` |
| Theorem 10 | `hl_theorem_10` | `LemmonFitch/HL/Examples.lean` |
| Conjectures 27 and 28 are false | `hl_conjecture_27_false`, `hl_conjecture_28_false` | `LemmonFitch/HL/Theorem10.lean` |
| Conjecture 26, corrected (Γ ⊢L ψ implies Γ ⊢F ψ) | `conjecture_26_sequent` | `LemmonFitch/Conjecture26.lean` |
| Soundness of both turnstiles | `lemmon_semantic_soundness`, `fitch_semantic_soundness` | `LemmonFitch/Semantics.lean` |
