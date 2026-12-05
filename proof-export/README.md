# Proof export: lemmon-checker proofs as Lean and Isabelle theorems

For each proof that lemmon-checker's parser reads, `export-proofs` writes a
Lean file and an Isabelle theory. Both state the proof as `source` and prove
the same theorems, with the same names. If the checker accepts the proof:

- `accepted`: the checker's rules, run on every line, accept the proof
  (`hlCorrect`).
- `open_premises`: the premises the last line depends on.
- `sound`: the conclusion follows from those premises in every standard
  interpretation. This is `hlCorrect_sound` applied to `accepted`.
- `paperCorrect` and `fitch`: the proof meets the paper's conditions on
  dependency sets and line order (`hlPaperCorrect`), so the checked
  translation gives a correct Fitch proof with the same conclusion
  (`hlPaperCorrect_toFitch`). The checker does not impose these conditions,
  so the two theorems are stated only when they hold. The exporter asks the
  Isabelle-generated kernel, and the file proves them again. Otherwise the
  file says why they are absent.

If the checker rejects the proof:

- `verdicts`: the formal rules, run on each line, reach the checker's
  verdict on every one (`hlLineOK`).
- `rejected`: so the formal rules reject the proof too.

Lean proves the facts about the concrete proof with `decide +kernel`, so its
kernel does the computation. Isabelle proves them `by eval`, which runs code
generated from the definitions, so it also trusts Isabelle's code generator.

The proof is read by lemmon-checker's own parser and checked by its own
checker, compiled from `reference/lemmon-checker-main` unmodified. The Lean
file has each source row beside its line; the Isabelle theory lists the rows
in a text block.

## Running it

    sh proof-export/run.sh

builds the two programs and exports every proof of the checker's eval corpus
(`eval/truth/*.pipe`, `proof.pipe`) and of its regression suite
(`test/Tests.hs`) into `proof-export/out/lean/` and `proof-export/out/isabelle/`. It then checks each Lean file with Lean, and
builds the Isabelle theories as the session `Checked_Proofs`, a child of
`Lemmon_Fitch`. Set `ISABELLE` to the `isabelle` executable of Isabelle2025-2
if it is not the one on the PATH; the first run builds the `Lemmon_Fitch` heap
(about five minutes). It needs `ghc` with `aeson` and `split`, as
`differential/` does.

On 2026-12-04 the parser read 15 of the 17 corpus proofs and 75 of the 80
suite cases. The checker accepted 42 of these 90 proofs (13 from the corpus),
and all 42 were `hlPaperCorrect`. It rejected 48 (2 from the corpus). Lean and
Isabelle checked all 90 files, so on every line of every proof the formal rules
reach the checker's verdict. The Isabelle session took about 75 seconds, and
the whole run under three minutes. The accepted suite proofs use all
twenty-one rules. Changing one discharge in an accepted proof makes both systems
reject `accepted`, and changing one line's verdict makes both reject
`verdicts`.

The two corpus proofs the parser cannot read are `013` and `015`, whose
transcriptions cite two lines for DN, a rule that takes one. The photographs
say DN too. In each, MT is the rule that fits (`013` line 8 from lines 6 and
7, `015` line 14 from lines 12 and 13). With that change the checker accepts
`015`; `013` also needs line 3 to cite its MP lines conditional first
(`2,1 MP`).

To export your own proofs (`--lean` writes only the Lean files, `--isabelle`
only the Isabelle theories, and with neither it writes both):

    proof-export/build/export-proofs [--lean] [--isabelle] OUTDIR my-proof.pipe ...
    cd Lean && lake env lean OUTDIR/lean/ProofMyproof.lean

and for Isabelle, put a `ROOT` like the one `run.sh` writes in
`OUTDIR/isabelle` and run `isabelle build -d . -d OUTDIR/isabelle Checked_Proofs`.

## From a certificate to a theorem: the square root of two

`examples/sqrt2.pipe` is an 87-line Lemmon proof, written by `examples/sqrt2.py`,
that no x ≠ 0 and m satisfy m² = 2x², from five facts about the natural numbers
written with relations (the checker has no function symbols). Its certificates
are `Lean/Examples/ProofSqrt2.lean` and `examples/ProofSqrt2.thy`.
`Lean/Examples/Sqrt2.lean` and `examples/Sqrt2.thy` interpret the premises in
the natural numbers, prove them true there, and apply `sound`, which gives

    theorem sqrt_two_irrational : ¬ ∃ x m : Nat, x ≠ 0 ∧ m * m = 2 * (x * x)

in both systems. The Lean files are the library `Examples` of `Lean/`; the
Isabelle theories are the session `Lemmon_Fitch_Examples`, a child of
`Lemmon_Fitch`. `sh proof-export/examples/make.sh` writes the proof and both
certificates again and checks them.

## In lemmon-checker

    sh proof-export/patch.sh

writes `proof-export/lemmon-checker.patch`, which adds this exporter to
lemmon-checker as the executable `export-proofs` (`stack exec export-proofs --
OUTDIR proof.pipe ...`). It puts the modules below, `differential/Adapter.hs`,
and the generated `LemmonFitch.hs` and `Str_Literal.hs` in a new directory
`export/` with a short README, and adds one stanza to `lemmon-checker.cabal`;
no existing file of the checker changes otherwise. The script checks that the
patch applies to `reference/lemmon-checker-main`, that Cabal parses the patched
`lemmon-checker.cabal`, that the patched tree compiles with ghc (stack itself
is not run), and that its program
writes the same files as ours. Rerun it after changing the exporter.

## Files

- `Export.hs`: parses, checks, decides `hlPaperCorrect`, and writes both files.
- `LeanExport.hs`, `IsabelleExport.hs`: the two printers, from `ProofTypes`
  to the types of `Lean/LemmonFitch/HL/` and of `LF_HLW*.thy`.
- `Source.hs`: the source rows and the open premises, which both printers state.
- `ExportProofs.hs`: the program for `.pipe` files.
- `SuiteExport.hs`: the program for the regression suite. `run.sh` compiles a
  copy of `Tests.hs` renamed to the module `Tests`.
- `patch.sh`, `lemmon-checker.patch`: the exporter as a change to lemmon-checker.
- `../tools/export_listings.py`: listings of the exporter's output, used by the
  long version of the paper (commit `12fad6e`).

## What the theorems rest on

`hlCorrect` is the formal reproduction of the checker's rules
(`LF_HLW.thy`, and its port `Lean/LemmonFitch/HL/HLW.lean`). The Isabelle
version is compared with the checker line by line in `differential/`. So
`accepted` says that the formal copy of the rules accepts the proof, and
`sound` and `fitch` are theorems about that copy.

## Reading the Lean

A good order: one file in `out/lean/`, then `hlLineOK` and `hlCorrect` in
`Lean/LemmonFitch/HL/HLW.lean` (the counterparts of `checkLine` and
`proofValid`), then `hlCorrect_sound` in `Lean/LemmonFitch/HL/CheckerSound.lean`.
The Isabelle theory in `out/isabelle/` with the same name states the same
theorems, so the two can be read side by side.
