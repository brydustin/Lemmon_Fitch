#!/bin/sh
# Export every proof in lemmon-checker's eval corpus and regression suite that
# its parser reads, to Lean and to Isabelle, then check both.  Accepted proofs
# get the theorems of README.md; rejected ones, the checker's verdict on each
# line.
# Run from anywhere:  sh proof-export/run.sh
# ISABELLE names the isabelle executable (default: isabelle on the PATH); the
# Isabelle check builds a child session of Lemmon_Fitch.
set -e
cd "$(dirname "$0")/.."
SRC=reference/lemmon-checker-main
B=proof-export/build
OUT=proof-export/out
ISABELLE=${ISABELLE:-isabelle}
mkdir -p "$B/suite-src"

INC="-i$SRC/src -igenerated/haskell -idifferential -iproof-export"
ghc --make -O1 -v0 $INC -outputdir "$B" -o "$B/export-proofs" proof-export/ExportProofs.hs
sed 's/^module Main where$/module Tests (suite, Case(..), Expect(..)) where/' \
    $SRC/test/Tests.hs > "$B/suite-src/Tests.hs"
ghc --make -O1 -v0 $INC -i"$B/suite-src" -outputdir "$B" \
    -o "$B/suite-export" proof-export/SuiteExport.hs

rm -rf "$OUT"
"$B/export-proofs" "$OUT" $SRC/eval/truth/*.pipe $SRC/proof.pipe
"$B/suite-export" "$OUT"

{ echo "session Checked_Proofs = Lemmon_Fitch +"
  echo "  options [document = false, timeout = 900]"
  echo "  theories"
  for f in "$OUT"/isabelle/*.thy; do echo "    $(basename "$f" .thy)"; done
} > "$OUT/isabelle/ROOT"

(cd Lean
 pass=0; fail=0
 for f in ../$OUT/lean/*.lean; do
   if lake env lean "$f" > /dev/null 2>&1; then
     pass=$((pass + 1))
   else
     fail=$((fail + 1)); echo "Lean rejects $(basename "$f")"
   fi
 done
 echo "Lean checks $pass of $((pass + fail)) exported proofs."
 echo "  accepted: $(grep -l '^theorem accepted' ../$OUT/lean/*.lean | wc -l)," \
      "rejected: $(grep -l '^theorem rejected' ../$OUT/lean/*.lean | wc -l)"
 [ "$fail" -eq 0 ])

n=$(ls "$OUT"/isabelle/*.thy | wc -l)
"$ISABELLE" build -d . -d "$OUT/isabelle" Checked_Proofs
echo "Isabelle checks all $n exported proofs."
