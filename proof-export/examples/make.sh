#!/bin/sh
# Regenerate sqrt2.pipe and its two certificates, then check them.
#   Lean/Examples/ProofSqrt2.lean, with Lean/Examples/Sqrt2.lean
#   proof-export/examples/ProofSqrt2.thy, with Sqrt2.thy (session Lemmon_Fitch_Examples)
# Needs proof-export/build/export-proofs (built by proof-export/run.sh).
set -e
cd "$(dirname "$0")/../.."
E=proof-export/examples
ISABELLE=${ISABELLE:-isabelle}
T=$(mktemp -d)
trap 'rm -rf "$T"' EXIT
python3 $E/sqrt2.py > $E/sqrt2.pipe
proof-export/build/export-proofs "$T" $E/sqrt2.pipe
cp "$T/lean/ProofSqrt2.lean" Lean/Examples/
cp "$T/isabelle/ProofSqrt2.thy" $E/
(cd Lean && lake build Examples)
"$ISABELLE" build -d . Lemmon_Fitch_Examples
