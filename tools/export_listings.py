#!/usr/bin/env python3
"""Write the listings of Section "Certificates for the checker's proofs".

    python3 tools/export_listings.py

runs proof-export/build/export-proofs (built by proof-export/run.sh) on
lemmon-checker's proof.pipe, which it accepts, and on eval/truth/011.pipe,
which it rejects, and writes figures/listings/export-*.tex. The listings are
the exporter's output with comments, docstrings, and text blocks removed and
Isabelle symbols written as Unicode.
"""
import os
import re
import subprocess
import sys
import tempfile

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from sidebyside import SYMBOLS  # noqa: E402

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT = os.path.join(ROOT, "figures", "listings")
EXE = os.path.join(ROOT, "proof-export", "build", "export-proofs")
SRC = "reference/lemmon-checker-main"


def lean(text):
    text = re.sub(r"/-.*?-/\n", "", text, flags=re.S)
    lines = [re.sub(r"\s+-- .*$", "", l) for l in text.split("\n")]
    return tidy(l for l in lines if not l.lstrip().startswith("--"))


def isabelle(text):
    text = re.sub(r"\(\*.*?\*\)\n", "", text, flags=re.S)
    text = drop_text_blocks(text)
    text = re.sub(r"\\<(\w+)>", lambda m: SYMBOLS.get(m.group(1), m.group(0)), text)
    left = re.findall(r"\\<\w+>", text)
    if left:
        sys.exit(f"no Unicode for {sorted(set(left))}")
    return tidy(text.split("\n"))


def drop_text_blocks(text):
    """Remove each text \\<open>...\\<close> block, whose cartouches may nest."""
    out, i = [], 0
    while (j := text.find("text \\<open>", i)) >= 0:
        out.append(text[i:j])
        k, depth = j + len("text "), 0
        while True:
            if text.startswith("\\<open>", k):
                depth, k = depth + 1, k + len("\\<open>")
            elif text.startswith("\\<close>", k):
                depth, k = depth - 1, k + len("\\<close>")
                if depth == 0:
                    break
            else:
                k += 1
        i = k + 1 if text[k:k + 1] == "\n" else k
    return "".join(out) + text[i:]


def tidy(lines):
    out = []
    for l in lines:
        if l.strip() or (out and out[-1].strip()):
            out.append(l.rstrip())
    while out and not out[-1].strip():
        out.pop()
    return "\n".join(out) + "\n"


def between(text, start, end):
    i = text.index(start)
    return text[i:text.index(end, i)].rstrip() + "\n"


def write(name, text):
    with open(os.path.join(OUT, f"export-{name}.tex"), "w", encoding="utf-8") as h:
        h.write(text)
    width = max(len(l) for l in text.split("\n"))
    print(f"figures/listings/export-{name}.tex: {text.count(chr(10))} lines, widest {width}")


def main():
    with tempfile.TemporaryDirectory() as d:
        run = subprocess.run([EXE, d, f"{SRC}/proof.pipe", f"{SRC}/eval/truth/011.pipe"],
                             cwd=ROOT, capture_output=True, text=True, check=True)
        print(run.stdout, end="")
        read = lambda p: open(os.path.join(d, p), encoding="utf-8").read()
        acc_lean = lean(read("lean/ProofProof.lean"))
        acc_isa = isabelle(read("isabelle/ProofProof.thy"))
        rej_lean = lean(read("lean/Proof011.lean"))
        rej_isa = isabelle(read("isabelle/Proof011.thy"))
    os.makedirs(OUT, exist_ok=True)
    write("input", "".join(l.strip() + "\n" for l in
                           open(os.path.join(ROOT, SRC, "proof.pipe"), encoding="utf-8")
                           if l.strip()))
    write("rejected-input", open(os.path.join(ROOT, SRC, "eval/truth/011.pipe"),
                                 encoding="utf-8").read().strip() + "\n")
    write("lean", acc_lean)
    write("isabelle", acc_isa)
    write("rejected-lean", between(rej_lean, "theorem verdicts", "end LF"))
    write("rejected-isabelle", between(rej_isa, "theorem verdicts", "\nend"))


if __name__ == "__main__":
    main()
