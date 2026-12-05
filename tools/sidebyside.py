#!/usr/bin/env python3
"""Write the Isabelle and Lean text of one declaration, for a side-by-side
listing in the paper.

    python3 tools/sidebyside.py NAME

writes figures/listings/NAME-isabelle.tex and figures/listings/NAME-lean.tex.
Each holds the declaration from its keyword to the next blank line, with
Isabelle symbols written as Unicode.
"""
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
OUT = os.path.join(ROOT, "figures", "listings")

SYMBOLS = {
    "in": "∈", "notin": "∉", "nexists": "∄", "noteq": "≠", "le": "≤", "ge": "≥", "and": "∧",
    "or": "∨", "not": "¬", "exists": "∃", "forall": "∀", "longrightarrow": "⟶",
    "Longrightarrow": "⟹", "Rightarrow": "⇒", "rightarrow": "→", "lambda": "λ",
    "open": "‹", "close": "›", "langle": "⟨", "rangle": "⟩",
    "lbrakk": "⟦", "rbrakk": "⟧", "times": "×", "union": "∪", "inter": "∩",
}


def block(path, pattern):
    lines = open(path, encoding="utf-8").read().split("\n")
    starts = [i for i, l in enumerate(lines) if re.match(pattern, l)]
    if len(starts) != 1:
        sys.exit(f"{path}: {len(starts)} declarations match {pattern}")
    i = starts[0]
    j = i
    while j < len(lines) and lines[j].strip():
        j += 1
    return "\n".join(lines[i:j]) + "\n"


def find(ext, pattern):
    hits = []
    for d, _, files in os.walk(ROOT):
        if "/." in d or "/.lake" in d:
            continue
        for f in files:
            if f.endswith(ext):
                p = os.path.join(d, f)
                if any(re.match(pattern, l) for l in open(p, encoding="utf-8")):
                    hits.append(p)
    if len(hits) != 1:
        sys.exit(f"{len(hits)} {ext} files declare the name: {hits}")
    return hits[0]


def main():
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    name = sys.argv[1]
    isa_pat = rf"^(?:lemma|theorem|corollary|proposition)\s+{re.escape(name)}\b"
    lean_pat = rf"^(?:@\[[^\]]*\]\s*)?theorem\s+{re.escape(name)}\b"
    isa_file = find(".thy", isa_pat)
    lean_file = find(".lean", lean_pat)
    isa = block(isa_file, isa_pat)
    isa = re.sub(r"\\<(\w+)>", lambda m: SYMBOLS.get(m.group(1), m.group(0)), isa)
    left = re.findall(r"\\<\w+>", isa)
    if left:
        sys.exit(f"no Unicode for {sorted(set(left))}")
    lean = block(lean_file, lean_pat)
    os.makedirs(OUT, exist_ok=True)
    for kind, text, src in (("isabelle", isa, isa_file), ("lean", lean, lean_file)):
        out = os.path.join(OUT, f"{name}-{kind}.tex")
        with open(out, "w", encoding="utf-8") as h:
            h.write(text)
        width = max(len(l) for l in text.split("\n"))
        print(f"{os.path.relpath(out, ROOT)}: {text.count(chr(10))} lines, "
              f"widest {width}, from {os.path.relpath(src, ROOT)}")


if __name__ == "__main__":
    main()
