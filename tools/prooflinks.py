#!/usr/bin/env python3
"""Write prooflinks.tex: for each formal name the paper cites, the GitHub URL
of the line that declares it in Isabelle and in Lean.

    python3 tools/prooflinks.py REV            # REV: a commit or tag on GitHub
    python3 tools/prooflinks.py REV --check    # report only, write nothing

Keys are Isabelle names.  A key "Theory:name" picks the declaration in one
theory when the name is declared in several.  The Lean name is the Isabelle
name, or the camel-case form for definitions of concrete proofs, or an entry
of LEAN_NAME below.
"""
import os
import re
import sys
from collections import defaultdict

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PAPER = os.path.join(ROOT, "dependency-and-scope.tex")
OUT = os.path.join(ROOT, "prooflinks.tex")
REPO = "https://github.com/brydustin/Lemmon_Fitch/blob"
EXAMPLES = "proof-export/examples"     # the theories of session Lemmon_Fitch_Examples

# Isabelle names whose Lean name differs other than by camel case.
LEAN_NAME = {
    "renaming": "renaming_lemma",
    "hlReferencedConstants_envImage": "hlReferencedConstants_image",
    "fm": "Fm", "pline": "PLine", "just": "Just",
    "fitch_item": "FItem", "hl_line": "HlLine", "hl_fitch_item": "HlFItem",
    "hl_justification": "HlJust", "hl_formula": "HlFormula",
    "isPath": "IsPath", "isCycle": "IsCycle", "isDAG": "IsDAG",
    "isRootedTree": "IsRootedTree", "visible": "Visible",
    "graphUnfold": "LF.Graph.unfold", "hlSourceAssumptions": "hlSourceAsm",
    "lemmon_proof": "LemmonProof", "fitch_proof": "FitchProof",
}

# Isabelle declarations whose name is a symbol.
ISA_SYMBOL = {r"definition \<delta> ::": "delta"}

ISA_KINDS = (r"lemma|theorem|corollary|proposition|definition|abbreviation|fun|"
             r"function|primrec|datatype|type_synonym|inductive|record|"
             r"lemmas")
ISA_DECL = re.compile(r"^\s*(?:" + ISA_KINDS + r")\s+(?:\([^)]*\)\s*)?(?:'[a-z]+\s+)?"
                      r"([A-Za-z][A-Za-z0-9_']*)")
ISA_CONSTR = re.compile(r"^\s*(?:=|\|)\s*([A-Z][A-Za-z0-9_']*)")

LEAN_DECL = re.compile(r"^\s*(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|"
                       r"noncomputable|partial|unsafe|nonrec)\s+)*"
                       r"(?:theorem|lemma|def|abbrev|inductive|structure|"
                       r"instance|opaque|class)\s+([^\s:(\[{]+)")
LEAN_CONSTR = re.compile(r"^\s*\|\s*([a-zA-Z_][A-Za-z0-9_']*)")


def isabelle_decls():
    decls = defaultdict(list)          # name -> [(theory, line)]
    files = [f for f in sorted(os.listdir(ROOT)) if f.endswith(".thy")]
    files += [f"{EXAMPLES}/{f}" for f in sorted(os.listdir(os.path.join(ROOT, EXAMPLES)))
              if f.endswith(".thy")]
    for f in files:
        thy = f[:-4]
        in_datatype = False
        with open(os.path.join(ROOT, f), encoding="utf-8") as h:
            for n, line in enumerate(h, 1):
                for pat, key in ISA_SYMBOL.items():
                    if line.startswith(pat):
                        decls[key].append((thy, n))
                m = ISA_DECL.match(line)
                if m:
                    decls[m.group(1)].append((thy, n))
                    in_datatype = line.lstrip().startswith("datatype")
                    rest = line.split("=", 1)
                    if in_datatype and len(rest) == 2:
                        c = re.match(r"\s*([A-Z][A-Za-z0-9_']*)", rest[1])
                        if c:
                            decls[c.group(1)].append((thy, n))
                    continue
                if in_datatype:
                    c = ISA_CONSTR.match(line)
                    if c:
                        decls[c.group(1)].append((thy, n))
                    elif line.strip() == "" or not line.startswith(" "):
                        in_datatype = False
    return decls


def lean_decls():
    decls = defaultdict(list)          # short name -> [(path, line, full)]
    base = os.path.join(ROOT, "Lean")
    for d, _, files in [w for lib in ("LemmonFitch", "Examples")
                        for w in os.walk(os.path.join(base, lib))]:
        for f in sorted(files):
            if not f.endswith(".lean"):
                continue
            path = os.path.relpath(os.path.join(d, f), ROOT)
            ns = []
            owner = None
            with open(os.path.join(ROOT, path), encoding="utf-8") as h:
                for n, line in enumerate(h, 1):
                    s = line.strip()
                    if s.startswith("namespace "):
                        ns.append(s.split()[1])
                        continue
                    if s.startswith("end ") and ns and s.split()[1] == ns[-1]:
                        ns.pop()
                        continue
                    m = LEAN_DECL.match(line)
                    if m:
                        full = ".".join(ns + [m.group(1)])
                        short = m.group(1).split(".")[-1]
                        decls[short].append((path, n, full))
                        decls[full].append((path, n, full))
                        owner = full if re.match(r"\s*(?:\w+\s+)*inductive",
                                                 line) else None
                        continue
                    if owner:
                        c = LEAN_CONSTR.match(line)
                        if c:
                            decls[owner + "." + c.group(1)].append(
                                (path, n, owner + "." + c.group(1)))
                        elif s and not s.startswith("|") and not s.startswith("--"):
                            owner = None
    return decls


def camel(name):
    head, *rest = name.split("_")
    return head + "".join(p[:1].upper() + p[1:] for p in rest)


def paper_names():
    text = open(PAPER, encoding="utf-8").read()
    names = set()
    for cmd in ("isa", "lean", "formal", "fn"):
        for m in re.finditer(r"\\" + cmd + r"(?:\[([^\]]*)\])?\{((?:[^{}]|\{\})*)\}", text):
            raw = m.group(2).replace(r"\ubrk{}", "_").replace(r"\brk{}", "")
            raw = raw.replace(r"\_", "_").replace(r"\ubrk", "_")
            for part in raw.split(","):
                part = part.strip()
                if re.fullmatch(r"[A-Za-z][A-Za-z0-9_'.]*", part):
                    names.add((m.group(1) + ":" if m.group(1) else "") + part)
    return names


def main():
    rev = sys.argv[1] if len(sys.argv) > 1 else None
    check = "--check" in sys.argv
    if rev is None or rev.startswith("--"):
        sys.exit(__doc__)
    isa = isabelle_decls()
    lean = lean_decls()
    out = []
    report = defaultdict(list)
    for key in sorted(paper_names()):
        thy, _, name = key.rpartition(":")
        hits = [h for h in isa.get(name, []) if not thy or h[0] == thy]
        if len(hits) == 1:
            t, n = hits[0]
            out.append((key, "isaurl", f"{REPO}/{rev}/{t}.thy#L{n}"))
            out.append((key, "isafile", t))
            disp = re.sub(r"(?<=[a-z])(?=[A-Z])", r"\\brk{}", name)
            out.append((key, "pldisp", disp.replace("_", r"\ubrk{}")))
        elif hits:
            report["several Isabelle declarations"].append(
                f"{key}: " + ", ".join(f"{t}:{n}" for t, n in hits))
        else:
            report["no Isabelle declaration"].append(key)
        lname = LEAN_NAME.get(key, LEAN_NAME.get(name))
        cands = [lname] if lname else [name, camel(name)]
        lhits = []
        for c in cands:
            lhits = lean.get(c, [])
            if lhits:
                break
        lhits = sorted(set(lhits))
        if len(lhits) == 1:
            p, n, _ = lhits[0]
            out.append((key, "leanurl", f"{REPO}/{rev}/{p}#L{n}"))
        elif lhits:
            report["several Lean declarations"].append(
                f"{key}: " + ", ".join(f"{p}:{n}" for p, n, _ in lhits))
        else:
            report["no Lean declaration"].append(key)
    for k, v in report.items():
        print(f"{k} ({len(v)}):")
        for x in v:
            print("   ", x)
    if check:
        return
    with open(OUT, "w", encoding="utf-8") as h:
        h.write(f"% Generated by tools/prooflinks.py {rev}; do not edit.\n")
        for key, kind, val in out:
            if kind == "isafile":
                val = val.replace("_", r"\_")
            elif kind != "pldisp":
                val = val.replace("#", r"\#")
            h.write(f"\\expandafter\\gdef\\csname {kind}@{key}\\endcsname{{{val}}}\n")
    print(f"wrote {len(out)} entries to {OUT}")


if __name__ == "__main__":
    main()
