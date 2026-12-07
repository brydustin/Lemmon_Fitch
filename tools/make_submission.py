#!/usr/bin/env python3
"""Write the submission bundle for the paper.

Springer's template asks for one .tex file with no \\input, and Editorial
Manager drops directory paths.  This script writes submission/ with
dependency-and-scope.tex (prooflinks.tex, the Lean logo, and the proof displays
inlined; the Isabelle icon at the top level), sn-jnl.cls, isabelle.png, the
compiled PDF, and a zip of these files.  It compiles the bundle and checks that
it has the same text and page count as the PDF built from the sources.

Usage: python3 tools/make_submission.py   (from the repository root)
"""
import pathlib
import re
import shutil
import subprocess
import sys
import zipfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
MAIN = "dependency-and-scope"
OUT = ROOT / "submission"


def read(rel):
    return (ROOT / rel).read_text(encoding="utf-8")


def flatten(src):
    src = src.replace(r"\input{figures/leanlogo}",
                      read("figures/leanlogo.tex").rstrip("\n"))
    src = src.replace(r"\InputIfFileExists{prooflinks}{}{}",
                      read("prooflinks.tex").rstrip("\n"))
    src = re.sub(r"^\\newcommand\{\\proofdisplay\}.*\n", "", src, flags=re.M)
    # \input ends the file with a space token from its last end of line; the
    # empty group keeps that space without merging it with the next one.
    src = re.sub(r"\\proofdisplay\{([^}]*)\}",
                 lambda m: read(f"figures/proofs/{m.group(1)}.tex").rstrip("\n") + " {}",
                 src)
    src = src.replace("{figures/isabelle.png}", "{isabelle.png}")
    _, body = src.split(r"\documentclass", 1)
    src = ("% dependency-and-scope.tex -- Dependency and Scope: On the Translation Between\n"
           "% Lemmon and Fitch Proofs.  Submission version for Studia Logica, written by\n"
           "% tools/make_submission.py from https://github.com/brydustin/Lemmon_Fitch.\n"
           "% Compile with pdflatex, three passes.\n\n\\documentclass" + body)
    code = "\n".join(l for l in src.splitlines() if not l.lstrip().startswith("%"))
    left = re.findall(r"\\input\b|\\include\{|InputIfFileExists|\\proofdisplay|figures/", code)
    if left:
        sys.exit(f"not flattened: {sorted(set(left))}")
    return src


def pdflatex(cwd):
    for _ in range(3):
        subprocess.run(["pdflatex", "-interaction=nonstopmode", f"{MAIN}.tex"],
                       cwd=cwd, stdout=subprocess.DEVNULL, check=False)
    log = (cwd / f"{MAIN}.log").read_text(encoding="latin-1")
    bad = [l for l in log.splitlines()
           if l.startswith("!") or "Overfull" in l or "undefined" in l]
    if bad:
        sys.exit("build problems:\n" + "\n".join(bad[:10]))


def text(pdf):
    return subprocess.run(["pdftotext", str(pdf), "-"], capture_output=True,
                          text=True, check=True).stdout


def pages(pdf):
    info = subprocess.run(["pdfinfo", str(pdf)], capture_output=True,
                          text=True, check=True).stdout
    return int(re.search(r"Pages:\s+(\d+)", info).group(1))


def main():
    if OUT.exists():
        shutil.rmtree(OUT)
    OUT.mkdir()
    (OUT / f"{MAIN}.tex").write_text(flatten(read(f"{MAIN}.tex")), encoding="utf-8")
    shutil.copy(ROOT / "sn-jnl.cls", OUT)
    shutil.copy(ROOT / "figures/isabelle.png", OUT)
    pdflatex(OUT)
    ref = ROOT / f"{MAIN}.pdf"
    new = OUT / f"{MAIN}.pdf"
    if text(new) != text(ref) or pages(new) != pages(ref):
        sys.exit(f"bundle PDF differs from {ref.name}; rebuild the paper first")
    for f in OUT.iterdir():
        if f.suffix not in {".tex", ".cls", ".png", ".pdf"}:
            f.unlink()
    files = [f"{MAIN}.tex", "sn-jnl.cls", "isabelle.png", f"{MAIN}.pdf"]
    with zipfile.ZipFile(OUT / f"{MAIN}-submission.zip", "w",
                         zipfile.ZIP_DEFLATED) as z:
        for name in files:
            z.write(OUT / name, name)
    print(f"{OUT.relative_to(ROOT)}: {', '.join(files)}, {MAIN}-submission.zip "
          f"({pages(new)} pages)")


if __name__ == "__main__":
    main()
