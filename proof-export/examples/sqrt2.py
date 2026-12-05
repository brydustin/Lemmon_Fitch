"""Write sqrt2.pipe: a Lemmon proof, in lemmon-checker's format, that no x and m
with x != 0 satisfy m^2 = 2 x^2, from five facts about the natural numbers.

    python3 proof-export/examples/sqrt2.py > proof-export/examples/sqrt2.pipe

Sxy: y = x^2.  Dxy: y = 2x.  Lxy: x < y.  Zx: x = 0.  The checker has no
function symbols, so arithmetic is written with these relations.  The letter
v is avoided because the checker reads it as "or".  Dependency sets are
computed from the rules."""
phi = lambda t: f"∃m∃u∃n(Smu ∧ S{t}n ∧ Dnu ∧ ¬Z{t})"
L = []   # (formula, rule text, deps)
def line(f, rule, refs=(), kind="union", dis=None):
    n = len(L) + 1
    if kind == "A":
        deps = {n}
    else:
        deps = set()
        for r in refs: deps |= L[r-1][2]
        if kind == "CP":   deps = L[refs[1]-1][2] - {refs[0]}
        if kind == "EE":   deps = L[refs[0]-1][2] | (L[refs[2]-1][2] - {refs[1]})
    L.append((f, rule if kind != "A" else "A", deps)); return n
A = lambda f: line(f, "A", kind="A")
P1 = A("∀x∀y(Sxy ∧ ∃zDzy → ∃wDwx)")
P2 = A("∀x∀y∀z(Dyx ∧ Sxz → ∃u∃n(Syu ∧ Dun ∧ Dnz))")
P3 = A("∀x∀y∀z(Dxz ∧ Dyz → x=y)")
P4 = A("∀x∀y(Dxy ∧ ¬Zy → Lxy ∧ ¬Zx)")
P5 = A(f"∀x({phi('x')} → ∃y({phi('y')} ∧ Lyx)) → ¬∃x{phi('x')}")
h6 = A(phi('q'))
h7 = A("∃u∃n(Spu ∧ Sqn ∧ Dnu ∧ ¬Zq)")
h8 = A("∃n(Spa ∧ Sqn ∧ Dna ∧ ¬Zq)")
h9 = A("Spa ∧ Sqb ∧ Dba ∧ ¬Zq")
a1 = line("Spa ∧ Sqb ∧ Dba", f"{h9} ∧E", [h9])
nzq = line("¬Zq", f"{h9} ∧E", [h9])
a2 = line("Spa ∧ Sqb", f"{a1} ∧E", [a1])
dba = line("Dba", f"{a1} ∧E", [a1])
spa = line("Spa", f"{a2} ∧E", [a2])
sqb = line("Sqb", f"{a2} ∧E", [a2])
# p is even
x = line("∀y(Spy ∧ ∃zDzy → ∃wDwp)", f"{P1} ∀E", [P1])
x = line("Spa ∧ ∃zDza → ∃wDwp", f"{x} ∀E", [x])
y = line("∃zDza", f"{dba} ∃I", [dba])
y = line("Spa ∧ ∃zDza", f"{spa},{y} ∧I", [spa, y])
evp = line("∃wDwp", f"{x},{y} MP", [x, y])
drp = A("Drp")
# a = 4 r^2
x = line("∀y∀z(Dyp ∧ Spz → ∃u∃n(Syu ∧ Dun ∧ Dnz))", f"{P2} ∀E", [P2])
x = line("∀z(Drp ∧ Spz → ∃u∃n(Sru ∧ Dun ∧ Dnz))", f"{x} ∀E", [x])
x = line("Drp ∧ Spa → ∃u∃n(Sru ∧ Dun ∧ Dna)", f"{x} ∀E", [x])
y = line("Drp ∧ Spa", f"{drp},{spa} ∧I", [drp, spa])
ex_c = line("∃u∃n(Sru ∧ Dun ∧ Dna)", f"{x},{y} MP", [x, y])
hc = A("∃n(Src ∧ Dcn ∧ Dna)")
hd = A("Src ∧ Dcd ∧ Dda")
b1 = line("Src ∧ Dcd", f"{hd} ∧E", [hd])
dda = line("Dda", f"{hd} ∧E", [hd])
src = line("Src", f"{b1} ∧E", [b1])
dcd = line("Dcd", f"{b1} ∧E", [b1])
# b = d, so q^2 = 2 r^2
x = line("∀y∀z(Ddz ∧ Dyz → d=y)", f"{P3} ∀E", [P3])
x = line("∀z(Ddz ∧ Dbz → d=b)", f"{x} ∀E", [x])
x = line("Dda ∧ Dba → d=b", f"{x} ∀E", [x])
y = line("Dda ∧ Dba", f"{dda},{dba} ∧I", [dda, dba])
db = line("d=b", f"{x},{y} MP", [x, y])
dcb = line("Dcb", f"{dcd},{db} =E", [dcd, db])
# q is even
x = line("∀y(Sqy ∧ ∃zDzy → ∃wDwq)", f"{P1} ∀E", [P1])
x = line("Sqb ∧ ∃zDzb → ∃wDwq", f"{x} ∀E", [x])
y = line("∃zDzb", f"{dcb} ∃I", [dcb])
y = line("Sqb ∧ ∃zDzb", f"{sqb},{y} ∧I", [sqb, y])
evq = line("∃wDwq", f"{x},{y} MP", [x, y])
dsq = A("Dsq")
# s < q and s is not 0
x = line("∀y(Dsy ∧ ¬Zy → Lsy ∧ ¬Zs)", f"{P4} ∀E", [P4])
x = line("Dsq ∧ ¬Zq → Lsq ∧ ¬Zs", f"{x} ∀E", [x])
y = line("Dsq ∧ ¬Zq", f"{dsq},{nzq} ∧I", [dsq, nzq])
y = line("Lsq ∧ ¬Zs", f"{x},{y} MP", [x, y])
lsq = line("Lsq", f"{y} ∧E", [y])
nzs = line("¬Zs", f"{y} ∧E", [y])
# b = 4 s^2
x = line("∀y∀z(Dyq ∧ Sqz → ∃u∃n(Syu ∧ Dun ∧ Dnz))", f"{P2} ∀E", [P2])
x = line("∀z(Dsq ∧ Sqz → ∃u∃n(Ssu ∧ Dun ∧ Dnz))", f"{x} ∀E", [x])
x = line("Dsq ∧ Sqb → ∃u∃n(Ssu ∧ Dun ∧ Dnb)", f"{x} ∀E", [x])
y = line("Dsq ∧ Sqb", f"{dsq},{sqb} ∧I", [dsq, sqb])
ex_e = line("∃u∃n(Ssu ∧ Dun ∧ Dnb)", f"{x},{y} MP", [x, y])
he = A("∃n(Sse ∧ Den ∧ Dnb)")
hf = A("Sse ∧ Def ∧ Dfb")
c1 = line("Sse ∧ Def", f"{hf} ∧E", [hf])
dfb = line("Dfb", f"{hf} ∧E", [hf])
sse = line("Sse", f"{c1} ∧E", [c1])
dEf = line("Def", f"{c1} ∧E", [c1])
# f = c, so r^2 = 2 s^2
x = line("∀y∀z(Dfz ∧ Dyz → f=y)", f"{P3} ∀E", [P3])
x = line("∀z(Dfz ∧ Dcz → f=c)", f"{x} ∀E", [x])
x = line("Dfb ∧ Dcb → f=c", f"{x} ∀E", [x])
y = line("Dfb ∧ Dcb", f"{dfb},{dcb} ∧I", [dfb, dcb])
fc = line("f=c", f"{x},{y} MP", [x, y])
dec = line("Dec", f"{dEf},{fc} =E", [dEf, fc])
# phi(s), a smaller solution
x = line("Src ∧ Sse", f"{src},{sse} ∧I", [src, sse])
x = line("Src ∧ Sse ∧ Dec", f"{x},{dec} ∧I", [x, dec])
x = line("Src ∧ Sse ∧ Dec ∧ ¬Zs", f"{x},{nzs} ∧I", [x, nzs])
x = line("∃n(Src ∧ Ssn ∧ Dnc ∧ ¬Zs)", f"{x} ∃I", [x])
x = line("∃u∃n(Sru ∧ Ssn ∧ Dnu ∧ ¬Zs)", f"{x} ∃I", [x])
x = line(phi('s'), f"{x} ∃I", [x])
x = line(f"{phi('s')} ∧ Lsq", f"{x},{lsq} ∧I", [x, lsq])
G = f"∃y({phi('y')} ∧ Lyq)"
c = line(G, f"{x} ∃I", [x])
# discharge the witnesses f, e, s, d, c, r, b, a, p
for ex, h in [(he, hf), (ex_e, he), (evq, dsq), (hc, hd), (ex_c, hc),
              (evp, drp), (h8, h9), (h7, h8), (h6, h7)]:
    c = line(G, f"{ex},{h},{c} ∃E", [ex, h, c], kind="EE")
c = line(f"{phi('q')} → {G}", f"{h6},{c} CP", [h6, c], kind="CP")
c = line(f"∀x({phi('x')} → ∃y({phi('y')} ∧ Lyx))", f"{c} ∀I", [c])
line(f"¬∃x{phi('x')}", f"{P5},{c} MP", [P5, c])
for i, (f_, r, d) in enumerate(L, 1):
    print(f"{','.join(map(str, sorted(d)))}|{i}|{f_}|{r}")
