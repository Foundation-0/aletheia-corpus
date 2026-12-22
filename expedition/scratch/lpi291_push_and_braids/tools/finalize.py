import hashlib, json, os, subprocess, sys
ROOT="[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi291_push_and_braids/math0-pr-studies/studies/"
PY=sys.executable
MODES=[["-I","-B"],["-I","-O","-B"],["-I","-B","-W","error"]]
STUDIES={
 "odd-girth-uniform-bound-and-cut-redundancy":dict(
  title="Uniform odd-girth bound 1152/577 and cut-row redundancy",
  verifiers=["verify_odd_girth_exact.py","data/five_colour_certificate_check.py"],
  blurb="""For odd girth at least `2k+1`, `D_2(G) <= (1152/577) N^2 / k^2`, improving the constant `2e` of the classical peeling argument (via `2`) to `1152/577`. The study also shows that ball rows are redundant in a parity-closed cut system, checks a five-colour certificate at `1/121`, gives a Clebsch `3/64` witness that blocks `1/22` and `2/47` in a six-point LP, and reports sparse-half tests on circulants and generalized Petersen graphs.

Scope: N1 for the uniform bound (checked against the sources listed in `REPORT.md`; not a priority claim). All numerical statements are exact (integers and fractions). The general inequalities are proved in `REPORT.md` in ordinary mathematics; the scripts check arithmetic, finite enumerations and the displayed LP witnesses. The four-colour optimum of the original cut list is not verified. Requires Python 3.10+ and `gcc` (for `check_sym.c`).""",
  layout="""- `REPORT.md`: statements, proofs, scope.
- `verify_odd_girth_exact.py`: exact checks (uniform-bound LPs for `k = 3..20`, ball rows, cut floors, 1,031 six-point orbits, Clebsch model, half sample, padded LP); compiles and runs `check_sym.c`.
- `check_sym.c`: exhaustive sparsest-half check on circulants and generalized Petersen graphs with odd girth at least 7 (246 graphs, 75 tight).
- `data/five_colour_odd_girth_11_certificate.json`: the minimal certificate for the five-colour bound `1/121` at odd girth 11.
- `data/five_colour_certificate_check.py`: standalone exact checker for that certificate (also run by the main verifier).""",
  commands="""cd studies/odd-girth-uniform-bound-and-cut-redundancy
python3 -I -B verify_odd_girth_exact.py
python3 -I -O -B verify_odd_girth_exact.py
python3 -I -B -W error verify_odd_girth_exact.py
python3 -I -B data/five_colour_certificate_check.py"""),
 "weighted-spectral-turan-rank3":dict(
  title="Weighted rank-3 spectral Turan counterexamples",
  verifiers=["verify_weighted_spectral_exact.py","verify_sturm_11vertex_independent.py"],
  blurb="""Exact integer witnesses in `Z^3` that the sum of squares of the three largest positive eigenvalues of a nonnegative weighted adjacency matrix can exceed `(1 - 1/omega)` times its squared Frobenius norm: `omega = 3` at 9 vertices (`21153253411616/31727930590809`), 10 vertices (`6760457467824/10084301791405`), and `omega = 4, 5, 6`. A 9-vertex witness with all Gram entries positive shows the violation lives in the gap between nonnegative PSD and completely positive matrices. An independent Sturm-sequence check isolates the three top eigenvalues of an 11-vertex witness to 40 digits (`0.6700261238694162651655908747486736620665...`).

Scope: EXACT for every witness; the claim `n_min = 9` rests on a floating-point sweep for 6 to 8 vertices; the unweighted and vertex-weighted versions remain open (no violation found; exact check on a bounded set only). The weighted obstruction is tagged provisional N2. The step from the integer inequality to eigenvalues is a pen-and-paper lemma, not formalised. Large graph tables (about 128 MB for all 10-vertex graphs) are not included.""",
  layout="""- `REPORT.md`: statements, lemmas, scope labels.
- `verify_weighted_spectral_exact.py`: replays all 13 witnesses, 6 tampers, and the bounded exact gate on the tables in `data/`.
- `verify_sturm_11vertex_independent.py`: self-contained 11-vertex Gram and Sturm check (no file inputs).
- `WeightedSpectralTuranCounterexample.lean`: no imports, 15 theorems, all report no axioms.
- `data/`: all K4-free graph tables for 4 to 8 vertices, and maximal ones for 9 and 10 vertices (adjacency bit masks).""",
  commands="""cd studies/weighted-spectral-turan-rank3
python3 -I -B verify_weighted_spectral_exact.py
python3 -I -O -B verify_weighted_spectral_exact.py
python3 -I -B -W error verify_weighted_spectral_exact.py
python3 -I -B verify_sturm_11vertex_independent.py
lean WeightedSpectralTuranCounterexample.lean"""),
 "union-closed-three-sets-classification":dict(
  title="Union-closed families containing three 3-sets: exact classification",
  verifiers=["verify_union_closed_exact.py"],
  blurb="""All 12 isomorphism types of three distinct 3-sets are solved exactly for the best guaranteed frequency of a point of their union in a union-closed family: 7 types give `1/2`, and 5 are sharp and strict below it (`278/559`, `233/469`, `27/55`, `23/47`, `4/9`). All 66 types of four 3-sets are classified (56 at `1/2`, 10 below; new connected values `2171/4345` and `1093/2189`). A branch-and-bound pricing oracle reproduces the pair controls from 3 fibres out of 808,154 (a `269,385x` collapse for 123,145), with an honest ablation showing the speedup comes from the oracle and not from retaining solved blocks.

Scope: the seven winners are known (N0). The constants below `1/2` for triples and quadruples are N1 candidates after a short literature search only. Lean covers lower bounds for 9 of the systems; sharpness and strictness are checked in Python. Two 7-point systems did not finish in Lean and are not claimed.""",
  layout="""- `REPORT.md`: classification tables, proof outline, pricing measurements, prior art.
- `fibre_pricing.py`: the pricing engine; it only proposes proof trees and weights.
- `verify_union_closed_exact.py`: independent replay of every tree (1,782,918 checks, 13 tampers rejected).
- `UnionClosedTriplesBounds.lean`, `UnionClosedTriples6A.lean`, `UnionClosedTriples6B.lean`, `UnionClosedTriples6C.lean`: nine kernel-checked lower bounds, no imports.""",
  commands="""cd studies/union-closed-three-sets-classification
python3 -I -B verify_union_closed_exact.py
python3 -I -O -B verify_union_closed_exact.py
python3 -I -B -W error verify_union_closed_exact.py
lean UnionClosedTriplesBounds.lean
lean UnionClosedTriples6A.lean
lean UnionClosedTriples6B.lean
lean UnionClosedTriples6C.lean"""),
}
def sha(p): return hashlib.sha256(open(p,"rb").read()).hexdigest()
res={}
for name,info in STUDIES.items():
    d=ROOT+name
    r4={}
    for v in info["verifiers"]:
        outs=[]
        for m in MODES:
            p=subprocess.run([PY]+m+[v],cwd=d,capture_output=True)
            if p.returncode!=0: print("FAIL",name,v,m,p.returncode,p.stderr[-300:]); sys.exit(1)
            outs.append(p.stdout)
        if not (outs[0]==outs[1]==outs[2]): print("NOT IDENTICAL",name,v); sys.exit(1)
        r4[v]=hashlib.sha256(outs[0]).hexdigest()
        print(name,v,"rc=0 x3 identical",r4[v],flush=True)
    files=[]
    for dp,dn,fn in os.walk(d):
        dn[:]=[x for x in dn if x!="__pycache__"]
        for f in fn:
            if f!="README.md": files.append(os.path.relpath(os.path.join(dp,f),d))
    files.sort()
    tbl="\n".join(f"| `{f}` | `{sha(os.path.join(d,f))}` |" for f in files)
    r4tbl="\n".join(f"| `{v}` | `{h}` |" for v,h in r4.items())
    md=f"""# {info['title']}

{info['blurb']}

## Layout

{info['layout']}

## Reproduce

Requires Python 3.10+ (standard library only) and, for Lean, `lean` 4.37.1 (no Mathlib, no imports).

```bash
{info['commands']}
```

Each verifier must exit 0, and its stdout must be identical in all three Python modes. The Lean files must exit 0, report no `sorry`, and print no axioms beyond `propext`, `Classical.choice`, `Quot.sound` (the weighted-spectral file reports none).

## R4: SHA-256 of verifier stdout (identical under `-I -B`, `-I -O -B`, `-I -B -W error`)

| Verifier | SHA-256 of stdout |
|---|---|
{r4tbl}

## File SHA-256

| File | SHA-256 |
|---|---|
{tbl}
"""
    open(d+"/README.md","w",encoding="utf-8").write(md)
    res[name]=dict(r4=r4,files={f:sha(os.path.join(d,f)) for f in files})
json.dump(res,open("[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi291_push_and_braids/finalize.json","w"),indent=1)
print("DONE")
