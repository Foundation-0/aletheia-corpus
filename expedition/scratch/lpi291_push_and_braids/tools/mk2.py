import sys,os
S="[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi290_why_peel_push/"
D="[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi291_push_and_braids/math0-pr-studies/studies/weighted-spectral-turan-rank3/"
os.makedirs(D+"data",exist_ok=True)
t=open(S+"c2_spectral_turan_verge/verify_cluster2_exact.py",encoding="utf-8").read()
def rep(a,b):
    global t
    assert a in t,a[:60]
    t=t.replace(a,b)
rep('''"""Exact verifier for Cluster 2. Integers and Fractions only; stdout is deterministic.

Reads ./bridge4_verge_copositivity.py, ./inputs/*.py and the graph tables in ./work/.
Certified here: every listed witness, the non-obtuse witness, the tampers, the Verge
adapter run, and a bounded exact unweighted / blow-up gate. NOT certified here: the
floating point sweeps behind "no violation found for n <= 8" and the larger blow-up sweep.
"""''','''"""Exact verifier for the weighted rank-3 spectral Turan witnesses. Integers and Fractions only;
stdout is deterministic. Run from this directory: python3 -I -B verify_weighted_spectral_exact.py

Reads the graph tables in ./data/. Certified here: every listed witness, the non-obtuse witness,
the tampers, and a bounded exact unweighted / blow-up gate. NOT certified here: the floating point
sweeps behind "no violation found for n <= 8", the completeness of the graph tables, and the
larger blow-up sweep.
"""''')
# remove load_bridge
i=t.index("def load_bridge():"); j=t.index("def has_clique")
t=t[:i]+t[j:]
rep('''    print("[4] Verge adapter")
    for line in load_bridge()["run"]():
        print("  " + line)
''','')
rep('"work", name','"data", name')
rep('for fn in ("all_w3_n9.txt", "max_w3_n10.txt"):','for fn in ("max_w3_n9.txt", "max_w3_n10.txt"):')
rep('(3-colourable graphs satisfy the bound by the pinching lemma)','(3-colourable graphs satisfy the bound by the pinching lemma)')
open(D+"verify_weighted_spectral_exact.py","w",encoding="utf-8").write(t)
# data tables
for k in range(4,9):
    open(D+f"data/all_w3_n{k}.txt","wb").write(open(S+f"c2_spectral_turan_verge/work/all_w3_n{k}.txt","rb").read())
open(D+"data/max_w3_n10.txt","wb").write(open(S+"c2_spectral_turan_verge/work/max_w3_n10.txt","rb").read())
lines=[l for l in open(S+"c2_spectral_turan_verge/work/all_w3_n9.txt","r",encoding="ascii") if l.split()[1]=="1"]
open(D+"data/max_w3_n9.txt","w",encoding="ascii").write("".join(lines))
print(len(lines))
# lean
open(D+"WeightedSpectralTuranCounterexample.lean","wb").write(open(S+"c2_spectral_turan_verge/WeightedSpectralTuranCounterexample.lean","rb").read())
# audit script
a=open(S+"c5_blinded_audit/independent_audit_claims12.py",encoding="utf-8").read()
a=a.replace('"""Independent exact checks. No filesystem inputs, random seeds, or optional packages."""','''"""Independent exact checks, written separately from the main verifier. No filesystem inputs, random
seeds, or optional packages. Run: python3 -I -B verify_sturm_11vertex_independent.py

Part 1 re-derives the odd-girth stationarity and ball inequalities on small labelled graphs.
Part 2 checks the 11-vertex rank-3 witness (K4-free, clique number 3): exact Gram ratio 466042/696303,
the characteristic polynomial, and a 40-digit Sturm-sequence isolation of the three largest
eigenvalues of A, which gives the spectral ratio R of the top three eigenvalues to 40 digits.
"""''')
open(D+"verify_sturm_11vertex_independent.py","w",encoding="utf-8").write(a)
