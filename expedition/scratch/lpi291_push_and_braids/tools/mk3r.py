import sys
S="[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi290_why_peel_push/c4_union_closed_verge/WHY_PEEL_UNION_CLOSED_BRIDGE5.md"
t=open(S,encoding="utf-8").read()
def rep(a,b):
    global t
    assert a in t,a[:60]
    t=t.replace(a,b)
rep("# Cluster 4: why fixed weights stall, and what triples of 3-sets do about it","# Union-closed families containing three 3-sets: exact classification")
rep("4. The pair controls 27/55 and 23/47 are reproduced from 3 priced fibres each, out of 2,216 and 808,154.","4. The two pair controls 27/55 (system 123,124) and 23/47 (system 123,145) are reproduced from 3 priced fibres each, out of 2,216 and 808,154 in total.")
rep("Retention shrinks the master problem and nothing else here. **The speedup comes from the exact oracle, not from retention.** The Verge analogy holds as bookkeeping, but it did not reduce the search on these systems.","Retention shrinks the master problem and nothing else here: the generated fibres and node counts are identical with and without it. **The speedup comes from the exact oracle, not from retention.**")
i=t.index("## 5. Recursive Why-Peel"); j=t.index("**Layer 2.**")
new='''## 5. Why fixed weights stall

|Question|Obstacle|Change of representation|Dual or quotient|Certificate|Verdict|
|---|---|---|---|---|---|
|1. Pair averages stop at 27/55 and 23/47. Were the weights badly chosen?|Capacity: the LP optimum is exact|Symmetrised weights give the same value|The dual gives balanced fibres|Proof tree plus F_m|Settled for base-point conclusions|
|2. Few fibres are tight. Why 3 of 2,216 and 9 of 808,154?|Not a search artefact: the tight face is listed completely|One weight per point orbit|An optimal dual needs at most one fibre per weight orbit|Tight face matches full enumeration|Explained by LP dimension and complementary slackness|
|3. Pairs lose, some triples win. What does a third set change?|More closure rules leave fewer fibres|Venn region counts classify systems|The losing dual fibres are no longer fibres|7 trees at 1/2, 5 sharp families below|The pair bound is not final for 7 types; it is real for 5|
|4. Linear averaging might be the weak step. Would entropy or quadratic weights help?|No, if the conclusion is about base points|The conclusion matters, not the functional|F_m is an actual family, so it limits every method|F_m|Settled for the conclusion, open for wider ones|
|5. Enumeration explodes. Are all fibres needed?|Prototype limit|Fibres are closures under implications|Price the worst fibre by min cut|Oracle proof tree|No: the oracle replaces enumeration|

'''
t=t[:i]+new+t[j:]
rep("**Layer 2.**","**Question 2.**")
rep("**Layer 4: entropy and quadratic weights.**","**Question 4: entropy and quadratic weights.**")
rep("**Where the peel stops.** The next step is a conclusion that allows exterior points. That is open.","**Where this stops.** The next step is a conclusion that allows exterior points. That is open.")
rep("**R4.** The modes `-I -B`, `-I -O -B` and `-I -B -W error` all exit 0 with identical output: 1,782,918 checks, about 30 s each.","**Reproducibility.** The modes `python3 -I -B`, `-I -O -B` and `-I -B -W error` all exit 0 with identical stdout: 1,782,918 checks, about 30 s each (see `README.md` for the hash).")
rep("| UnionClosedTriplesBounds.lean |","| UnionClosedTriplesBounds.lean |")
rep("Every theorem depends only on `propext`, `Classical.choice` and `Quot.sound`; `native_decide` is not used.","Every theorem depends only on `propext`, `Classical.choice` and `Quot.sound`; `native_decide` is not used. Files `UnionClosedTriples6A`, `6B` and `6C` hold one theorem each; `UnionClosedTriplesBounds` holds six.")
rep("**Two 7-point files did not finish:** 123,145,167 reached a 65 s limit, and 233/469 was stopped near 14 GB of memory. Neither counts as a Lean result.","**Two 7-point systems are not in Lean:** a file for 123,145,167 reached a 65 s limit, and one for 233/469 was stopped near 14 GB of memory. Neither counts as a Lean result, and neither file is included.")
rep("The verifier does not trust this search. It replays each proof tree with its own checker, which knows only the definition of a fibre.","The verifier (`verify_union_closed_exact.py`) does not trust this search (`fibre_pricing.py`). It replays each proof tree with its own checker, which knows only the definition of a fibre.")
rep("It took three queries and a partial reading of two papers.","It took three web queries and a partial reading of two papers.")
open(sys.argv[1],"w",encoding="utf-8").write(t)
