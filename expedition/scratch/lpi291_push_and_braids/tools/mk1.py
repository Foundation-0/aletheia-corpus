import re,sys
S="[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi290_why_peel_push/c1_odd_girth/WHY_PEEL_ODD_GIRTH_CLUSTER.md"
t=open(S,encoding="utf-8").read()
def rep(a,b,cnt=1):
    global t
    assert t.count(a)>=1,a[:50]
    t=t.replace(a,b)
rep("# Odd girth, deletion and sparse halves","# Uniform odd-girth bound 1152/577 and cut-row redundancy")
# findings paragraph
i=t.index("## Findings and scope"); j=t.index("## A. From scalar growth")
new='''## Findings and scope

Notation: $D_2(G)$ is the minimum number of edges whose deletion makes $G$ bipartite, in the normalisation where a uniform weight on $N$ vertices is scaled by $N^2$. The five findings below are separate.

1. **Uniform bound (proved, N1).** For odd girth at least $2k+1$,
$$D_2(G)\\le {1152\\over577}\\,{N^2\\over k^2}.$$
The proof uses a degree threshold and reversal of a sampled pair. The same induction using the flip base alone gives the earlier constant $2$, that is $D_2(G)\\le 2N^2/k^2$. The weakened base alone gives only the form $2/(k+4/5)^2$ discussed in Section A.
2. **Comparison with the peeling bound.** Komlós (Combinatorica 17, 1997) peels breadth-first balls and pays the whole interface. His proof gives the explicit coefficient $2e\\approx5.4366$ in these units, with $e$ Euler's number. The present argument improves $2e\\to2\\to1152/577$. This reading of the source is from its Section 3 and was not re-derived here. No earlier all-$k$ coefficient was found in the sources checked, so the scope tag is N1, limited to those sources.
3. **Cut-row redundancy (exact).** In a cut system closed under parity replacement, the proposed ball rows are redundant: they are exact nonnegative combinations of the cut, conditional-price and stationarity rows already present.
4. **Five-colour certificate.** The certificate in `data/` checks exactly at $1/121$ (1,359 orbits, 190 tight, 234 positive pivots). The original four-colour cut list and its claimed numerical optimum are not available, so that bracket stays unverified. An explicit restored cut, $5/686$ against $1/98$, defeats a restricted witness.
5. **Six-point and five-point probes (negative decisions).** A Clebsch-graph witness with $F=3/64$ blocks the targets $1/22$ and $2/47$ in the declared six-point LP. A padded five-point LP admits $2/75$ and so fails $1/60$.

No claim here settles either open graph problem or establishes priority. Every numerical statement is exact (integers and fractions); there is no floating-point sweep in this study. The sparse-half test (Section C) is an exhaustive check on circulants and generalized Petersen graphs plus a 384-graph sample, not a full enumeration.

## Stopping points

|Topic|Obstacle|Change of representation|Reversal or quotient|Checkable stopping point|
|---|---|---|---|---|
|Uniform constant|A scalar profile is feasible but omits the vertex flip constraint.|Sum the two interfaces of a sphere and charge the excess to its neighbours.|Reverse the two sampled vertices at a degree threshold.|The two-variable LP has matching primal and dual values below.|
|Colour cutoff|The legacy certificate header says four colours but uses five. No four-colour solve is available.|Positive walks put the root in colour 2. Use indicators of crossing the ball.|Average the two replacement cuts and eliminate stationarity.|Exact nonnegative row decomposition. A restricted witness at $1/98$ fails a restored cut at $5/686$.|
|Small sampled cost|A numerical search penalised excess density, skipped the lower endpoint and used random edge rejection.|Constrain ordered edge mass and keep its derivative.|Use a mixture of active cut gradients. Test its moments against an actual labelled distribution.|A diluted cycle beats the sample. A Clebsch distribution blocks both targets in the declared six-point LP.|
|Other tight cases|Parameter tuples can repeat a graph. Odd orders use a fractional last point.|Replace cardinality by mass and use a degree-dependent pad.|Collapse identical neighbourhoods. Rotate independent sets on the quotient.|75 tight tuples have cycle quotients. A geometric mean argument classifies equality in the cycle-mappable class. The padded LP admits $2/75$.|
|Irregular graphs|Equal cardinality need not balance incident degrees.|Balance degree volume or optimise a corrected half cost.|Exchange a half and its complement.|An exact signed correction and $C_7$ plus one isolate separate the claims.|

'''
t=t[:i]+new+t[j:]
rep("At 20 it is $2020800/1062769<199/100$, passing the roadmap gate.","At 20 it is $2020800/1062769<199/100$.")
rep("The supplied proof checks 1,359 orbits","The certificate checks 1,359 orbits")
rep("Its ten mutation controls also passed in the separate input run.","Its ten mutation controls (`python3 -I -B data/five_colour_certificate_check.py`) all reject.")
rep("The input contains neither that solve nor its exact four-colour row library.","No four-colour solve or exact four-colour row library is available.")
rep("The C replay counts","The sparse-half replay counts")
rep("## B. Colour and density probes","## B. Colour and density tests")
rep("### Middle window and the six-point LP","### Density window and the six-point LP")
rep("Run `python -I -B verify_cluster1_exact.py`, then `python -I -O -B verify_cluster1_exact.py` and `python -I -B -W error verify_cluster1_exact.py`. The script uses the standard library, the supplied certificate and verifier, and GCC for `check_sym.c`. The three outputs agree byte for byte. R4 denotes SHA-256 of that stdout.","Run `python3 -I -B verify_odd_girth_exact.py`, then the same with `-I -O -B` and `-I -B -W error`, from this directory. The script uses the standard library, the certificate and checker in `data/`, and GCC for `check_sym.c`. The three outputs agree byte for byte; R4 denotes the SHA-256 of that stdout (see `README.md`).")
rep("The sample is especially vulnerable to omission of isolates and to a penalty in place of a feasibility test.","A numerical search of this kind is vulnerable to omission of isolates and to a penalty in place of a feasibility test.")
rep("This example identifies a missed direction without claiming a reconstruction of the random seed.","This example identifies a missed direction without reconstructing the search that produced the sample.")
rep("  are","  are") if False else None
rep("Pilot","Search") if "Pilot" in t else None
rep("### Bridge 2","### Irregular graphs and degree volume")
rep("## C. Halves and the irregular bridge","## C. Halves and irregular graphs")
rep("The additional sample starts","The additional sample of graphs starts")
open(sys.argv[1],"w",encoding="utf-8").write(t)
