import sys
S="[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi290_why_peel_push/c2_spectral_turan_verge/WHY_PEEL_SPECTRAL_TURAN_VERGE.md"
t=open(S,encoding="utf-8").read()
def rep(a,b):
    global t
    assert a in t,a[:60]
    t=t.replace(a,b)
rep("# Why-Peel: weighted rank-3 spectral Turan and exact copositivity","# Weighted rank-3 spectral Turan: exact counterexamples and a copositivity mechanism")
rep("`verify_cluster2_exact.py`","`verify_weighted_spectral_exact.py`")
rep("**FLOAT** = multi-start numerical search, evidence only.","**FLOAT** = multi-start numerical search, evidence only (the search logs are not part of this study).")
rep("| Violation at `omega = 3` | `n = 9`,","| Violation at `omega = 3` | Minimal known witness: `n = 9`,")
rep("| Best ratio found | `n = 10`: `6760457467824/10084301791405 = 0.670394`, up from `466042/696303 = 0.669309` at `n = 11` | EXACT value |","| Best ratio found | `n = 10`: `6760457467824/10084301791405 = 0.670394`. An earlier 11-vertex witness had Gram ratio `466042/696303 = 0.669309` and spectral ratio `0.67002612386941626517...` (Section 5) | EXACT value |")
rep("| Unweighted or vertex-weighted, `omega = 3` | No violation found | FLOAT, plus a bounded EXACT gate |","| Unweighted or vertex-weighted, `omega = 3` | No violation found | FLOAT, plus a bounded EXACT check |")
rep("## 3. Peel of Pilot 2: why rank 2 holds and rank 3 breaks","## 3. Why rank 2 holds and rank 3 breaks")
rep("**Layer 1. Why does","**Step 1. Why does")
rep("**Layer 2. What does","**Step 2. What does")
rep("**Layer 3. Is that","**Step 3. Is that")
rep("**Layer 4. Does this","**Step 4. Does this")
rep("For the full rank-2 statement the supplied roadmap cites an announced proof with specialist review pending. This work neither uses nor checks it.","An announced proof of the full rank-2 statement was not used or checked here.")
rep("## 4. Peel of the edge-weight versus vertex-weight gap","## 4. Edge weights versus vertex weights")
rep("**Layer 1. Why can","**Step 1. Why can")
rep("**Layer 2. Is there","**Step 2. Is there")
rep("**Layer 3. What does","**Step 3. What does")
rep("**Verdict.** The kill gate did not fire. No unweighted counterexample to Elphick-Linz-Wocjan was found, and no proof that one is impossible. True bedrock is **not** reached for this branch.","**Verdict.** No unweighted or vertex-weighted counterexample was found, and no proof that none exists. This question is **OPEN**.")
rep("- EXACT: all 426 K4-free graphs with chromatic number above 3 on at most 8 vertices, 28 maximal ones on 9 vertices, 103 on 10 vertices, and 2496 blow-ups with class sizes 1 or 3, are strictly below `2/3`.","- EXACT: all 426 K4-free graphs with chromatic number above 3 on at most 8 vertices in `data/`, 28 maximal ones on 9 vertices, 103 on 10 vertices, and 2496 blow-ups with class sizes 1 or 3 of the maximal ones on at most 8 vertices, are strictly below `2/3`. The verifier checks every listed graph; it does not check that the tables are complete.")
rep("- Control: the same code finds the 7-cycle at `omega = 2` with three eigenvalues (`0.50785 > 1/2`), so it can detect a violation.","- Control: the same code finds the 7-cycle at `omega = 2` with three eigenvalues (`0.50785 > 1/2`), so it can detect a violation. The exact verifier also confirms this control.")
i=t.index("## 5. Peel of Bridge 4"); j=t.index("## 7. Lean certificate")
mid='''## 5. Copositivity, and an independent 40-digit check of the 11-vertex witness

**Copositivity.** Fix directions `x_i` and let `p_i >= 0` be squared lengths. Then `(1 - 1/omega) D - N = p^T M p` with `M = (1 - 1/omega) K - A_G o K+`, `K_ij = <x_i,x_j>^2`, and `K+_ij` the same with negative inner products set to zero. The inequality holds for these directions exactly when `M` is copositive.

- One integer vector `p >= 0` with `p^T M p < 0` is a complete exact certificate of a violation.
- A permutation fixing `M` maps witnesses to witnesses, so orbit quotients can shrink the search.
- A PSD test answers a different question. For three equal directions and one edge (`omega = 2`), `2M = [[1,-1,1],[-1,1,1],[1,1,1]]`. On `p >= 0` the form is `(p1-p2)^2 + p3^2 + 2 p3 (p1+p2) >= 0`, so `M` is copositive. But `(1,1,-1)` gives `-3`. A PSD test reports a failure that is not a violation, and its negative eigenvector gives no graph witness.

A copositivity search over `p` with directions held fixed found witnesses at `omega = 3` (10 vertices, `392228/587971 > 2/3`) and `omega = 4` (14 vertices, `28133/37472 > 3/4`), and exhaustively found none at `omega = 2` for the 5-cycle with six planar fans (maximum exactly `1/2`). Those search runs are not reproduced in this study; the witnesses themselves are in the verifier.

**Independent 11-vertex check (EXACT).** `verify_sturm_11vertex_independent.py` shares no code with the main verifier and has no file inputs. It takes 11 integer vectors in `Z^3` and a 35-edge host graph, and checks:

- the 330 four-subsets contain no `K4`, so the clique number is 3 (host and support);
- 28 of the 35 edges have positive Gram entry; the matrix `A` is the positive part of the Gram matrix on the host edges;
- `<A,S> = |A|^2` with `|A|^2 = 466042` and `|S|^2 = 696303`, so the Gram ratio is `466042/696303 = 2/3 + 1840/696303`;
- the characteristic polynomial of `A` by Faddeev-LeVerrier with an exact Cayley-Hamilton check, then a Sturm sequence on it with all roots real and distinct;
- the three largest eigenvalues, isolated by bisection at scale `10^42`, give the spectral ratio `R = (a1^2 + a2^2 + a3^2)/466042` with
`6700261238694162651655908747486736620665 < 10^40 R < 6700261238694162651655908747486736620666`,
so `R = 0.6700261238694162651655908747486736620665...`, strictly above `2/3`;
- three tampers are rejected: an added edge that creates a `K4`, an edited vector, and an edited symmetric matrix entry.

The same script also replays small-graph checks of the odd-girth stationarity and ball inequalities (all labelled graphs on at most 5 vertices and several named graphs). Those are not used elsewhere in this study.

## 6. Claimed barriers revisited

|Claimed barrier|Obstacle|Change of representation|Dual or quotient|Certificate|Status|
|---|---|---|---|---|---|
|"Rank 3 breaks at `n = 11`"|A sweep reaches only 9 vertices|Gram vectors replace eigenvalues|Dual certificate `S`|Integer witness at 9; lower bound proved only to 5|Moved to 9; 6 to 8 rest on FLOAT|
|"`0.669309` is the ratio"|Capacity limit of the search|Same|Same|None for the supremum|Improved to `0.670394`; supremum OPEN|
|"Failure is special to `omega = 3`"|Too few vertices were tried|Rank-3 vectors suffice|Same|Witnesses at `omega = 4, 5, 6`|False; all `omega` OPEN|
|"Rank 2 is special"|Not a bug|Rotation into the quadrant|Completely positive versus nonnegative PSD cone|Lemma, plus the non-obtuse 9-vertex witness|Proved for non-obtuse vectors only|
|"Vertex weights are safe"|Search could still be too small|Class sizes as squared weights|Pinching for 3-colourable graphs|None|OPEN|
|"PSD relaxation is enough"|Not a bug|Restrict to `p >= 0`|Copositive cone versus PSD cone|The 3 by 3 example|Settled: PSD is the wrong test|

**Scope and novelty.** The exact witnesses are for the *weighted* statement (nonnegative edge weights `A` supported on a `K_{omega+1}`-free graph). They say nothing about the unweighted statement. A violation already at three positive eigenvalues with clique number three is tagged provisional N2: the variational method has direct rank-two precedent, and two large-rank preprints were checked only through index records.

'''
t=t[:i]+mid+t[j:]
rep("## 7. Lean certificate","## 7. Lean certificate")
rep("## 8. Reproduce\n\n```\npython3 -I -B verify_cluster2_exact.py\npython3 -I -B bridge4_verge_copositivity.py\nlean WeightedSpectralTuranCounterexample.lean\n```\n\nThe verifier reads the graph tables in `work/`, so keep that folder beside it. FLOAT claims come from logs in `work/`, except the vertex-weighted sweep on 6 to 9 vertices, whose output survives only in the first session log `c2_opus56.log`.","## 8. Reproduce\n\n```\npython3 -I -B verify_weighted_spectral_exact.py\npython3 -I -B verify_sturm_11vertex_independent.py\nlean WeightedSpectralTuranCounterexample.lean\n```\n\nThe first verifier reads the graph tables in `data/`. These are the maximal graphs on 9 and 10 vertices and all graphs on 4 to 8 vertices, kept small on purpose; the full 10-vertex table (about 128 MB) is not included, and none of the exact checks need it. FLOAT claims are not reproduced here.")
open(sys.argv[1],"w",encoding="utf-8").write(t)
