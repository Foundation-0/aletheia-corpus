# FINDINGS: Erdős 934 (upper bounds; Target D, which also settles Target C at d=4)
1. **Theorem 1, all d>=1, t>=2:** max edges <= |E(T_{t,d})| + (1/2)d(d-1)^(t-1), where |E(T_{t,d})| = d*sum_{i<t}(d-1)^i.
   Attained by O4 (d=4,t=3: 52+18=70) and by C_{2t+1} (d=2). Local form at any non-isolated u:
   m <= d_u*R + (d+d_u/2)(d-1)^(t-1), R = sum_{i<=t-2}(d-1)^i.
2. **h_3(4) = 71 exactly** (lower bound 71 is KMP26's; the matching upper bound is new here; the prompt had 71 <= h_3(4) <= 97).
   Also h_3(5) <= 146, h_3(6) <= 262, h_4(3) <= 58.
3. **Theorem 2, every fixed t>=2:** limsup h_t(d)/d^t < 3/2, strictly. Proof by contradiction; NO explicit gap.
Baseline: CCJK22 Prop. 13 gives (3/2)|E(T_{t,d})|, i.e. h_3(4) <= 79. Theorem 1 is lower by exactly (1/2)dR.

Not achieved: Target A (253/225 not beaten), Target B (no constant > 1 for t >= 4; no t=4 search was run). No lower bound here is new.

Verification: exact integers/Fractions, 35 checks, 0 failures. Every step of the proof of Theorem 1 is tested at every vertex of the family
graphs (incl. O4 and the 506-vertex M23 graph) and on all 81921 admissible (graph,t) cases on 6 labelled vertices, t=2,3,4.
Finite checks do not prove the general statements; those rest on ERDOS934_FRONTIER_PROOFS.md (no peer review, no Lean).
Negative controls NC1-NC10: degree+1, C8 at t=3, two components, loop, parallel edge, pendant path, wrong t, Theorem 1 minus 1,
proof-step checker on C8, Lemma 1 with coefficient 2.
Falsifier: any graph with max degree <= 4, >= 71 edges and no two edges at distance >= 3.

3x R4 (-I -B | -I -O -B | -I -B -W error), zero bare asserts, identical stdout SHA-256:
3dd3391a3cfd2b686165616b9344404840b0be528f3e69fb09e05f832d363bef
Files: verify_erdos934.py, ERDOS934_FRONTIER_PROOFS.md, FINDINGS.md, r4_{normal,optimized,warnings}.out,
search/{lift.cpp,jobs.py,j1,j2,j3,o1,o2,o3} (heuristic search and logs), SHA256SUMS.
Novelty: checked against CCJK22, KMP26 (arXiv 2607.02698) and arXiv 2608.03965 only.
