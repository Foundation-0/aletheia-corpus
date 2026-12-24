# Exact combinatorial optimization: three problems, verified solvers

All three solvers are built and agree with independent exact oracles: 225470 checks pass in each of the three interpreter modes, with identical results. Three claims in the brief are false as stated. They are corrected below with counterexamples and proved replacements. Full proofs are in `opus56_pure_comb_math/MONOGRAPH.md`.

## Corrections to the brief

1. **Persistent labels do not carry over to the budgeted problem.** On a 3-variable instance with no edges, labels that are strongly persistent at the best λ exclude every true optimum. Imposing raw labels lost the optimum on 33 of 500 random instances. The solver fixes a variable only when a gap test proves it safe.
2. **"At least 85% fixed" and "sub-millisecond" are conditional.** Zero gap after branch and bound is a theorem. Speed depends on how many variables stay unfixed: in the frustrated regime one instance left 56 of 64 unfixed and needed 3,907,991 nodes, about 13 s.
3. **The stopping rule's denominator must include verification cost already accrued,** T_k = V(M_k) + k·c. With V₀ + k·c it can stop too early, losing a factor of up to 16672/14905 on the test grid. When profiles vary between runs, the rule must use one common threshold λ\*, not each profile's own ratio.

## Main results

**Problem 1**
- A variable is fixed in every optimum if |cᵢ(λ) + Wᵢ/2| > Dᵢ/2 + Γ(λ), where Wᵢ is the sum of its edge weights, Dᵢ the sum of their absolute values, and Γ(λ) the incumbent minus the roof dual. The strict inequality cannot be relaxed. At least 85% are fixed when at most 15% of variables fail this test at one λ.
- The roof-duality gap at fixed λ is at most half the graph's frustration (the least total edge weight violating a 2-colouring). It is zero on balanced graphs, and odd cycles attain the bound.
- Band-plus-hub instances are solvable exactly in O(2^(b+h)·n·B) however frustrated they are. This served as the independent oracle for n = 28 to 64.

| Regime (32 instances each) | ≥85% fixed in all optima | ≥85% fixed for exact search | Unfixed, median / max | Search under 1 ms |
|---|---|---|---|---|
| weak coupling | 27 | 31 | 0 / 9 | 32 |
| medium | 16 | 27 | 0 / 19 | 31 |
| frustrated | 11 | 20 | 1 / 56 | 29 |

The search time excludes the sweep and fixing stages. The full pipeline takes a few hundred milliseconds at the median.

**Problem 2**
- C(s) = w/P + α + (r(s) − αP)/(P·s), where r(s) = (−ws) mod P. The best s is always a hull vertex of the upper intermediate convergents of w/P, with exact α breakpoints. At α = 0 it is the denominator of the upper Farey neighbour of w/P.
- With S_max = 32, the best split is not a power of two in 26 of 30 canonical cases, at α = 0 and at α = 1/50. The largest advantage over the best power of two is 31/28 (α = 0, P = 142, w = 32, s = 31 against 4).
- Doubling a job is free exactly when 2ws ≤ P, so only for jobs filling at most half of one wave. It costs less than double exactly when the slack is at least P/2, and then saves exactly one wave.
- Allocation: take all free jobs, then solve a 0/1 knapsack exactly. The general problem is NP-hard. With a second budget on blocks, free jobs may have to be rejected.

**Problem 3**
- Greedy by reach probability is optimal for every M whenever all p ≤ 1. The exact set of optima is characterised.
- The corrected stopping rule is optimal when gain per unit cost is nonincreasing. On a single chain, or when child probabilities sum to at most 1, that holds for **every** probability profile with nondecreasing cost steps, including non-monotone ones.
- With irregular costs the loss is at most a factor κ, the largest later gain/cost ratio divided by the one where the rule stopped (or 1). This is tight: a κ = 4 family reaches 4004/1007.
- A fixed depth is optimal across varying profiles exactly when all profiles share a maximiser at λ\*. In the two-profile example adapting gives 0.5367, the ratio rule per profile 0.5309, and the best fixed depth 0.3751. The possible advantage is unbounded.

## Limits

- Results are standard or elementary; no novelty is claimed.
- Problem 2's cost formula is the brief's model. The Tensile pages I read describe split factors but give no such formula, and nothing was measured on hardware.
- Proofs are written, not machine-checked. The tests confirm them on finite cases.
- Timings are pure Python on a shared machine with the three modes running at once.

## Reproduce

Run in `opus56_pure_comb_math/`. Each takes about 30 s and runs seven independent parts in parallel.

```
python3 -I -B test_all_exact.py
python3 -I -O -B test_all_exact.py
python3 -I -B -W error test_all_exact.py
```

All three exit with code 0. Their `RESULT` lines are byte-identical, with SHA-256 `19937a7a55186a061f9812e070b5b5340161f02abf0145a785635c34f334e2ba`. The files contain no `assert` statements and no float literals; floats appear only when the demo output is displayed.

## SHA-256

| File | SHA-256 |
|---|---|
| `MONOGRAPH.md` | `83ec74b095687fd04a2fc843fe63b52f2b62d0932cf867cf47cc3857dedb89cb` |
| `qpbo_knapsack_exact.py` | `6ab09a8b92f3e791fce827bebdc38fec77d9c4af2087028738de557789f122f9` |
| `diophantine_wave_scheduler.py` | `5790b4ff79e82d19949dfbb8dfc9a36c2ef0bcc6f365672e1184f1d884354576` |
| `weighted_tree_stopping_exact.py` | `46fd1e9a0c0adb5b4df0b3c1c75d92dfda6fbe9134451794f53a2e3081fc56eb` |
| `test_all_exact.py` | `21c9f908a4e225b4e033c14ab82ee6fda5712d17f62b092459a7fc84588f8bb4` |
| `logs/run_IB.txt` | `e8f98420bde83479cdc68f0718c3dd4201a83b32712bde572ac4d231a9fa93b1` |
| `logs/run_IOB.txt` | `34ba2f8211d65087396e6f454150587d8063ec90afbffb50ab2e050a8d76b283` |
| `logs/run_IBWerror.txt` | `694d8a747738133ba944650f937bfc20cfddb585e7168d89521381209da67678` |

This report cannot contain its own hash.

## Exact test output (identical in all three modes)

```
RESULT hygiene: no assert statements, no float literals in 4 files
RESULT P1 roof dual: 800 cuts; exact 780 strong labels 4156 weak labels 4403 of 4508
RESULT P1 balanced exactness 150/150; odd-cycle gap w/2 for C_3..C_17; hub conditioning 60/60 exact, 5 of them had a positive unconditioned roof gap
RESULT P1 sweep: 80 instances, 214 breakpoints; signed label of x_2 at lambda=0,1,4: [0, 1, 0]
RESULT P1 naive transfer of raw labels at lambda*: wrong optimum/infeasible on 33 of 500 random knapsack instances; zero-gap cases 329 all transfer
RESULT P1 local margin test fired 295 times, every one confirmed by probe and oracle
RESULT P1 oracle random instances 250 all exact; max |U| 7 max nodes 39 incumbent suboptimal 6
RESULT P1 oracle all-positive instances 50 all exact; max |U| 4 max nodes 21 incumbent suboptimal 0
RESULT P1 oracle all-negative instances 50 all exact; max |U| 5 max nodes 37 incumbent suboptimal 0
RESULT P1 oracle odd-cycle instances 24 all exact; max |U| 0 max nodes 1 incumbent suboptimal 0
RESULT P1 oracle deceptive-hub instances 9 all exact; max |U| 13 max nodes 1293 incumbent suboptimal 0
RESULT P1 oracle transfer-trap instances 1 all exact; max |U| 0 max nodes 1 incumbent suboptimal 0
RESULT P1 oracle band-hub-n18 instances 6 all exact; max |U| 8 max nodes 82 incumbent suboptimal 1
RESULT P1 oracle dense-frustrated-n18 instances 4 all exact; max |U| 18 max nodes 5178 incumbent suboptimal 1
RESULT P1 large weak instances 32 all = DP; fraction >= 85%: raw labels 32 strict 27 exact-search 31 | min/median exact-search fixed 31/40 1 | |U| median/max 0 9 | nodes median/max 1 258 | gap median/max 3/8 31/7 zero-gap 16
RESULT P1 large medium instances 32 all = DP; fraction >= 85%: raw labels 23 strict 16 exact-search 27 | min/median exact-search fixed 33/52 1 | |U| median/max 0 19 | nodes median/max 1 995 | gap median/max 26/19 60/11 zero-gap 2
RESULT P1 large frustrated instances 32 all = DP; fraction >= 85%: raw labels 9 strict 11 exact-search 20 | min/median exact-search fixed 1/8 1 | |U| median/max 1 56 | nodes median/max 3 3907991 | gap median/max 31/9 679/54 zero-gap 1
RESULT P2 closed-form s* = exhaustive: 3258 canonical cases (incl. exact alpha breakpoints), 11136 cases over all P<=30
RESULT P2 table S_max 32 alpha 0 : non-power-of-2 s* in 26 of 30; strictly beats best power of 2 in 26 ; largest ratio 31/28 at P,w,s*,pow2 = 142 32 31 4
RESULT P2 table S_max 32 alpha 1/50 : non-power-of-2 s* in 26 of 30; strictly beats best power of 2 in 26 ; largest ratio 281/256 at P,w,s*,pow2 = 142 20 7 32
RESULT P2 phase diagram P=142 w=64 S=32: [(1, '1', 'None'), (2, '1/9', '1'), (11, '1/20', '1/9'), (31, '0', '1/20')]
RESULT P2 doubling P 48 : free 2 sub-proportional 131 of 320 (w,s) with s<=32; free iff s <= floor(P/2w): [(16, 1), (20, 1)]
RESULT P2 doubling P 132 : free 11 sub-proportional 160 of 320 (w,s) with s<=32; free iff s <= floor(P/2w): [(16, 4), (20, 3), (32, 2), (40, 1), (64, 1)]
RESULT P2 doubling P 142 : free 11 sub-proportional 163 of 320 (w,s) with s<=32; free iff s <= floor(P/2w): [(16, 4), (20, 3), (32, 2), (40, 1), (64, 1)]
RESULT P2 upgrade identities checked on 4800 canonical (P,w,s,r)
RESULT P2 allocation: 300 instances DP = exhaustive (1 budget, 2 budgets, multichoice); density greedy suboptimal on 32
RESULT P3 greedy: 150 trees, 4766 rooted subtrees, optimal for every M; 20 converse gadgets all break greedy
RESULT P3 joint size/depth optimum = exhaustive on 150 path-model trees; strictly beats best full-level depth on 67
RESULT P3 stopping: 6144 exhaustive chain/cost cases exact; nonconvex cost: myopic suboptimal on 166 of 3000, worst ratio 15/11 all within bound
RESULT P3 tightness: kappa=4 family N=1000 attains 4004/1007 of 4
RESULT P3 literal denominator V_0+k*c: worst loss on grid 16672/14905 stops 2 instead of 4 p = ['9/10', '9/10', '9/10', '1'] V = ['2', '5/2', '3', '7/2', '4']
RESULT P3 level-mass growth trap: myopic 1/4, optimum 7/20
RESULT P3 observed random profiles: 150 mixtures, static strictly worse on 139
RESULT P3 two-type: adaptive 43963016537742941/81920000000000000 depths [12, 0] | best fixed 960383357/2560000000 K 7 | gain 43963016537742941/30732267424000000 | per-profile ratio rule depths [9, 0] value 4620933742199/8704000000000
RESULT P3 heavy tail V_0 5 N 40 best fixed K 2 adaptive/static in thousandths (floor) 1973
RESULT P3 heavy tail V_0 10 N 80 best fixed K 5 adaptive/static in thousandths (floor) 2176
RESULT P3 heavy tail V_0 20 N 160 best fixed K 8 adaptive/static in thousandths (floor) 2270
RESULT P3 spine tree: best subtree 612579511/800000000 size 9 depth 8 | best full-level 27959391/50000000 K 6 | gain 612579511/447350256
RESULT ALL PASSED; parts 7 checks 225470
```

Timings from the `-I -B` run (these vary between runs):

```
TIMING part p1a ms 2564
TIMING part p1b ms 7326
TIMING P1 weak B&B-only microseconds median/max 2 314 sub-ms 32 of 32 | whole pipeline ms median/max 170 342
TIMING part p1c-weak ms 6919
TIMING P1 medium B&B-only microseconds median/max 2 2525 sub-ms 31 of 32 | whole pipeline ms median/max 245 1044
TIMING part p1c-medium ms 10799
TIMING P1 frustrated B&B-only microseconds median/max 4 13037963 sub-ms 29 of 32 | whole pipeline ms median/max 332 16642
TIMING part p1c-frustrated ms 30127
TIMING part p2 ms 4441
TIMING part p3 ms 6285
```

## Summary

1. **Status:** 225470 checks pass under `-I -B`, `-I -O -B` and `-I -B -W error`; result hash `19937a7a55186a06…`.
2. **Files (SHA-256 prefixes, full values above):** monograph `83ec74b095687fd0`; qpbo `6ab09a8b92f3e791`; wave `5790b4ff79e82d19`; tree `46fd1e9a0c0adb5b`; tests `21c9f908a4e225b4`.
3. **P1 theorems:** gap-certified fixing with a tight margin test; roof gap ≤ frustration/2, attained by odd cycles; labels transfer when the gap is zero.
4. **P1 numbers:** 96 of 96 instances with n = 28 to 64 match the independent DP; ≥85% fixed for exact search on 31, 27 and 20 of 32 (weak, medium, frustrated); final search under 1 ms on 92 of 96.
5. **P1 correction:** raw labels at λ\* lose the optimum on 33 of 500 instances, so 85% and sub-millisecond are conditional.
6. **P2 theorems:** exact α phase diagram for s\*; doubling is free iff 2ws ≤ P; allocation is free jobs plus an exact knapsack.
7. **P2 numbers:** s\* is not a power of two in 26 of 30 cases (S_max = 32), with cost advantage up to 31/28.
8. **P3 theorems:** greedy optimal for all M; corrected stopping rule optimal for any chain profile with nondecreasing cost steps; tight loss factor κ.
9. **P3 numbers:** adaptive against best fixed depth 0.5367 to 0.3751 (factor 1.4305); the brief's denominator loses up to 16672/14905.
