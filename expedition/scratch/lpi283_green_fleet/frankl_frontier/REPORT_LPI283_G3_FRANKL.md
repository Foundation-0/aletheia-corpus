# LPI-283-G3 | Frankl union-closed sets | sharp local abundance constants | 2026-12-22

## Verdict
- Frankl's conjecture is **not** advanced: no new universal constant, no new n or |F| range, no new FC threshold.
- Proved: the exact best frequency bound forced by two non-FC configurations of 3-sets.
  - If F is union-closed and contains {1,2,3} and {1,2,4}, some x in {1,2,3,4} lies in **more than 27/55** of F. 27/55 is best possible.
  - If F is union-closed and contains {1,2,3} and {1,4,5}, some x in {1,...,5} lies in **more than 23/47** of F. 23/47 is best possible.
- F may have any number of further points. Neither bound is attained.
- **Overall tag: N1.** Reasons are in section 5.

## 1. General principle (Theorem A, tag N1)
Let L be a nonempty set system with union [n]. Call a nonempty union-closed G in 2^[n] *L-closed* if A in G and B in L imply A u B in G.
Write d_x(G) for the fraction of members of G containing x. Define

  c(L) = inf over finite union-closed F containing L (any extra points) of max_{x in [n]} freq_F(x)/|F|.

**Theorem A.** c(L) = max over probability weights w on [n] of min over L-closed G of sum_x w_x d_x(G). It is rational.

*Lower bound.* For an exterior trace T let G_T = {A in [n] : A u T in F}. Each nonempty G_T is union-closed, and L-closed because L is in F.
So sum_x w_x freq_{G_T}(x) >= c |G_T|. Sum over T; the maximum is at least the w-average.

*Sharpness.* By LP duality with rational data there are L-closed fibres P_0..P_{p-1} (repeats allowed) with
sum_i freq_{P_i}(x) <= c * sum_i |P_i| for every x. Take pm exterior points U and let F_m consist of:
- P_{j mod p} over the trace U-{j}, for each j;
- all of 2^[n] over the trace U;
- the union-closure of L and the empty set over the empty trace.

Two different co-singletons have union U, where every set is allowed, so F_m is union-closed. It contains L.
Its size and frequencies are m times the period totals plus a bounded amount, so the ratios tend to at most c.

**Obstruction reading.** Any argument that averages frequencies over [n] with fixed weights, using only that F is union-closed and contains L,
cannot prove a constant above c(L). The families F_m are explicit witnesses. c(L) >= 1/2 is Poonen's FC criterion.

## 2. Exact values
| L | c(L) | weights w | local inequality, for every L-closed G | L-closed G | tight G |
|---|---|---|---|---:|---:|
| {123} | 4/9 | 1,1,1 | 3 sum\|A\| >= 4\|G\| | 90 | 3 |
| {1234} | 2/5 | 1,1,1,1 | 5 sum\|A\| >= 8\|G\| | 4542 | 6 |
| **{123,124}** | **27/55** | 31,31,24,24 | 31(f1+f2)+24(f3+f4) >= 54\|G\| | 2216 | 3 |
| **{123,145}** | **23/47** | 41,25,25,25,25 | 41 f1+25(f2+f3+f4+f5) >= 69\|G\| | 808154 | 9 |

The first two rows are known (N0, Wojcik) and serve as controls.

Extremal period for {123,124}, 55 members, every point in exactly 27:
- one copy of A0 = {0, 1, 2, 12, 123, 4, 14, 24, 124, 1234} and one of its image under 3<->4;
- five copies of A2 = {0, 3, 4, 34, 123, 124, 1234}.
- This gives |F_m| = 55m+20 with frequencies 27m+11, 27m+11, 27m+10, 27m+10.

Extremal period for {123,145}, 47 members, every point in exactly 23:
- two copies of {0, 1, 23, 123, 145, 12345} and two of its image under {2,3}<->{4,5};
- one copy of the 23-set family 2^{2,3,4,5} together with every set containing 123 or 145.

## 3. Neither bound is attained
Suppose max freq = c|F|. All weights are positive, so all n frequencies are equal and every nonempty fibre is tight.
Every tight fibre contains the empty set: otherwise adding it would make the slack negative.
Hence every fibre lies inside the fibre W over the largest trace. For each tight W the verifier finds two points i, j with
freq_G(i) > freq_G(j) for every tight G inside W. Summing over fibres contradicts equal frequencies.
This step is a hand argument plus the Python check. It is not in Lean.

## 4. What is checked, and how
- **Python** (`verify_frankl_frontier.py`, int/Fraction only): full enumeration of L-closed families for all four rows, the explicit F_m for
  m=1,2,3 (closure, size, frequencies), non-attainment, 600 pseudo-random families, and 15 tamper tests.
  The {123,124} enumeration is confirmed by separate brute force over all 2^16 subsets of 2^[4]. The {123,145} enumeration has no second method
  inside the verifier; a separate scratch C++ run of the same recursion gave the same count, 808154.
- **Lean 4.37.1** (`FranklFrontierBounds.lean`, no import, no sorry): the {123,124} case only.
  - `check`, `local_ineq`: the integer certificate for all closed fibres.
  - `lower_bound`: some x in {1,2,3,4} has 55 freq(x) >= 27|F|, for every number k of extra points (non-strict).
  - `fam_uc`, `fam_mem`, `fam_counts`, `sharp`: F_m is union-closed, contains both triples, has the stated counts, and defeats every p/q > 27/55.
  - `pt_join`, `pt_inj`: the exterior codes used for F_m really are distinct subsets with the right unions.
- **Not in Lean:** Theorem A in general, the {123,145} value, strictness, and a single statement joining the two halves.
  `lower_bound` encodes exterior sets as bit vectors and F_m uses codes for subsets of U; the translation between them is not formalized.

## 5. Prior art and novelty
- **N0:** single-set constants. Wojcik defined s_k (this is c({[k]})), showed it equals a minimum average density, and determined the first ten
  values, starting 1/2, 1/2, 4/9, 2/5, 9/25. Asymptotics log2(k)/(2k): Wojcik, Balla, Ellis-Ivan-Leader. I found this during the run and dropped
  the single-set case as the target. `PRIOR_ART_FRANKL_274C.md` does not mention it. Source: search summaries of https://arxiv.org/abs/2201.11484
  and https://arxiv.org/abs/1309.3297; I did not open the papers.
- **N1:** Theorem A is a routine common generalization of Poonen's weight criterion (the 1/2 case) and Wojcik's s_k.
- **N1:** the values 27/55 and 23/47. One targeted web search did not find them. That is weak evidence, so N2 is not claimed.
  Vaughan, Morris and Pulaj on non-FC triples are the places to check first.
- Both values exceed every universal constant listed in the audit file (highest claimed about 0.40420), but only under the stated hypothesis.

## 6. Reproduce
`python3 -I -B verify_frankl_frontier.py` and `~/.elan/bin/lean FranklFrontierBounds.lean`. Hashes are in `RECEIPT_LPI283_G3.md`.
