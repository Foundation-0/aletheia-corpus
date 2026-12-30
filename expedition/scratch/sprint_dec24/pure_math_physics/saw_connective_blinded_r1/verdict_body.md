# Blinded audit verdict: exact SAW upper bounds (r1)

Audit date 2026-12-30. Snapshot `saw_connective_blinded_r1`; its `SHA256SUMS` verified 15/15 before and after the audit.

## Verdict: **FAIL as submitted**, on two of the three record claims, not on the mathematics

| Component | Result |
|---|---|
| Theorems and proofs (§§1–6) | **PASS.** No error found |
| Certificates (5,016,989 rows) | **PASS.** Independently rechecked, all strict |
| Candidate verifier | **PASS.** No false accept found on faulty certificate or JSON input |
| Mutation suite | 161/161 reproduced, but with a real blind spot (F4) |
| Record claim, Kagome 2.56541168 | **N1 stands**, on the searches made here |
| Record claim, simple cubic 4.734266465 | **Refuted.** Must be N0 |
| Record claim, triangular 4.234970235 | **Refuted.** Must be N0 |

All five inequalities are true theorems. The cubic and triangular values are not records. Tighter upper bounds were public on Zenodo from 28 November 2026, 32 days before this report's date, and the survey does not mention them. I re-ran those two bounds from posted source and they certify (§5). The submission becomes acceptable once F1–F3 are fixed. None of those fixes touches a proof or a certificate.

## Findings

| ID | Severity | Finding |
|---|---|---|
| F1 | **CRITICAL** (claim) | **Cubic is not a record.** Hernandez, [10.5281/zenodo.24624179](https://doi.org/10.5281/zenodo.24624179) (2026-11-28), has μ(ℤ³) ≤ 98827533296/20900728509 (4.7284252917 rounded up). Version 2, [10.5281/zenodo.24986341](https://doi.org/10.5281/zenodo.24986341) (2026-12-08), has ≤ 4.7234085521. Both are below 4.734266465 |
| F2 | **CRITICAL** (claim) | **Triangular is not a record.** The same preprints give ≤ 5886719893/1393113961 (4.2255838775 rounded up) and ≤ 4.2169077015. Both are below 4.234970235 |
| F3 | **MAJOR** | **The survey is wrong or stale in several places.** It says "No tighter value located" (triangular) and "no later improvement of the published 4.7387" (cubic). It misses both Hernandez records, McBee 4.73788, Qiu arXiv:2611.31872 (4.73195, as quoted by Hernandez) and several open GitHub claims down to 4.71933. The **method** also needs credit: forgetting-only alternatives, greedy policy iteration and an integer Collatz–Wielandt certificate are what Hernandez v1 describes |
| F4 | MINOR | **The checks are one-sided.** Source faults that *under*-count the left side pass every inequality. Setting the contact weight for c=1 or c=2 to 0 is unsound, yet it passes and leaves the printed output byte-identical. The shipped code is correct; the suite would not notice this regression |
| F5 | MINOR | Rejection paths never exercised by the mutation suite: `unused moves`, `weight count`, `graph size`, `unlisted state`, `memory capacity`, `noncanonical prefix mask`, `spine size`, and an illegal chord in a real policy run. I exercised all of these except `unlisted honeycomb state`; each one rejects |
| F6 | MINOR | The verifier hard-codes the comparison thresholds 4.7387 and 4.251419, so its `PASS` can be misread as "beats the best known". They need updating or relabelling as historical |
| F7 | NOTE | The "tighten" mutations set p=q, a very weak test. Mine set each threshold 10⁻²⁰ below the exact optimum; all are rejected |
| F8 | NOTE | The verifier does not check `SHA256SUMS`, and `PASS` does not state that rows are strict (the test is `>= 0`; strictness is visible only from the printed positive minimum) |
| F9 | NOTE | The constant in D ≤ C+4 is **sharp**, first attained at m=16. The report could say so |
| F10 | NOTE | Survey lower bounds are also stale: triangular 4.124341087, Kagome 2.550092478 (both Hernandez), cubic 4.646973425 ([10.5281/zenodo.25551371](https://doi.org/10.5281/zenodo.25551371)). None affects an upper-bound claim |
| F11 | NOTE | The snapshot contains no Lean. The brief's `pure-lean` scope tag does not describe what was delivered or audited |

## 1. Direct automata (§§1–2): sound

**Visited-site invariant.** Suppose every remembered site has been visited. A transition keeps a subset of those sites and adds the new tip, so the invariant persists. A chord is only a claim that two kept sites are adjacent; it adds no site. The automaton therefore forbids only visited sites and can never block a genuine SAW step. Forgetting admits extra walks, which only raises the bound.

**Distinct walks stay distinct.** Fix, for each raw child word, one symmetry that canonicalizes it. By induction the current physical tip and frame are functions of the earlier move choices. The frame is a bijection from physical to local directions, so the next local direction determines the next physical step. Hence n-step SAWs inject into n-step sequences of *moves*, giving c_n ≤ (Aⁿ1)_∅.

**Ties and parallel moves.** If several symmetries give the same minimal word, any fixed choice works, because the proof uses only that the map is an isometry. The policy acts on indices of the canonical word, which does not depend on which minimizer was chosen, so nothing is dropped twice or mis-indexed. Two directions reaching the same state contribute two terms to the row sum. No stabilizer factor appears, and none is needed.

**Packing.** The test compares two vectors whose coordinates have magnitude at most k−1 ≤ 31 and at most 1, or two path positions. If x+128y+128²z = 0 with |x|,|y|,|z| ≤ 63, then x ≡ 0 mod 128 forces x = 0, then y = 0, then z = 0. All differences compared here have coordinates at most 62, so equality of codes is equality of points for k ≤ 32. The honeycomb table reaches radius k+1 ≤ 33, also inside the range in which the unpacking `divmod(x+64,128)` is exact.

**Collatz–Wielandt.** From qAv ≤ pv and A ≥ 0, induction gives Aⁿv ≤ (p/q)ⁿv. Since 1 ≤ v/min v, Aⁿ1 ≤ (p/q)ⁿ v/min v, so c_n ≤ (max v/min v)(p/q)ⁿ and μ ≤ p/q. Irreducibility is never used; zero rows and transient states are harmless.

**Empirical checks.** Every short SAW was lifted with an explicit physical frame (square n ≤ 8, cubic and triangular n ≤ 5), with no collision among choice sequences. A further 101,241 steps of long random SAWs were followed, 88,228 of them in states that had already forgotten sites. Remembered sites were always visited sites and no legal step was blocked.

The submatrix quotient claim (states with equal target multisets, minimum weight per class) and the Alm overlap argument in §1 are also correct. Neither is needed for the bounds.

## 2. Kagome argument (§§3–5): sound

**Spine decomposition.** Consecutive edges are distinct, so in a simple graph they share exactly one vertex.
- *Run length.* A run of length L at a vertex uses L+1 distinct incident edges, so L ≤ 2.
- *No repeated vertex.* Two separate runs at one vertex would use four distinct edges there, impossible in degree 3.
- *Path property.* At a change of run the common edge contains both vertices, so the spine is a honeycomb path.
- *Edge cases.* m=0 is a finite polynomial (4x+4x²). For m ≥ 1, the walk is recovered from the spine, the run lengths and the final edge. A closed hexagon cannot re-enter u₀ as a new run, by the four-edge argument. The initial edge may be used in either orientation, which costs the factor 2.

**Contacts form a matching.** An internal u_i has neighbours u_{i−1}, u_{i+1} and exactly one other. If u_j is adjacent and nonconsecutive, it *is* that other neighbour, and the edge u_iu_j is the third edge of both. An edge has two endpoints, so no third vertex u_k can share it.

**Detour factor.** Both detours would use the same edge twice, so the pair contributes at most x²+2x³ = (x+x²)²·(1+2x)/(1+x)². Any use of that edge by an endpoint run only removes more walks, so ignoring it is safe.

**D ≤ C+4.** Each detected contact is a true nonconsecutive adjacent pair. A pair is either internal, and counted in C, or it involves u₀ or u_m. Each endpoint has one spine neighbour and hence at most two other contacts, so at most 4 pairs are excluded. The inequality cannot fail by 1 or 2. Exhaustive enumeration through m=18 gives max(D−C) = 0,0,0,0,0,1,1,1,1,2,2,2,3,3,2,3,4,4,3, so 4 is sharp.

**No double counting.** A pair is charged only when its later vertex is appended. The earlier vertex is never revisited and the old tip is excluded. My recount from the geometric definition equals the transfer's D on every honeycomb SAW with m ≤ 18. Also, a contact at stored index i has length-plus-distance i+2, so shortening never removes one. Counting before or after shortening gives the same result here.

**Colour flip.** With colour (x−y) mod 3, the tip d has colour 1, and v ↦ d−v sends colour s to 1−s. It swaps colours 0 and 1, fixes the deleted class 2, and preserves adjacency. In my model (triples with sum 0 or 1) distance is the L1 norm. That agreed with breadth-first search on all 1,396 vertices of the radius-30 ball.

**Moment step.** Hölder gives Z_m^r ≤ c_m^{r−1} Σa^{rD}. With a = p(p+2q)/(p+q)², the test B[p(p+2q)]^r ≤ b(p+q)^{2r} is exactly b/B ≥ a^r. Then ⌈b²/B⌉/B ≥ (b/B)² ≥ a^{2r}: **the rounding is upward, the safe direction**. The slack is so large that even rounding down would remain valid for these numbers.

**Root test.** With y = q(p+q)/p², the strict integer test is exactly y^r (H/J)^{r−1} P/Q < 1. As h < H/J, limsup (y^m Z_m)^{r/m} < 1, so Σ y^m Z_m converges geometrically. Endpoint factors are uniform constants, hence Σ c_n x^n < ∞ at x = q/p, and μ ≤ p/q. The value of the left side is at most 0.999999994849766.

**Honeycomb input (§5).** I checked the vertex identity (2cos(7π/8) = −2cos(π/8), and 2cos(3π/2) = 0), the boundary coefficients, the padding of layer pieces to column crossings, the strictly decreasing widths in the bridge decomposition, and the lower direction 1/B_{T+1} − 1/B_T ≤ c/z. All hold. The upper direction alone proves the Kagome bound. The lower direction is needed only to identify the previous Kagome bound as exactly g(h).

**Numbers in §6.** The bracket of h, both radical residuals and both g(h) comparison integers reproduce exactly.

## 3. Independent recheck

`independent_saw_recheck.py` imports nothing from the candidate and uses only `int` and `Fraction`. It uses different models throughout: cube coordinates, sum-0/1 honeycomb triples with axis words, isometry groups found from Gram matrices (orders 8, 48, 12), and greedy canonical forms tested against the full group minimum.

| System | Rows | Claimed | Tightest ratio from the same vector | Upper decimal | Slack ≥ |
|---|---:|---|---|---:|---:|
| Square | 1,972,673 | 26785876447/10000000000 | 6566638282/2451530117 | 2.678587644697494 | 2.50e-12 |
| Cubic | 759,774 | 946853293/200000000 | 23671332324837/5000000000000 | 4.734266464967400 | 3.26e-11 |
| Triangular | 1,176,560 | 846994047/200000000 | 116786552436/27576711517 | 4.234970234359000 | 6.41e-10 |
| Honeycomb | 553,991 | 748243567/400000000 | 3920013443/2095581501 | 1.870608917443388 | 5.66e-11 |
| Spine, weighted | 553,991 | 18253858122229/10¹³ | 4945950549/2709537083 | 1.825385812222892 | 8e-15 |
| **Kagome μ** (same w, b, r, H/J) | – | 16033823/6250000 | – | 2.565411679140130 | 8.59e-10 |

The certificates are close to optimal for their policies, so no meaningful improvement is hidden in them.

Brute-force counts agree with the known sequences, and c_n ≤ (Aⁿ1)_∅ holds for every n tested. For Kagome I enumerated every walk through n = 11. The decomposition was injective, the per-spine polynomial bound held for every spine, and so did the coefficientwise bound (for example 12208 ≤ 18792 at n=9). The Hölder and tilted-sum inequalities hold exactly for m ≤ 18.

### R4 parity

| Program | `-I -B` | `-I -O -B` | `-I -B -W error` | stdout SHA-256 (all three) |
|---|---|---|---|---|
| `verify_saw_bounds.py` | 0 | 0 | 0 | `@@SHA_CAND@@` |
| `mutate_saw_bounds.py` | 0 | 0 | 0 | `@@SHA_MUT@@` |
| `independent_saw_recheck.py` | 0 | 0 | 0 | `@@SHA_IND@@` |

Entries are exit codes. Every stderr was empty. The first two hashes equal the shipped `verification.txt` and `mutation_audit.txt`. Source SHA-256 of my checker: `@@SHA_SRC@@`.

### Full output of the independent checker

```
@@IND_OUT@@
```

## 4. Candidate code audit

I read every line of both programs. Exact lengths, trailing bytes, truncated masks, a dropped tip, out-of-range bits, illegal chords, zero weights, capacity, unlisted or missing states, move counts, and JSON float, bool, string, duplicate, extra-field and trailing-data faults are all rejected. Duplicate vertices cannot be expressed, because a mask is a strictly increasing index set over distinct sites and the new tip is tested against all of them. I found no crafted `.keep` or `.v` that yields a false bound.

I ran 48 extra cases. Ten did not behave as first labelled, and I classified each:

| Case | Meaning |
|---|---|
| k=29 on the spine; contacts counted after shortening | Equivalent to the shipped rule (parity; and i+2 ≤ k) |
| Floor instead of ceiling; weight b for c=2; contacts capped at 1 | Still sound for these numbers |
| **Weight 0 for c=1; weight 0 for c=2** | **Unsound, accepted, output identical (F4)** |
| Two contacts reported for one; old tip counted; `total =` for `total +=` | Unsound and accepted by the inequalities, but the printed statistics change, so comparison with `verification.txt` catches them |

```
@@ADV_OUT@@
```

```
@@SURV_OUT@@
```

## 5. Prior art

**Confirmed from the papers' own text:** Pönitz–Tittmann 4.7387 at k=14; Clisby–Liang–Slade §7.2 calling the 4.7114 claim erroneous (the correct value by that method is 4.7626) and retaining 4.7387; Guttmann–Parviainen–Rechnitzer Theorem 8 with 2.5674465… for vertex SAWs on Kagome; Duminil-Copin–Smirnov Theorem 1; Tomar 105432502045487/39656386815908.

**Not confirmed at source:** Alm's 4.251419. The article is paywalled and the archived manuscript did not download. Hernandez v2 quotes the same number from the preprint of Alm's paper.

### Cubic and triangular: reproduced refutation

The competing bounds are unrefereed, so I did not take them on trust. I read Hernandez's second implementation (`auto_c.c`). Its transitions store only visited sites, forbid only stored sites, and finish with an exact 128-bit integer row check, so the same argument as in section 1 makes its bounds valid. I compiled and ran it:

```
@@Z3K16@@
```

```
@@TRI16@@
```

This used their code after review, not a checker of my own. I did not reproduce the k=18 values (4.7234085521 and 4.2169077015); they need about 230 million states each and are not needed for the conclusion.

Other public cubic claims, which I did not verify: McBee 4.73788 (2026-12-25), and open pull requests to `lefttosolve2/open-math-agents` at 4.72999248 (#219760), 4.7266912 (#245697), 4.71947 (#390775) and 4.71933 (#406271, 2026-12-29).

At equal memory k=14, this submission's policies are better than Hernandez's: 4.734266 against 4.734858 on cubic, and 4.234970 against 4.236749 on triangular. That is a legitimate, modest point to make in place of the record claim.

### Kagome

I found no upper bound below g(h) = 2.5674465…. Hernandez v2 (8 December 2026) uses g(h) as its Kagome upper bound in Table 2, and Remark 8 says that value is well below what its automaton reaches. Searches of Zenodo, arXiv, GitHub and the web through 30 December found nothing tighter. **N1 is justified as "best located"; N2 is not.** A search cannot exclude an unindexed posting.

## 6. Required changes before publication

1. Change cubic and triangular from N1 to **N0**, and rewrite the title claim, results table and opening paragraph to claim **one** improvement, Kagome.
2. Cite Hernandez v1 and v2, McBee and Qiu, and list the open GitHub claims as unverified. Credit Hernandez for the shared method.
3. Remove "No tighter value located" and "no later improvement of the published 4.7387". Refresh the lower bounds (F10).
4. Update or relabel the hard-coded thresholds in `validate()` (F6).

Recommended hardenings:

5. Check the contact weights against their definition at the point of use: `factor[c]*(p+q)**(2*r*c) >= B*(p*(p+2*q))**(r*c)` for c = 0, 1, 2. This kills both F4 survivors.
6. Add known-answer checks for (Aⁿ1)_∅ and weighted path sums, so that under-counting faults are caught.
7. Add the untested rejection paths of F5 to the mutation suite, and tighten thresholds to just below the exact optimum (F7).
8. Say that D ≤ C+4 is sharp, and print whether all rows are strict.

## Files

`independent_saw_recheck.py`, `run_parity.sh`, `run_candidate.sh`, `adversarial_candidate_tests.py`, `survivors_vs_output.py`, `build_verdict.py`, and `logs/`.
