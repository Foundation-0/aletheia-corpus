VERDICT: PASS_WITH_FIXES | P0:0 | P1:2 | P2:0

# Independent delta-3 review of Erdős Problem 36

**2 open findings.** The precise P1-21 and P1-22 edits are caught, and P2-09 is closed. Two new arithmetic errors survive fresh R4 builds. Both affect diagnostic bounds. The original formulas are correct, and the independent calculations support all seven results. I use the prior review's P1 severity for a demonstrably unsound arithmetic change that passes a fresh build.

## Open findings

| ID | One change in `verify_erdos36.py` | Consequence |
|---|---|---|
| P1-23 | At line 673 append `if a + b` to the charge generator after `zip(cosines, sines, strict=True)`. | Opposite nonzero coefficients receive zero charge. The four analytic cases isolate the two waves. None tests their simultaneous presence. |
| P1-24 | Insert `c = -c` immediately inside the loop at line 718. | The allowance uses the magnitude of t+c. In every hand case either t or c is zero, so the sign is invisible. This undercharges 3 of the 225 sample comparisons relative to the prescribed formula. |

Each edit alone gave `VERIFIED: 106 checks, 0 failed` with byte-identical stdout and the full R4 PASS line below on a fresh `--write`. Both exited 0 with empty stderr, generated 7/7 valid hashes and changed only the verifier digest in the receipt. An existing receipt detects the file change.

**P1-23 counterexample and fix.** Let I be the stored PI, A = 2¹⁰¹/I and δ = 2⁻⁸⁶. In the new cosine case below, change the stored λ to −2³⁰ and g to [0, −2³⁰, 2³⁰]. Then λ − Φ = cos(πx) − sin(πx) − 1 is positive precisely on (−½, 0). Midpoints select cells 64 through 127, indexed from zero. The exact positive-part integral is 2/π − ½. The tabulated endpoint differences telescope, with the two quarter-turn errors cancelling. The mutant returns A − ½ **above** the integral. The correct return is A − ½ − 128δ, since 64 cells each cost 2δ. No lower-tree coefficient pair has this exact nonzero cancellation. Separately replacing the sum of magnitudes by `abs(a + b)` raised all 45 floors and passed the verifier, but R4 refused that spelling because mutant 200 lost its replacement site.

**P1-24 counterexample and fix.** Take g = 0, w = 1, c = ½, t = −½ and ε = 2⁻⁸⁰. Moving t to t − ε changes (t − c)² by (1 + ε)² − 1 = 2ε + ε². The mutant allows only ε².

Add these exact cases and both named mutations. I tested the added comparisons on copies. The original lower group passed with both added checks. Each check rejected its target error, including both P1-23 spellings. No change to the certificate is indicated.

## 1. Custody

| Check | Result before and after testing |
|---|---|
| `sha256sum -c SHA256SUMS.txt` | 7/7 OK both times, exact output below |
| `find . -name __pycache__ -o -name "*.pyc" \| wc -l` | `0` both times |
| Certificate SHA-256 | `84a6e2f584bb0e1ed5739ed8451238701512c8958b706076e2aa4be7a6f9a401` matches the immutable digest |
| Receipt SHA-256 | `14d42b66933e7cf762efe5494b32fd00f35ac4a687c2b3673a2cd09afafb8cc7` matches the manifest's receipt entry. Its six source hashes match the other six entries. |
| Manifest SHA-256 | `cc99a1b3818b86b4f9a048bb06dd200df6ea9f3952fbb9cda2bc50266c9002e9` matches the summary's renamed copy. Its other receipt and manifest hashes do not describe this bundle. |

```text
MANUSCRIPT.md: OK
R4_RECEIPT.json: OK
STUDY_REPORT.md: OK
erdos36_certificates.json: OK
mutate_erdos36.py: OK
run_r4.py: OK
verify_erdos36.py: OK
```

The clean scratch rebuild matched the entire snapshot byte for byte. I removed `/tmp/audit_e36_delta3/` and verified its absence before writing this verdict. The prior certificate and prose files were unavailable for direct comparison. The supplied digest establishes certificate continuity. The claim that only the mutant count changed in the prose cannot be verified historically from this bundle.

## 2. Independent replay

Python 3.14.8, CPU only. The snapshot command exited 0 with empty stderr. The clean scratch `--write` printed the same line.

```text
CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check --jobs 2
R4 PASS: 106 checks, 202 mutants killed, 3 modes, 32 usage tests, 157 printed values, 522 text changes refused
```

| Independent output checks | Result |
|---|---|
| Verifier stdout in all three modes and standalone | `e9a5e13d06a74ba5e27de2b78639e5fbf05337a21e111f606421d8bd8a78ab79` |
| Standalone mutator stdout | `971c5d0927a8bfc9c074d36eb105a18b7b36b0ed5858bbc69e99cb392448cfc6` |
| Replacement and attribution audit | All 202 entries have one site and one unique target within their group. All 106 checks in 14 groups are covered, with 191 distinct edits. |

## 3. Targeted closures

**P1-21.** At lines 768–772, ms = S = [2], g = [0, −2³⁰, 0], all other inputs zero. The scaled cosine coefficient is 2⁶⁰, with no rounding charge. Of 256 cells, indices 64–191 cover [−½, ½]. Their cosine moments telescope to A before charging. With 100 alternating terms per arctangent and the next term bounding the remainder in π = 12 atan(1/4) + 4 atan(5/99), I independently obtained

```text
I = 3982441812995697363688351113952
P = floor(π·2^160) = 4591442807048218921384805199743311128454155024418
A − 128δ < 2^161/(P + 2) < 2/π < A
```

**P1-22.** At lines 742–746, t = 0, c = ½. The change at −ε is (½ + ε)² − ¼ = ε + ε². Weights (0,1,1) and centres (0,½,0) add one more ε². Both exact returns matched. Each zero-centre mutation returned only ε² and 2ε² respectively when called directly.

| Single edit on a fresh copy | Standalone verifier result |
|---|---|
| 200, drop `abs(a)` from the charge | Only the four-integral check failed |
| 201, substitute `abs(t)`, and separately 202, insert `c = 0` | Only the hand allowance check failed in each run |
| Change 128 to 127 in the expected charge | Only the four-integral check failed |
| Reverse the tabulated sine contribution at line 682 | Only the all-certificate cell-sum check failed |
| Subtract the quadratic allowance at line 719 | Only the hand allowance check failed |

All six `python3 -I -B verify_erdos36.py --jobs 2` runs exited 1 with empty stderr and `FAILED: 106 checks, 1 failed`. Fresh R4 writes on the three original edits also exited 1 with empty stderr and created neither output file. The independently edited sources matched mutations 200–202 exactly. The distinct verifier failure lines and the unmodified mutator's final four lines were

```text
FAIL [lower] lower bound: this sum stays below four known integrals by exactly the full charge of the chosen cells
FAIL [lower] lower bound: the allowance for the errors of the moments has the exact value in cases calculated by hand
FAIL [lower] lower bound: the integral of (lam - Phi)_+ is within 10^-5 of a sum over cells with all errors charged, for every certificate

killed [F] lower: lower bound: this sum stays below (mutant 200, 1)
killed [F] lower: lower bound: the allowance for the errors (mutant 201, 1)
killed [F] lower: lower bound: the allowance for the errors (mutant 202, 1)
202 killed, 0 survived, 0 misattributed, 0 exception-only, 0 invalid; 202 mutants
```

**P2-09.** Runner lines 65 and 146 use `sonny_h`, 6/1000, `source [6]`, `is 3`. The [registry entry Son2026b](https://teorth.github.io/optimizationproblems/constants/1b.html) reports the strict 0.006 threshold. Line 42 assigns 3/512 = 0.005859375 to `hull_e`. Changing each source alone flagged respectively one Sonny occurrence and five study occurrences, with no crossover.

Single edits at manuscript lines 223 and 98 gave these exact outputs on separate `python3 -I -B run_r4.py --write --jobs 2` runs. Both exited 1 with empty stderr and no receipt or manifest. Changing the exact hull to 4/512 and the report tolerance to 0.007 separately gave value and precision errors.

```text
FAIL: MANUSCRIPT.md: value: 0.005 for sonny_h in 'The same author announces |h| < {sonny_h:is 3} for a first'
FAIL: MANUSCRIPT.md: side: 0.005 for hull_e in '0 ≤ E ≤ {hull_e:up 3}, {hull_a0:down 3} ≤ a₂ ≤ {hull_a1:up 3}, −{hull_b0:up 4} ≤ b₂ ≤ {hull_b1:up 3}.'
```

## 4. Regression and consistency

| Scope | Independent evidence |
|---|---|
| P1-01–02 | Both texts preserve the single convex set hypothesis, case exceptions and distinction between an averaged overlap and a witness for μ. Direct signed-lag maxima recovered the exact fractions at manuscript lines 123, 127 and 192 at −246, ±44 and ±2. Expansions and outward bounds agree. |
| P1-03–15 | Replayed all 13 earlier changes separately. Failed-check counts in order were 2, 2, 1, 3, 1, 1, 1, 1, 3, 2, 2, 4, 7. All exited 1 cleanly. |
| P1-16–19 | Reversing the charge, negating the wall radius, adding 1024 to the fine cosine and changing π selection failed 1, 1, 2 and 2 checks. All six wall directions passed the strict boundary probes. Independent rotations put the maximum fine-table error below 13.282 units. |
| P1-20 | Rebuilt all 115 manuscript and 42 report tokens by integer division. All 157 additional two-unit edits failed for the expected reason. The 522 trials comprise 314 neighbours, 107 extra digits, 92 removals, eight additions and F13. The gate refused F13, edits to the reported bounds, a reversed inequality and a missing decimal place. |
| P2-01–05 and hygiene | Independently parsed both JSON files with duplicate and noninteger number rejection. Seven malformed inputs failed cleanly. Standard-library imports only, no executable asserts, float or complex arithmetic, true division, private study IDs or host paths found. Search provenance and priority cannot be inferred. |
| P2-06 | Set enumeration reproduced all seven primal and dual values. The n = 5 PSD example has nine positive pivots and one zero. The printed multipliers give 27/17 − ω + (2/51)x₀₉ + (2/17)x₁₈ ≤ 0. Both texts compare objectives. The n = 6 triple example gives 111/59 < 411/218. |
| P2-07 | [Haugland](https://arxiv.org/pdf/1609.08000) gives the earlier prefix. His 51 heights yield a maximum strictly below the reported 2016 decimal. [White](https://arxiv.org/pdf/2201.05704), [Georgiev et al.](https://arxiv.org/html/2511.02864v1), [MathWorld](https://mathworld.wolfram.com/MinimumOverlapProblem.html) and the [registry](https://teorth.github.io/optimizationproblems/constants/1b.html) support the quoted entries. The live registry also has stronger entries. I did not authenticate a historical page version. |
| P2-08 | Recomputed both endpoints for 225 sample, 45 best-witness and 19 wall comparisons with the same shares. Minimum lower endpoints exceeded 0.08211805, 0.0002430515 and 0.0001360714. The smallest best-witness upper endpoint was below 0.000243052. |
| Totals | Manuscript line 244 and report line 45 both say 202, with no stale 199. The 24 kind-A rows represent 17 distinct earlier edits. The final three are kind F. |

I independently rebuilt the linear forms and split trees from the JSON. I bounded positive parts using 240-bit rotations, 130-bit coefficient scaling, curvature factor 5/2, primitive differences and raised chords down to width 2⁻¹⁵. The exact hull agrees with manuscript line 100. All 69 certificates were used, with positive margins and upper masses below 1.000001.

| Tree | Certificates | Resolved / retained | Independent minimum exceeds | Supplied minimum exceeds |
|---|---:|---:|---:|---:|
| Lower | 45 | 203 / 0 | 0.000000248078 | 0.000000242998 |
| Zero cosine | 5 | 6 / 0 | 0.00153165624 | 0.00153165424 |
| Localisation | 19 | 118 / 92 | 0.000000539442 | 0.000000537259 |
