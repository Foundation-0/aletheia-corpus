VERDICT: PASS_WITH_FIXES | P0: 0 | P1: 2 | P2: 1

# Independent delta-2 audit of Erdős Problem 36

The supplied calculations support all seven results. The eight specific repairs work on the original examples. Two new, independently reproduced errors in the verification formulas can pass a fresh R4 build. A third finding concerns the source assigned to one reported number. I found no false theorem or unsafe upper decimal in the supplied texts.

I used the prior verdict's severity convention for arithmetic mutations that defeat a claimed safeguard. Each distinct arithmetic defect counts once, including when two spellings of the edit give the same result. M, S, V and R denote the manuscript, study report, verifier and R4 runner. Line numbers refer to this snapshot.

## Findings requiring fixes

**P1-21. The bath test misses loss of the cosine charge.** At V673 I replaced `abs(a) + abs(b)` by `abs(b)` in the charge alone. All 106 checks passed with byte-identical stdout. A scratch `run_r4.py --write --jobs 2` exited 0 with all 199 named kills, empty stderr and a valid 7/7 manifest. Only the verifier digest changed in the receipt. V748–760 tests a constant, a ramp and a sine. All three have zero cosine coefficient.

The edit raises all 45 lower-tree cell sums. The largest change is below 3·10⁻²⁴, while the smallest original bath slack exceeds 1.63·10⁻⁸. A separate analytic example proves that the changed formula can actually point the wrong way.

* Take 256 cells, ms = S = [2], zero u, p, q, z and c, and g = [0, −2³⁰, 0] in stored units. Then λ − Φ = cos(πx). The selected 128 cells exactly cover [−1/2, 1/2]. The positive-part integral is 2/π.
* With I = V.PI = 3982441812995697363688351113952, the mutant returns 2¹⁰¹/I. This exceeds 2/π since I·2⁶⁰ < FINE_PI ≤ π·2¹⁶⁰. The original returns 2¹⁰¹/I − 128·2⁻⁸⁶.
* Add this exact comparison to `bath_floor_exact` and target it with the cosine-only omission. I ran the comparison separately. It passes on the original and fails on the mutant.

**P1-22. Zero-centred tests miss a wrong displacement in the moment allowance.** At V719 replacing `abs(t - Q(c, 1 << COEF))` by `abs(t)` passed all 106 checks with identical stdout. That spelling removes the replacement site for supplied mutant 187, making it invalid. I also tested the equivalent single insertion `c = 0` immediately inside the V718 loop. It preserves every replacement site and passed a full scratch R4 write with 199 kills, empty stderr and 7/7 hashes. Only the verifier digest changed in the receipt. All centres at V733–745 are zero.

For g = 0, w = 1, c = 1/2, computed t = 0 and ε = 2⁻⁸⁰, a true coordinate of −ε changes the penalty by ε + ε². The mutant allows only ε². I also tested the three-coordinate version with weights (0,1,1), centre (0,1/2,0) and all computed coordinates and slopes zero. The mutant allows 2ε², still insufficient. The original gives ε + 2ε². Against the prescribed allowance the edit undercharges 104 of 225 sample comparisons, 10 of 45 best-witness comparisons and 7 of 19 wall averages. Add a nonzero-centre case to `allowance_exact`. I verified that it distinguishes both spellings.

**P2-09. The cited threshold at M223 is checked against the study's own result.** R145 assigns Sonny's |h| < 0.006 to `{hull_e:up 3}`. R42 supplies 3/512 from the study's localisation hull. The [registry, Son2026b](https://teorth.github.io/optimizationproblems/constants/1b.html) does report 0.006. The digits are right, but the source link promised at M246 is wrong. Reserve `hull_e` for the study and give this statement its own `source [6]` entry, 6/1000 with relation `is 3`. I tested that change in memory. The gate returned zero errors, 157 values and 522 refused changes.

## Requested closures

| Item | Independent result |
|---|---|
| P1-16 | The requested sign flip at V679, called F06 in the request and F07 in the prior verdict, failed the named lower check alone, 1/106. For the unit integrand the result changed from 2 − 2⁻⁵⁷ to 2 + 2⁻⁵⁷. The ramp and sine offsets also reversed, from −2⁻⁵⁸ and −8388609/2⁸⁰ respectively. The prior F06 left-child gap of relative size 2⁻⁴⁸ failed all three joins and the retained hull, 4/106. See P1-21 for the distinct cosine omission. |
| P1-17 | Negating the radius at V1521 failed the wall guard, 1/106. Negating V369 also failed the allowance check, 2/106. For ε = 64·2⁻⁸⁶ I checked each coordinate on both sides. At displacement 10⁻⁷ − ε/2 both flags were false, at 10⁻⁷ − 2ε both were true. Reversing just the centre or face error sign at V768 or V769 made the corresponding flag incorrectly true and failed the suite. Negative, zero and slightly undersized radii failed the separate guard. V777 short-circuits on a bad radius, so I exercised the boundary calls separately. |
| P1-18 | V428 with `sign * (total + 1024)` failed both algebraic and rotation checks, 2/106. V433 with +257 failed the algebraic check, 1/106. V443–462 checks the axes, eight signed half-values and nine isolated quadratic roots. The largest difference from V465–478 across the 32768 table entries was 14 units. My separate rotation gave a maximum error below 13.282 units at scale 2¹⁶⁰. |
| P1-19 | Adding 3 after selection at V408 and separately returning `high.__ceil__() + 2` at V405 each failed both tables and enclosures, 2/106. V436–440 compares the consumed integer to rational Machin bounds. Independently, 110 terms per arctangent in π = 12 atan(1/4) + 4 atan(5/99), bounded by the next terms, gave 0.16258536652 < π·2¹⁶⁰ − P < 0.16258536653. |
| P1-20 | F13 and every requested new decimal edit were cleanly refused in fresh builds. The report's two untouched copies of 0.380882362 did not rescue S26. The statement tests work. P2-09 concerns one source assignment. |
| P2-06 | M20,169,182,253 and S15,60 place the strict n = 5 comparison on maxₖ 𝔼Mₖ. The PSD witness allows 111089/70000 < 27/17. The triple lower bound and attained value are 27/17. M20,182 and S15 expressly limit the comparison to objectives. |
| P2-07 | M220 calls 0.3809268534330870 a reported upper bound with μ strictly below it. M220 cites [3, 4] for 1996 and attributes the prefix to [4]. S27–28 distinguish the prefix and the reported 2016 bound. S22 directs readers to Section 7 for the citations, so S27 does not repeat the two reference numbers inline. |
| P2-08 | V714–730 sums (\|γ\| + 2\|w\|\|t−c\|)ε + \|w\|ε² and weights it by the same shares as the penalties. V1338,1344–1347 and V1527–1540 use the lower endpoint for slack and the upper endpoint for tightness. M115,213,240 and S48 describe the propagation correctly. P1-22 concerns regression protection. |

All verifier trials above ran as separate `python3 -I -B verify_erdos36.py --jobs 2` processes on scratch copies. Rejections exited 1 with a named FAIL, a FAILED summary and empty stderr. I independently constructed the edits without the supplied mutation driver.

## Text and additional adversarial trials

Each row below used a single change and `python3 -I -B run_r4.py --write --jobs 2` on a fresh copy with the old receipt and manifest removed. All exited 1 with empty stderr and created neither file.

| Place | Change | Rejection |
|---|---|---|
| S26 | 0.380882362 → 0.380882360 | side, upper |
| S29 and separately M220 | Georgiev 0.380924 → 0.380923 and → 0.380922 respectively | value, georgiev |
| M222 | Sonny 0.3806434808813632 → 0.3806434808813631 | value, sonny |
| S27 and separately M220 | 1996 upper 0.382003 → 0.382002, leaving the prefix alone | side, haugland_1996 |
| M220 | Reverse the 2016 inequality | presence and unassigned |
| S13 | 0.380907440 → 0.38090744 | precision |
| M246 | Append a claim μ < 0.3801 | unassigned |
| S45 | 106 → 105 checks | total disagrees |

The exact F13 output was

```
FAIL: STUDY_REPORT.md: side: 0.380882360 for upper in '| This study | {lower:is 4} | {upper:up 9} |'
```

I reconstructed the expected tokens by integer division from the source assignments. M has 115 values in 73 patterns and S has 42 in 19. The 522 trials comprise 314 neighbouring values, 107 extra digits, 92 statement removals, eight additions and F13. Separately I moved each of the 157 numbers by two last-place units or two numerator units, choosing the unsafe direction for rounded bounds. Each produced exactly the expected side or value error. Counts are checked separately at R453–458.

Beyond P1-21 and P1-22, I changed the reflected half of the fine table by +257, the selected π by +1, the wall radius by −2⁻¹²⁵, the sine by `top % bottom`, and the allowance weights from shares to squared shares. Each failed its relevant check. Changing only V768 from < to ≤ survived the 106 checks. At displacement 10⁻⁷ − ε the pair became (true, false) instead of (false, false). The independent strict face condition still rejects the point, and actual moment errors are strictly smaller than ε. I count this as redundant coverage worth strengthening, with no separate incorrect acceptance. I tested an exact tie probe that detects it.

## Regression and independent mathematics

* **P1-01 and P1-02.** M19–21,160,190–215 and S16,33–41 require one convex set containing the relevant graph points. They preserve case splits and distinguish the average from an admissible witness for μ. Finite convex combinations suffice. The upper decimals round outwards and the expansions at M123,127,192 agree with integer division.
* **P1-03 through P1-15.** I independently replayed the thirteen prior edits in order. The failed-check counts were 2, 2, 1, 3, 1, 1, 1, 1, 3, 2, 2, 4, 7. All exited 1 with empty stderr. The support, duplicate certificate and unknown dual kind failed during the six input checks. The other ten ran all 106. These cover the vertex sign, odd-mode charge, primitive allowance, even witness, PSD pivot, wall centre and weights, localisation threshold, right-child gap and truncated mass domain.
* **P2-01 through P2-05.** I checked expansions, scales, error directions, credits and provisional language. Escaped duplicate key, Boolean denominator, repeated reversal orbit, zero denominator and shortened centre array all failed cleanly. AST inspection found no executable assert, inexact numeric literal, float or complex name, or true division in the three programs. Both JSON files parsed with duplicate, fractional and nonfinite numbers refused. I found no host paths or private preparation identifiers in the study prose. The snapshot cannot establish how searches were conducted or prove priority.
* **Analytic replay.** Substitution u = x + t gives the two moment signs in M53–54. Completing the squares leaves nonnegative off-branch remainders because pₘ ≤ 0 there. The mass-one constraint yields the bath inequality. The finite minimum positive margin and common upper mass bound justify strict separation before the infimum. The shared-face recursion consumed every tree and used every certificate.
* **Numerical replay.** I rebuilt the linear forms from the JSON and independently bounded positive parts on a grid of width 2⁻¹⁵ with adaptive bisection, 32 decimal coefficient places, curvature factor 5/2, primitive differences and clipped raised endpoints. The rotation used 10⁷⁶ units and 15 sine and cosine terms for π/65536. After 131072 steps its residual was (−61990, −116093) units. The omitted series terms, π bracket and accumulated integer rounding are below 10⁻⁶⁸ in the table. With fewer than 50 wave coefficients of total magnitude below 1000, 10⁻²⁶ per value or primitive endpoint covers the coefficient floors and divisions. The largest stored certificate integer in absolute value was 2916283449 < 2³².

| Tree | Certificates | Resolved / retained | Independent margin exceeds | Supplied margin exceeds |
|---|---:|---:|---:|---:|
| Lower | 45 | 203 / 0 | 0.000000248078 | 0.000000242998 |
| Zero cosine | 5 | 6 / 0 | 0.00153165624 | 0.00153165424 |
| Localisation | 19 | 118 / 92 | 0.000000539442 | 0.000000537259 |

The 92 retained boxes give exactly the three intervals at M100. All upper masses were below 1.000001. A separate cell rotation check, including all 24 modes at 256 cells, gave maximum error below 0.000600 times 2⁻⁸⁶. I recomputed the two diagnostic endpoints for 225 sample cases, 45 best-witness cases and 19 wall averages. The minimum lower endpoints exceeded 0.08211805, 0.0002430515 and 0.0001360714 respectively. The smallest best-witness upper endpoint was below 0.000243052. The largest allowance was below 4.088·10⁻²³.

Direct signed-lag sums recovered the exact M123,127,192 fractions at −246, ±44 and ±2 respectively. The 1200-step witness has 819 of 2399 shifts within 10⁻⁷, reflected difference 24239131713/68719476736 and excess over the quoted public upper decimal above 2.75·10⁻⁵. The least individual wall maximum is 30107555103851/70368744177664. All 30 rows are legal. Including uncertainty, coordinate deviations are below 2.05·10⁻⁸, 3.37·10⁻⁸ and 2.85·10⁻⁸. Each orientation receives its row weight divided by 2·10⁷.

Enumeration by absolute pair distance gave equal primal and dual values 3/4, 1, 47/36, 27/17, 411/218, 991/452 and 2333/936. The plain pair objectives are 13/10, 19/12 and 15/8. The PSD example has nine positive pivots, last pivot zero and least triple slack −1287/35000. Expanding the printed n = 5 multipliers on reversal orbits gives 27/17 − ω + (2/51)x₀₉ + (2/17)x₁₈ ≤ 0. The n = 6 triple example attains 111/59 < 411/218.

I checked the [Haugland paper](https://arxiv.org/pdf/1609.08000) and summed the 51 stated heights over all lags. The reported decimal exceeds the exact maximum by 4311178764930077/170000000000000000000000000000000. The earlier prefix places the 1996 value in [0.382002, 0.382003). [Georgiev and coauthors](https://arxiv.org/html/2511.02864v1), [White](https://arxiv.org/pdf/2201.05704), [MathWorld](https://mathworld.wolfram.com/MinimumOverlapProblem.html) and the [public registry](https://teorth.github.io/optimizationproblems/constants/1b.html) support the quoted comparisons, including Sonny's strict ceiling. The registry contains stronger entries too. I checked the cited entries and their rounding without reproducing the external searches or authenticating a historical version of the site.

## Custody and replay

The snapshot replay under Python 3.14.8 exited 0. The command and exact output were

```
CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check --jobs 2
R4 PASS: 106 checks, 199 mutants killed, 3 modes, 32 usage tests, 157 printed values, 522 text changes refused
```

The receipt matched byte for byte. All three verifier modes produced stdout SHA-256 `f8eb5b9429bd45832b1ac5ad37927522b872064300dda83f99575ec55aecb69a`. The mutator output digest was `6dd5ed7a3aae529710b7516c2b2accb343e576b96669297dfb4cf23d42e146b6`. There were zero survivors, misattributions, exception-only results or invalid entries in that supplied run. I checked unique replacement sites and named targets for all 199 entries. They cover 106 checks in 14 groups and represent 188 distinct replacement pairs, since some edits target multiple checks. The 24 review entries represent 17 distinct edits.

* Before and after testing, `sha256sum -c SHA256SUMS.txt` gave 7/7 OK. The bytecode search returned zero paths both times.
* The unchanged certificate matches the supplied immutable SHA-256 `84a6e2f584bb0e1ed5739ed8451238701512c8958b706076e2aa4be7a6f9a401`. This is a digest comparison. No separate prior certificate file was supplied.
* The six receipt source entries agree exactly with the manifest. The seventh entry authenticates the receipt at `ff3881b8bd0a3538b479040f4b511dd51f9a5426af592d84a139cee6d1688eae`. The manifest digest before and after was `095e35b1256e157c0cdc30162a4d51c188afaaa4870dad1d1d2156d1262a9327`, matching the summary's renamed-copy digest. Its other receipt and manifest hashes do not describe this copy.
* All local trials used CPU only. I removed `/tmp/audit_e36_delta2/` completely and verified its absence before writing this verdict. No snapshot file was changed.

**Bottom line.** Retain the mathematical results. Add the cosine-only and nonzero-centre controls, correct the M223 source assignment and replay R4 before claiming full verification closure.
