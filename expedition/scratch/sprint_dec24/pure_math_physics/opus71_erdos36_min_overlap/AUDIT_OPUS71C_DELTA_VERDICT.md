VERDICT: PASS_WITH_FIXES
P0: 0 | P1: 5 | P2: 3

# Independent delta re-audit of Erdős Problem 36

All 13 previous verifier survivors now exit 1 cleanly on the intended safeguards. The supplied R4 replay passes. I recovered the seven numerical results independently and found no downward truncation in the supplied upper bounds. I would retain the mathematics and require fixes to the verification claims before signing off on full closure.

Four of twelve new verifier mutations passed all 96 checks with byte-identical output. A thirteenth fresh mutation understated a bound in the report and passed the runner's text checks and a complete fresh R4 build in scratch space. Each survivor counts as one P1. The three P2 findings concern precision of the prose and diagnostic checks. The inconsistent manifest digest in the external repair summary is recorded separately under custody. It is outside the seven-file study.

## Prior findings and independent replay

M denotes MANUSCRIPT.md, S denotes STUDY_REPORT.md, V denotes verify_erdos36.py and R denotes run_r4.py. Locations refer to the supplied revision. In the last column, a count such as 2/96 means two false checks among 96 executed. Each P1-03 through P1-15 row reports a separate run of the complete verifier. The original trial number is in parentheses.

| Prior item | Disposition | Evidence and observed rejection |
|---|---|---|
| P1-01 | Closed | M1,21,160,190–215 and S16,31–39 quantify over one convex set containing every indicated graph point throughout B. They allow boundary splits, exact triples and nonconvex methods, and disclaim exact hull infima. V1385–1400 averages deviations over both orientations of each row. |
| P1-02 | Quoted values fixed. Gate partially open | M25,123–127,144,192,220–222 and S3,13,22–29 round safely. The old unauthenticated fraction is gone. V1272–1286 and R32–46,95–136 catch the original short truncations. Fresh F13 shows the remaining gap, counted once as P1-20. |
| P1-03 (02) | Closed | V638 changed the vertex condition from negative to positive weight. Lower and localisation clamped minima failed, 2/96. |
| P1-04 (03) | Closed | V573 added zero instead of four per odd mode. The independent coefficient budget at V1168 failed, 1/96. |
| P1-05 (04) | Closed | V498 replaced the entire 8·size·runs allowance with zero. Interval enclosure comparison at V1091–1093,1125 failed, 1/96. |
| P1-06 (05) | Closed | Added 10⁷ at even indices 16 and −17 and subtracted it at 17 and −18. The even maximum, rounding and expansion checks failed, 3/96. Direct maximum became 9209780675990367011367031/24178516392292583494123520 at ±10. |
| P1-07 (06) | Closed | Appended eight ones to the first n=2 support. Mixture input validation failed, 1/6. V135–147,1295–1299 enforce cardinality, order, range and valid masks. |
| P1-08 (07) | Closed | Appended antisymmetric certificate 0 again. Certificate input validation failed, 1/6. V106–121,1236 check count, distinctness and usage. |
| P1-09 (08) | Closed | Changed the final n=5 triple dual kind from m to slope. Pair input validation failed, 1/6. The generic orbit label covers this section. The actual rejection is the kind test at V168–173,185. V862,886–893 also reject unknown rows. |
| P1-10 (09) | Closed | V829 rejected pivots only below −1. Elimination regression matrices failed, 1/96. The first negative control is [−1/2]. |
| P1-11 (10) | Closed | Changed the a₂ centre to 0.3898440. Proximity and literal faces failed at V1394–1395, 2/96. |
| P1-12 (11) | Closed | Increased wall weight 0 by one. Total and exact mean maximum failed, 2/96. |
| P1-13 (12) | Closed | Set LOCAL to 380885/1000000. Literal threshold and smallest margin failed, 2/96. |
| P1-14 (17) | Closed | V677 started the right child at mid+(hi−mid)/2²⁵. All three common-face checks and the retained hull failed, 4/96. |
| P1-15 (18) | Closed | V600 integrated ψ₊ over [−1,2]. Whole mass, one-sided tails, V and all three minimum margins failed, 6/96. |
| P2-01 | Closed | All three fractions at M123,127,192 give exactly the printed digits by integer division. See below. |
| P2-02 | Requested corrections present | M104–117 documents scales and coefficient limits. V615–625 subtracts both errors on each chosen cell. V1379–1384 expands distances from the centre and reduces available face clearance. F07–F10 expose missing regression protection. See also the separate diagnostic issue P2-08. |
| P2-03 | Closed | M220,264 credit the four authors. Study prose contains none of the prior system, preparation or internal axis labels. Reproduction commands and bibliographic identifiers remain. |
| P2-04 | Closed for attribution | S4 says “provisionally identified results”. M23,25,219–220,264–265 and S18,27–29 qualify novelty and credit Wetch via MathWorld. Sources and limits of authentication appear below. |
| P2-05 | Closed | V48–197,785–805,941–971,1419–1425 reject duplicate keys, inexact numbers, non-integer numeric fields including Booleans, malformed parallel arrays, unknown modes, missing or repeated pair orbits and nonpositive or unreduced denominators. The triple flag is explicitly Boolean. Diagonal exclusion, construction and feasibility are checked separately. See F01–F05. |

I made separate copies of the verifier and JSON under a private directory in /tmp. I reconstructed the prior edits from the prior verdict, without using the supplied mutation driver to apply or score them. For the five prior data edits I changed the object immediately after strict parsing in each call to load. For each source edit I required a unique replacement site. Each process ran `python3 -I -B verify_erdos36.py --jobs 2` in its own directory. All 13 returned 1, printed a FAIL line and a FAILED summary, and had zero stderr bytes. Input failures intentionally skip dependent groups. No exception or digest mismatch was counted as a kill.

## Fresh adversarial tests

All twelve verifier tests used the same full command, with a fresh baseline for each trial. F01–F05 changed the file itself. Indices are zero based. Stderr was empty in all twelve.

| Test | Edit | Observed result |
|---|---|---|
| F01 | Insert a second lower S key using the escaped spelling `\u0053` | Exit 1, duplicate key, 1/1 |
| F02 | Set the denominator of mixtures[0].dual[2] to JSON true, numerically equal to 1 under loose typing | Exit 1, mixture input, 1/6 |
| F03 | Replace pairs[2].x[1] indices by [8,9], duplicating the orbit of [0,1] without changing length | Exit 1, pair input, 1/6 |
| F04 | Zero the denominator of pairs[3].mu[5] | Exit 1, pair input, 1/6 |
| F05 | Remove the last centre coordinate from antisymmetric certificate 4 | Exit 1, certificate input, 1/6 |
| F06 | End every left child at mid−(mid−lo)/2⁴⁸ | Exit 1, three face joins and retained hull, 4/96 |
| F07 | V621 change −charge to +charge | **Exit 0, 96/96, P1-16** |
| F08 | V1379 negate n·MOMENT_ERROR | **Exit 0, 96/96, P1-17** |
| F09 | V420 return `sign * (total + 1024)` in fine_cos | **Exit 0, 96/96, P1-18** |
| F10 | V397 return `high.__ceil__() + 2` in fine_pi | **Exit 0, 96/96, P1-19** |
| F11 | V544 omit rise on both clipped edge endpoints | Exit 1, positive-part benchmark, 1/96 |
| F12 | V1116 use top+n in place of top−n in the fine sine reference | Exit 1, independent cell moments, 1/96 |
| F13 | S26 alone change the study upper comparator from 0.380882362 to 0.380882360 | **Text gate returned no errors. Scratch R4 build exited 0, P1-20** |

### Required fixes

**P1-16 — Bath lower bound can point upward.** The slack test at V1217–1219 tolerates the wrong sign. I reproduced an actual violation in the mutant with one odd mode, all Fourier coefficients, centres, slopes and other polynomial coefficients zero, λ=1 and 256 cells. The integral is exactly 2. The original returns 2−2⁻⁵⁷ and the mutant returns 2+2⁻⁵⁷. Add this analytic case and require the full charge on the selected cells. The shipped lower-tree bath gaps are between 1.63·10⁻⁸ and 4.70·10⁻⁶, far too large to resolve this sign by testing nonnegativity alone.

**P1-17 — Inward wall errors pass.** A negative radius simultaneously makes the centre test easier and increases face clearance. Extract the proximity calculation and test a displacement 10⁻⁷−ε/2 with ε=64·2⁻⁸⁶. With uncertainty ε this must fail both strict comparisons. Independently require the radius to be at least the positive accumulated error. The actual 30 rows have ample clearance.

**P1-18 — The reference cosine can violate its own radius.** In F09, fine_cos(0,1)−2¹⁶⁰ was exactly 1024, four times the nominal radius. Coarse comparisons at 80 bits and cell tests at 2⁻⁸⁶ cannot resolve that defect. Add exact axis values, rational cosine cases such as 1/3 of a half-turn, and a check at the working precision of the reference. V449 uses the 256-unit premise directly.

**P1-19 — The lower endpoint for π is not checked after selection.** F10 increased FINE_PI by three. It exceeds π·2¹⁶⁰, violating V393 even though the width test at V395 passed. Check the returned P against independently computed rational endpoints with P ≤ low ≤ high < P+2. Apply this to the value actually consumed by the coefficient and primitive comparisons.

**P1-20 — Incorrect study upper bound can be certified in print.** The altered S26 value is strictly below the exact 1200-step maximum. R130 finds the good number elsewhere in the report. R100 only checks a difference smaller than one last-place unit, and this discrepancy exceeds one unit. I verified that `gate()` returned an empty list both before and after the change. In a separate /tmp study copy, `python3 -I -B run_r4.py --write --jobs 2` then passed all 96 checks, 172 mutants, three modes and 32 usage tests, and its new manifest verified 7/7. The supplied immutable manifest would detect the changed file. The failure is in validating a new release. Parse and validate each bound in its own row or statement against its assigned rational or attributed source. Check direction, precision and presence separately. R35–37 also omit the Georgiev and Sonny numbers and encode the 1996 prefix as one spelling. Narrow the blanket claim at M246 until coverage is complete.

### Secondary findings

**P2-06 — Specify the objective in the Theorem 6 summary.** M20 says pair conditions with PSD covariance are strictly weaker than triple conditions. M169 proves a strict comparison of objective bounds. As feasible-set inclusion the summary is false. Label ten indices by five signs and their opposites, with reversal exchanging opposites. Form R from a 5×5 block A with diagonal 1 and off-diagonal −1/3, extending by R(−i,j)=−R(i,j) and R(−i,−j)=R(i,j). Put X=(J+R)/4, where J is all ones. Opposite columns cancel in R, so X has row sums 5/2 and diagonal 1/2. For three different underlying indices, all three signed correlations have magnitude 1/3, so each facet expression 1±r₁±r₂±r₃ is nonnegative. With an opposite pair the two other correlations cancel or give a slack of 2±2r. I checked the pair conditions and obtained minimum triple slack zero. Yet the covariance quadratic form on the indicator of the first five indices is −5/12. The supplied PSD witness violates a triple facet in the other direction. State that triples give a strictly stronger lower bound **for this objective at n=5**.

**P2-07 — Distinguish a printed upper decimal from exact equality.** M220 calls 0.3809268534330870 the value of Haugland's construction. The exact difference from the printed decimal is positive, as computed below. Use “reported upper bound” or an inequality. For the 1996 ellipsis cite [4] as well as [3], since [4] explicitly supplies that prefix. This is a precision issue with safe rounding.

**P2-08 — Carry the moment error through the diagnostic quadratic.** V1204–1214 and V1389–1400 compare gaps using approximate trigonometric moments directly. The requested bath-floor and box-face corrections are in place. M213,240 should identify the remaining tests as numerical diagnostics or propagate the uncertainty. For a computed displacement d and error ε, the absolute penalty error is at most (|γ|+2|w||d|)ε+|w|ε². Weight these allowances in the wall average. Here |γ|<4, |w|<8, |d|<6 and ε≤1200·2⁻⁸⁶, so 10⁻¹⁹ covers even five coordinates. The smallest of the five sample minima exceeds 0.08, the best-witness minimum lies between 0.00024305 and 0.00024306, and the smallest wall gap exceeds 0.00013607. The missing diagnostic allowance cannot change these comparisons in this snapshot.

## Decimal and source audit

I inventoried the decimal tokens in both texts and checked the constants, decimal pairs, mandatory quotes and negative probes in V25–41,1263–1288 and R32–46,95–136. For x=p/q and printed k/10ᵈ, the upward test is (k−1)q ≤ 10ᵈp < kq. An expansion instead requires k=floor(10ᵈp/q). I used exact integers and fractions throughout.

| Quantity | Independent rational check | Result |
|---|---|---|
| Haugland 1996 | [Haugland 2016, p. 1](https://arxiv.org/pdf/1609.08000) gives the old prefix 0.382002… . This places the number in [382002/10⁶,382003/10⁶). | 0.382003 safe. V1273 tests the left endpoint as a proxy. The interval argument supplies the missing upper implication. |
| White / Haugland | [White, Theorem 1](https://arxiv.org/pdf/2201.05704) supplies the lower 379005/10⁶. I transcribed the 51 heights from [Haugland, p. 2](https://arxiv.org/pdf/1609.08000) over 10¹⁶, verified mass and summed every lag. Maximum at ±2 equals 64757565083624785688821235069923/170000000000000000000000000000000. | Floors at 16 and 6 places are 3809268534330869 and 380926. Both 0.3809268534330870 and 0.380927 round upward. The longer decimal exceeds the maximum by 4311178764930077/170000000000000000000000000000000. |
| Georgiev, Gómez-Serrano, Tao and Wagner | [The paper, minimum overlap discussion](https://arxiv.org/html/2511.02864v1) states μ ≤ 380924/10⁶. The [C₁b registry](https://teorth.github.io/optimizationproblems/constants/1b.html) agrees. | 0.380924 is the same rational upper bound. No further truncation. |
| Czajkowski | [C₁b, Czaj2026-1b](https://teorth.github.io/optimizationproblems/constants/1b.html) supplies 56799255787614136860970303658413182825152437/149136233515173542259020115948335917571244032. Its 24-place floor is 380854836204745776345930, its 9-place floor 380854836. | 0.380854836204745776345931 and 0.380854837 both round upward. The study maximum exceeds that fraction by more than 275/10⁷. |
| 1200 steps | 8633597276311755431699483/22667359117774297025740800, unique lag −246. Nine-place floor 380882361. | 0.380882362 safe |
| 160 even steps | 4604888387070102497298769/12089258196146291747061760, lags ±44. Nine-place floor 380907439. | 0.380907440 safe |
| Mixture | 2333/7488. Floors at 4 and 5 places are 3115 and 31156. | 0.3116 and 0.31157 safe |
| Wall | 214325472665603890063/562949953421312000000. Five-place floor 38071. | 0.38072 safe |
| Sonny | [C₁b, companion archive note](https://teorth.github.io/optimizationproblems/constants/1b.html) reports a strict 91-atom ceiling below 3806434808813632/10¹⁶. | M222 preserves the full rational threshold 0.3806434808813632 and the strict direction. |

The three integer divisions for M123,127,192 yield the digit strings 38088236178963782, 38090743967549709 and 3807185192272369. The corresponding positive remainders are 7650363016653275080294400, 10682316893413612506972160 and 1154686671872000000. Each remainder is below its denominator. The wall fraction begins 0.380718519227236900205113556694… .

The 0.38089 cutoff is an exact hypothesis above the first step maximum. The 0.41 comparison is a lower target. The retained hull gives 3/512 < 0.006, 961417/2560000 > 0.375, 515727/1280000 < 0.403, −19101/2560000 > −0.0075 and 19101/1280000 < 0.015. The exact centre 0.3898434 and radius 10⁻⁶ give faces 0.3898424 and 0.3898444. The π bounds imply 2/π < 0.6367 and π²/4 < 2.4675. The mass cap 1.000001 and 0.0004 diagnostic tolerance have slack. None of these values requires a stronger empirical claim.

Direct calls to R95–102 rejected 0.380854836, 0.380882361, 0.380907439, 0.382002, 0.380926, 0.38071 and 0.3115. They accepted the outward values above. Bad numbers used as negative controls in program strings are intentional. F13 tests a different case.

[MathWorld, equation (7) and references](https://mathworld.wolfram.com/MinimumOverlapProblem.html) credits J. Wetch with 0.380627425. The [registry](https://teorth.github.io/optimizationproblems/constants/1b.html) contains the starred 0.38076031 and Czajkowski entries and also lists stronger entries in the version I saw. These comparisons remain valid as dated entries. I authenticated the quoted inequalities for Georgiev and Sonny at the precision of their sources. I did not independently reproduce their underlying searches or the 1996 construction. The linked Sonny archive was unavailable directly. No minimum-rounding claim for an unpublished exact value follows from a printed inequality alone. The study does not rely on those external entries for its proofs.

## Independent regression checks

**Analytic argument.** Zero extension of both factors gives compact support and continuity by L¹ continuity of translation. With u=t+x, the first two nonconstant moments of M are −2E and 2/3+2E². The complex product (a−ib)(s−a−ib) gives the two signs in M54. Completion of squares leaves off-branch errors −p_m times squares, all nonnegative. The mass-one constraint gives the bath inequality. A positive right side forces positive ψ₊ mass at any feasible point. Finite coverage and a common upper mass bound therefore give a uniform strict gap before taking the infimum. Complement and reversal permit the selected signs, including ties. The a₂=0 case needs no assumption of antisymmetry. All sums used for the certificates are finite with positive mode indices.

**Independent integral replay.** I reconstructed K, the linear coefficients, the two positive-part integrals and the leaf penalties directly from the JSON before loading the verifier for comparison. My π formula was π/4=3 arctan(1/4)+arctan(5/99), by the tangent addition law. I used 100 alternating terms for each and floored at scale 10⁷⁰. The error is below two units. A complex rotation through π/65536 used ten terms each of cosine and sine. The next terms are below 10⁻¹⁰⁰. Component errors in the initial rotation are below three units. Each subsequent multiplication accumulates less than seven units of absolute vector error plus the previous error times at most 1+5·10⁻⁷⁰. Over 131072 steps the component error is below 10⁻⁶³. The closing residual in units was (−110210,−98846).

I used grid coordinates j/32768, exact polynomial terms and 32 decimal places for Fourier coefficients. The sum of absolute Fourier coefficients of each integrand was below 1000. Up to 48 coefficient floors, 24 primitive divisions by the frequency, π replacement and the table errors together cost less than 10⁻²⁵ per value or primitive endpoint. For example, coefficient floors cost at most 48·10⁻³² before a primitive factor smaller than one. My curvature bound used 5/2 in place of π²/4 and enlarged each floored absolute coefficient by one unit. Bisection started on the whole integration interval. Sign tests allowed the endpoint error and curvature times width squared divided by eight. Positive runs used primitive differences with both endpoint errors added. Final mixed cells used clipped raised endpoints. The positive part of an affine function is convex, which justifies the latter trapezoid even when the chord crosses zero.

I parsed each prefix tree recursively, checking strict interior splits, both closed children, complete consumption, every certificate used and Σ2⁻ᵈ=1 across leaf depths. Coverage follows by the two-child union identity at every node, including the shared face. The fixed zero coordinate was never split. The penalty maximum used both endpoints and −γ²/(4w) at a feasible concave vertex in displacement coordinates.

| Tree | Certificates | Resolved / retained | Independent minimum exceeds | Shipped minimum exceeds |
|---|---:|---:|---:|---:|
| Lower | 45 | 203 / 0 | 0.000000248078 | 0.000000242998 |
| Zero cosine | 5 | 6 / 0 | 0.001531656244 | 0.001531654247 |
| Localisation | 19 | 118 / 92 | 0.000000539442 | 0.000000537259 |

The largest independent mass was below 1.000000024, the largest shipped mass below 1.000000042. The 92 retained boxes give exactly the hull in M100. Across all 32768 entries, comparison to the independent rotations gave errors below 1.001 units at 80 bits and 13.283 units at 160 bits. The π errors were below 0.216 and 0.164 units at 100 and 160 bits, respectively, with the fine value below π. Maximum absolute stored certificate integer was 2916283449 < 2³². The relative π error times a coefficient below 2⁶³ costs less than 2⁻³⁰ unit. Two floors plus this perturbation are covered by four units per odd mode. Two trigonometric endpoints cost at most 8σ per run, with the reciprocal chosen in the outward direction. These checks support the original arithmetic despite the fresh survivors.

**Steps and finite relaxations.** I summed each signed lag directly, without packed multiplication, using only cell pairs with both indices in range. Each cell pair contributes a triangle, so maxima at common grid knots suffice, including after averaging. Both study rows have the required height bounds and mass. The larger witness has 819 lags within 10⁻⁷ of its maximum and reflected height difference 24239131713/68719476736 > 0.35. The smaller witness is palindromic.

I enumerated n-subsets and counted each cross-pair by absolute distance. Splitting the support weight equally between a set and its reversal gives the signed mean. Dual minima matched primal maxima for all seven n, giving 3/4, 1, 47/36, 27/17, 411/218, 991/452 and 2333/936. Grid scaling divides by n. Pair matrices reconstructed by reversal have the required row sums and diagonals. Plain objectives are 13/10, 19/12 and 15/8. The PSD example has value 111089/70000, least triple slack −1287/35000, nine positive pivots and final pivot zero. The order-nine leading determinant is 3865942870767601157/60025000000000000000000000000000000000. Expanding the n=5 dual on orbit basis matrices gives 27/17−ω+(2/51)x₀₉+(2/17)x₁₈ ≤ 0. The n=5 and n=6 triple examples have minimum slack zero and objectives 27/17 and 111/59. The subadditivity proof uses the intermediate point inside the support for like signs.

**Wall and quantifiers.** All 30 rows have 64 legal heights over 2²² and unit mass. The minimum weight is 8828 and the sum is 10⁷. Cell midpoint integration for E and differences of independently enclosed sine and cosine values for the waves bound the maximum absolute deviations by 2.05·10⁻⁸, 3.37·10⁻⁸ and 2.85·10⁻⁸ respectively. The first two E values are 1/2³² and 67/2³². Reversal preserves B. With weights wᵢ/(2·10⁷) on each orientation the mean peaks only at lags ±2, giving shifts ±1/16. The least individual maximum is 30107555103851/70368744177664 > 0.4278. Every convex set in the theorem contains the finite average, with no topological closure assumption. The same holds for projections of convex lifts containing compatible lifts of the graph points. It applies to correlation constraints preserved by averaging. There is no conclusion that the averaged pair is a graph point, no upper bound for μ from this mean and no obstruction to cases separating the points.

**Hygiene.** Independent syntax-tree scans of the three programs found zero executable asserts, floating or complex literals, float or complex names, or true divisions. Both JSON files parsed with duplicate-key, fractional-number and nonfinite-number rejection. I found no host-specific path, internal tracking ID, authoring model, vendor or CLI attribution in the study. R25–48 contains split denylist strings and deliberate lint probes. The verifier and runner names, Python invocation and public citations are reproducibility information. A snapshot cannot establish search provenance, priority or what the authors read. This was source inspection and exact computation without a proof-assistant kernel.

## Custody and replay record

The working directory was the specified read-only snapshot. All local computations used CPU only, with CUDA_VISIBLE_DEVICES empty, PYTHONDONTWRITEBYTECODE=1 and LC_ALL=C. The snapshot command sequence began and ended with the hash check, with all scratch tests and cleanup completed before the final check.

```sh
sha256sum -c SHA256SUMS.txt
CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C python3 -I -B run_r4.py --check --jobs 2
sha256sum -c SHA256SUMS.txt
```

Both hash checks passed 7/7 for MANUSCRIPT.md, R4_RECEIPT.json, STUDY_REPORT.md, erdos36_certificates.json, mutate_erdos36.py, run_r4.py and verify_erdos36.py. The certificate digest is `84a6e2f584bb0e1ed5739ed8451238701512c8958b706076e2aa4be7a6f9a401`. No earlier certificate file was supplied for a historical byte comparison.

Python 3.14.8 returned exit 0 for R4. The regenerated in-memory receipt matched the stored receipt byte for byte, including 96/96 checks, 172/172 named kills, 0 survived, 0 misattributed, 0 exception-only, 0 invalid and 32 usage cases. The mutation stdout SHA-256 was `6c5983a14678aa6566e439b10b98d1ed8b971b6033d75e04836d73ea6f2fa733`. I also compared the three unmodified scratch control outputs directly with cmp. The modes `-I -B`, `-I -O -B` and `-I -B -W error` all exited 0, with empty stderr and byte-identical stdout SHA-256 `6d974b024be78a26f7ad2b2ff5c4ef544c7f0a4a8e2ef190e89d3de0008ea899`. Each of F07–F10 also matched that stdout byte for byte.

**External receipt discrepancy.** The observed SHA-256 of SHA256SUMS.txt before and after the audit was `61ec4dd5dad312287e64bac915a86f28d4edea98ae24abcce2016c35223d35a1`. The repair summary gives `0de2ab83d15739c43db616a61945c996f550b6c0f3017998b21f11f303e4c717`. That external digest does not authenticate this manifest. The reason for the difference is unproved. Use the observed digest when identifying the audited artifact. The two internal checks and the R4 receipt agree.

The snapshot had zero __pycache__ directories and zero .pyc files at completion. No snapshot file or prior report was written. I removed the private /tmp directory, including all scripts, logs, copies and the F13 scratch receipt and manifest. The only retained output is this verdict.
