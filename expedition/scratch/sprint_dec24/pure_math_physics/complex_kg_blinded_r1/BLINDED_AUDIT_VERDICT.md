# Blinded adversarial audit: exact lower bounds for complex and real Grothendieck constants

Snapshot: `~/.cache/aletheia-snaps/complex_kg_blinded_r1/` (REPORT.md sha256 `db7c0052…`, verifier `74de2b0d…`), unchanged after the audit.

## Overall verdict: CONDITIONAL_PASS

* **Mathematics and arithmetic: pass.** All 9 strict lower bounds and all 4 radial-method ceilings were re-derived exactly. I found no wrong constant, sign, rounding direction or tail direction.
* **Condition: F1 (MAJOR, scope) must be repaired before publication.** The complex order 3–6 results are true, but they are not improvements on what the report's own cited literature already gives. A two-line corollary of a cited theorem beats all four, and also exceeds all four ceilings.

## Per-claim table

"Mine" is my own certified rational, rounded down.

| # | Claim | Mine | Status |
|---|---|---:|---|
| 1 | K_G^C(2) > 1.175443971182049 | 1.175443971182049873 | VERIFIED (below the exact value 1.18656205…, as the report says) |
| 2 | K_G^C(3) > 1.219319986792389 | 1.219319986792389026 | VERIFIED inequality; **SCOPE_CAVEAT F1** |
| 3 | K_G^C(4) > 1.251721606631756 | 1.251721606631756511 | VERIFIED inequality; **SCOPE_CAVEAT F1** |
| 4 | K_G^C(5) > 1.271720640068918 | 1.271720640068918786 | VERIFIED inequality; **SCOPE_CAVEAT F1** |
| 5 | K_G^C(6) > 1.285285111635076 | 1.285285111635076346 | VERIFIED inequality; **SCOPE_CAVEAT F1** |
| 6 | K_G^C > 1.355846325973233 | 1.355846325973233574 | VERIFIED (historical only, as stated) |
| 7 | K_G^R(9) > 1.645078777822548 | 1.645078777822548986 | VERIFIED |
| 8 | K_G^R(10) > 1.657152619501032 | 1.657152619501032849 | VERIFIED |
| 9 | K_G^R > 1.696629879162431 | 1.696629879162431541 | VERIFIED (historical only, as stated) |
| C3 | radial ceiling 1.219320120 | sampled max F = 1.219320118477 | VERIFIED as a limit on the method |
| C4 | radial ceiling 1.251721780 | sampled max F = 1.251721778577 | VERIFIED as a limit on the method |
| C5 | radial ceiling 1.271720860 | sampled max F = 1.271720857934 | VERIFIED as a limit on the method |
| C6 | radial ceiling 1.285285390 | sampled max F = 1.285285382915 | VERIFIED as a limit on the method |

All 16 benchmark brackets were also re-derived: shift2–6, cubic9–10, Davie, Reeds, BV2, Haagerup, Krivine, Fishburn–Reeds, 4/π and inverse2–3. So were the three Gaussian probes.

## Findings

### F1 (MAJOR, scope): the complex order 3–6 "IMPROVED_FINITE_RANK" values are already beaten by a cited result

The report cites Heilman–Jones–Malavolta (arXiv:2609.25462) only for the global K_G^C > 1.4. Their Theorem 7.1 is stronger. It bounds T_n = P_{1,0} − (37/50) P_{2,1} on Gaussian C^n by ‖T_n‖_{∞→1} < 2857/4000 for **every n ≥ 1**. Using the field F = Z/‖Z‖ in C^n, with m = Γ(n+½)/Γ(n):

    ‖P_{1,0}F‖² = m²/n,   ‖P_{2,1}F‖² = m²/(4n(n+1))
    K_G^C(n) > (4000/2857) · (m²/n) · (1 − 37/(200(n+1)))

| n | Transferred bound | Package bound | Package ceiling |
|---:|---:|---:|---:|
| 2 | 1.160778349648 | 1.175443971182 | – |
| 3 | **1.229010158722** | 1.219319986792 | 1.219320120 |
| 4 | **1.266782489288** | 1.251721606631 | 1.251721780 |
| 5 | **1.290830638180** | 1.271720640068 | 1.271720860 |
| 6 | **1.307503140526** | 1.285285111635 | 1.285285390 |

* The projections and the arithmetic are computed exactly in `finite_transfer_check.py`. Theorem 7.1 is taken from the preprint; I read its statement but did not re-verify its computer-assisted proof.
* The step is standard. Bene–Vértesi (2612.03114, §9, eq. 9.2, "Gaussian H_B(d)" in Table 1), also cited in the report, does exactly this for the real constants.
* By the report's own ceilings, its radial method cannot reach these values at orders 3–6, however many harmonic levels are added.
* The report does disclaim a "STRICT_NEW_RECORD". Even so, comparing only with the shifted projection, and calling these "the most useful finite results", would mislead a reader.

**Fix:**
1. Add the transferred column to the findings table and to §"Prior work".
2. Relabel complex 3–6, for example as "improves the shifted-projection value; below the transferred 2609.25462 bound".
3. Reduce "six quantitative increases" to the two real orders wherever novelty is implied.
4. State in §C4 that the ceilings lie below known lower bounds, so they show the radial method is not competitive at these orders.

The real order 9 and 10 claims are not affected: the corresponding table entries are 1.625708498 and 1.639133323.

### F2 (MINOR, packaging): replay instructions do not work on the snapshot
§F says all files needed are present and starts with `sha256sum -c SHA256SUMS`, but there is no `SHA256SUMS`. `run_parity.sh` also writes into its own directory, so it cannot run in a read-only copy.
**Fix:** ship `SHA256SUMS`, and let `run_parity.sh` take an output directory.

### F3 (MINOR, code): most mutation kills are equality checks, not mathematics
I tallied which check rejects each of the 364 mutants. **272 (75%)** are rejected because a field differs from a hard-coded table or from the recomputed record. In particular, changes to the complex multipliers stop at `COMPLEX_TABLE` before any inequality is tested. "364 rejected, 0 survived" therefore overstates how well the inequalities are exercised. This is a weakness of the evidence, not a bug: my own mutants, aimed at the inequalities, were rejected where they should be.
**Fix:** report the two kinds of kill separately, and add mutants that bypass the table and record comparisons.

### F4 (MINOR, code): the no-float scan has a gap
`audit_mutations.py` traces `/`, but for powers it only forbids a literal unary exponent. An `int ** negative_variable` would silently give a float. I read every exponent in the verifier and none can be negative, so no result is affected.
**Fix:** trace `**` as well, or check result types.

### F5 (MINOR, proof text): §C4 uses w ≥ 0 without saying so
The step 1 ≤ E(wF) ≤ (max F)·Ew needs w ≥ 0, but the definition of L_d does not state it. It is automatic: functions of |z₁| alone are orthogonal to every charge-one level, so the two inequalities give w ≥ |λ| almost everywhere.
**Fix:** add that sentence.

### F6 (MINOR, proof text): an unstated sign in §E4
For 0.1 ≤ X ≤ 0.19, dropping the j₀ term in (6) needs 2 − ε(D₀+Ȳ) ≥ 0. This is trivially true (ε = 0.38 and D₀+Ȳ ≤ 0.38), but neither the text nor the verifier says so.
**Fix:** add one clause.

### F7 (MINOR, wording): `NEGATIVE_BARRIER` has two meanings
It labels both a failed comparison (complex 2 and the global rows) and a proved limit on a method (§C4).
**Fix:** use a separate label such as `BELOW_KNOWN` for the first.

There are no CRITICAL findings.

## Analytic audit

I re-derived each step by hand.

* **§A:** the polarisation identity, disk-to-phase averaging, finite nets and the Gaussian limit (error 2/n real, 1/n complex) are correct. No symmetry is assumed of the two responses.
* **§B:** the shifted-projection optimum, its obstruction for shifts 0 ≤ t < 1, the real analogue and the order-two upper bound are correct.
* **§C1–C3:** the sector decomposition is complete (dimension counts checked), as are the 14/56/132 sector counts, the order-reversing Gram test, the tail recurrences and the infinite last Gaussian shell. The full negative linear term is correctly kept for the difference response.
* **§C4:** B(h,h) − B(k,k) = 1 holds for every multiplier in the stated class. The Jacobi parameters (d−2,1) and (d+1,0), the norm formula and the factor (1−x)³ are right. The ceilings limit this method only, not K_G^C(d), as the report says.
* **§C5:** the kernel, the total-variation and Lipschitz losses, and the quotient are correct.
* **§D (real Gaussian):** all constants check, including 16/5, 27/200, 56e⁻⁵ and the exactly singular odd-part matrix.
* **§E (real 9 and 10):** identity (1), the meridian estimates, the coverage of (X,Z) and the grid error are correct.
* **Tail direction (§E3): sound.** The score's *upper* bound (using μ_hi) is compared with a *lower* enclosure of the target (using μ_lo). The denominator B then uses the upper enclosure. Margins are 6.5e-5 (order 9) and 2.8e-5 (order 10).

## Independent re-verification

`independent_recheck.py` uses only the standard library and imports nothing from the package. It contains no `assert` and no float literal, and a run-time trace of its divisions found no float result (`runs/div_trap.txt`).

It uses different methods from the package where practical:

| Step | Package | Mine |
|---|---|---|
| Radial polynomials | closed Jacobi/Laguerre formulas | Gram–Schmidt from moments |
| Positive definiteness | LDL pivots | Bareiss leading minors |
| π | Machin | Størmer |
| Gaussian exponentials | Taylor at each cut | multiplicative chain |
| Meridian cover | stored tree, mesh 1536 | own adaptive cover, mesh 4096 |
| Fishburn–Reeds maximum | symmetry chamber | all sign patterns up to global sign |

| Run | Exit | stderr | stdout sha256 |
|---|---|---|---|
| mine `-I -B` | 0 | empty | `93e066b48378a5003802923c8d40f11c315229a7a055da972496c9d3444a2edf` |
| mine `-I -O -B` | 0 | empty | identical |
| mine `-I -B -W error` | 0 | empty | identical |
| package verifier, same three flag sets | 0 | empty | `a1622132e686243c7b1c4ea063327b762aab7ca010f84ef309e34eee5d8bf9ad` (all three; matches the report) |
| `audit_mutations.py` | 0 | – | identical to the shipped `audit_results.txt` |

Script sha256: `7ff63a79f3e3cbcbc58e91325a589e7d64bec213ea6e7fd70143b0c2ef8fafb9`.

Extra checks:
* **Negative controls** (`selftest_mutations.py`): 5 unmodified baselines accepted, 17 mutants rejected. An initial mutant lowering h* from 43 to 41 was accepted; 41 is in fact provable with my finer mesh, so I replaced it with 30, which is rejected. Three of the rejections (s, Q, gain) come from consistency checks rather than inequalities.
* **Numerical attack** (`stress_scalar.py`, floating point, not proof): alternating maximisation over a restricted class of phases never exceeded a certified scalar bound.

## Limits of this audit

* The analytic reductions were checked by hand, not formalised.
* I wrote the checker before opening the package verifier. I then fixed two bugs of my own: a non-terminating loop, and a missing factor of 2 in the `inverse2`/`inverse3` benchmarks. By the time of the second fix I had seen most of the verifier, but not its inverse-comparison routine; the fix came from the report's formula.
* I checked the cited numbers in the Bene–Vértesi, Galatan, Guo–Fang–Lu and Heilman–Jones–Malavolta papers against their texts, and they match. I did not verify the König, Pisier, Briët or Fishburn–Reeds references.
* Two web searches found no other published bound for complex orders 3–6 or real orders 9–10 that beats the package. That does not establish priority.

## Publication summary

**Ready now:** all nine inequalities, the four ceilings as statements about the method, the benchmark table, the certificates and verifier, and the real order 9 and 10 improvements over the critical cubic values.

**Repair first:** F1.

**Should also fix:** F2–F7. None of them changes a number.
