VERDICT: PASS_WITH_FIXES | P0:0 | P1:2 | P2:8

**This was a static audit; I executed nothing.** The session had only file read and search tools. I did not run the verifiers, reproduce the receipt or recompute any SHA-256 digest. Statements about runtime behaviour come from tracing the source. Run `python3 -I -B verify_bundle.py --root . --check` before release. No files were written in the snapshot.

## Findings

### P1

**P1-1: The manuscript's opening claim is false for general quadratic units** (`MANUSCRIPT.md:3`)
- **Claim:** "The greedy map for a quadratic unit has one periodic state in each residue class of its coordinate lattice."
- **Root cause:** The proof covers only β² = mβ+1, where the norm is −1.
- **Counterexample:** Take β = φ², so β² = 3β−1, and x = β−2 ≈ 0.618. Then βx = β−1 ≈ 1.618, the digit is 1, and T(x) = β−2 = x. Both 0 and β−2 are fixed, and both lie in the zero class of ℤ[β], already at q = 1.
- **Fix:** "For the quadratic units β² = mβ+1 (m ≥ 1), the greedy map has one periodic state in each residue class…". The theorem in §1 is correctly scoped and unaffected.

**P1-2: The closest prior theorems are not credited** (`MANUSCRIPT.md:7`, `:22`, `:70`; `README.md:3`, `:17`)
- **Root cause:** The statement that x is purely periodic exactly when (x, x̄) lies in the natural-extension domain is a known type of theorem. The text credits only a "viewpoint" or "tradition". Line 70 also re-derives pure periodicity of rationals for this family, which is Schmidt's result, without saying so there.
- **Fix:** Cite Hama–Imahashi (1997, periodic β-expansions for classes of Pisot numbers) and Ito–Rao (2005, "Purely periodic β-expansions with Pisot unit base", Proc. AMS 133) at line 22. Add "this recovers Schmidt's theorem for this family" at line 70. State that the residue bijection and Smith count are elementary consequences.
- **Caveat:** These citations are from memory; confirm the bibliographic details.

### P2

**P2-1: One prime case is left out of the conductor proof** (`MANUSCRIPT.md:91-99`)
- The local analysis covers only p | gcd(q, f). The final product also needs p | f with p ∤ q.
- **Fix:** Add "If p ∤ q, then v_p(B/q) = b ≥ v, so p contributes 1 to f/gcd(f, B/q)."

**P2-2: The conductor grid never tests a repeated prime in f** (`verify_quadratic_beta_laws.py:231-233`, `independent_oracle.py:221-223`)
- F_h is squarefree for every odd h ≤ 21, so v_p(f) ≥ 2 and partial cancellation of a prime power are never exercised.
- **Fix:** Add h = 25, where f = 75025 = 5²·3001. By hand I get:
  - (25, 5): d = 4, g = 15005, order 20
  - (25, 25): d = 4, g = 3001, order 100

**P2-3: The fault suite does not mutate either headline formula** (`mutate_quadratic_beta_laws.py:21-67`)
- No fault touches `determinant // content` (`verify_quadratic_beta_laws.py:102`) or lines 191-192, which hold the conductor formula.
- Replacing D/g with D would survive the probe. At m=1, q=5, n≤4, only n=3 has g>1 (g=2, D=4), and both versions give 1. The full grid does catch it: at m=1, n=3, q=4 the mutant gives 8 instead of 4.
- **Fix:** Add an (m, q, n) = (1, 4, 3) probe and faults for D/g → D and for dropping the cancellation factor. Allow single-engine faults, since the oracle has no direct counterpart.

**P2-4: Four boundary faults cannot change any published count** (`mutate_quadratic_beta_laws.py:28-40`)
- Pairs 3–6 (split band, both lower edges, upper edge) are equivalent mutants on true conjugate pairs:
  - y = −β forces x = c, which is in the upper band.
  - y = 1−β forces x = 1+c.
  - y = 1 forces x = 1.
- They are killed only by synthetic points in `boundaries()` and `edge_tests()`. Pair 7 in the primary engine is likewise caught only there.
- **Fix:** Report these as "endpoint-fixture faults", separately from count-changing faults.

**P2-5: Guard controls can accept a rejection for the wrong reason** (`verify_bundle.py:344-347`, `:381-405`, `:453-455`)
- `guard_rejection` checks only exit 12 and the label prefix. The engines map any guard-stage `OSError` or `ValueError` to that label. The mutator also maps `RuntimeError`, and the runner does so for its whole body.
- No child is first shown to accept the clean mirror. `crash_as_kill == 0` therefore says nothing about the 44 link and 12 scratch rejections. By trace, all 56 do reject for the intended reason.
- **Fix:** Run each script's guard successfully on the clean mirror first. Then require the specific message, or use a dedicated `GuardReject` exception.

**P2-6: The source scanner permits one float path** (`verify_bundle.py:174-181`, `:246-249`)
- It requires `parse_float=reject_float` but not `parse_constant`. `json.loads("NaN", parse_float=reject_float)` returns a float, and the scanner's own "valid" sample has this shape.
- All four real `json.loads` calls pass both guards, so no live float path exists.
- **Fix:** Require both keywords, add `parse_constant` to the valid sample, and add a negative control.

**P2-7: Timeout accounting is loose** (`verify_bundle.py:293-295`, `:324-325`, `:414-415`)
- An expired outer deadline also raises code 13 before any child starts, so `timeouts_reaped: 1` could be recorded with nothing reaped.
- The runner gives the mutator 60 s, although the mutator budgets 300 s for itself (`mutate_quadratic_beta_laws.py:18`).
- **Fix:** Require the message "child deadline" in the control, and pass `limit=OUTER_SECONDS` for the mutator.

**P2-8: Exit labels disagree with the README** (`mutate_quadratic_beta_laws.py:311-313`, `verify_bundle.py:332-340`, `:453-455`; `README.md:33-40`)
- Harness failures, such as a missing mutation anchor or a misclassified crash, print `MATH-REJECT` (10). Unrelated runner errors print `GUARD-REJECT` (12). The README assigns control failures to `RUN-ERROR` (1).
- **Fix:** Return 1 with `RUN-ERROR` for harness failures, and limit the runner's code-12 handler to path, file and source checks.

## What I verified

**Quadratic β-map law: correct for all m, q, n ≥ 1**
- These steps all hold: strip contraction, strict endpoints, forward invariance, the |v| ≤ 1 uniqueness argument, existence in every class, the Smith factors, the rational section and the Möbius inversion.
- I recomputed several certificate rows by hand, including (m,n,q) = (2,4,8), (3,3,18), (5,3,14) and (6,3,13), plus the five-state witness and its 4-cycle.

**Conductor law: correct**
- The conductor ideal, the reduction to one coefficient, the binomial valuations and the p = 2, b = 1 exception all hold.
- My derivation predicts a nontrivial penalty in exactly 67 grid rows: 1, 20, 7, 6, 1, 22, 2 and 8 for h = 3, 5, 7, 9, 11, 15, 19 and 21.
- A search of the certificate found exactly those 67, each with order d·f/g. The other 1,022 have g = f, for a total of 1,089. The certificate also contains 2,880 fixed-point rows.
- I did not independently recompute d for every row.

**Engines**
- They share no imports or helper modules. Sign tests, digit search, counting and order computation are separately designed.
- Arithmetic is integer only, and neither engine uses `Fraction`. I found no live float path.
- Hardcoded witnesses act only as extra assertions; the reported counts are computed.
- Both engines use the same b-range and witness cases, so those choices are not independent.

**Harness, by trace**

| Check | Result |
| --- | --- |
| Mutation anchors | Each matches exactly once |
| Mathematical faults | All 28 trials reach `MATH-REJECT` |
| Certificate faults | All 34 trials are rejected |
| Injected exceptions | All 28 end in a traceback with exit 1 |
| `crash_as_kill` | 0 |
| Dishonest-scoring check | Runs on the live records, counts 28, and is refused |
| Source-control count | 54, matching the receipt |
| `-O` | No `assert` statements, and the flag is passed to nested runs |
| Symlink and `..` guards | Sound |
| Manifest | Format and coverage logic sound; its certificate digest matches the receipt's text |
