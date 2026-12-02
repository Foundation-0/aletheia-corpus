# Round-1 Blinded Audit Report

**VERDICT:** `CONDITIONAL_PASS`
**SEVERITY_COUNTS (C/H/M/L):** `0 / 1 / 5 / 6`

**Scope Note:** Shell execution was disabled, so I did not run any of the following myself: `lake build`, `lake env lean VerifyAxioms.lean` or any other `#print axioms` output, `python3 -I …` runs of the three Python scripts, `aletheia mutate` / `aletheia audit-check`, or SHA-256 checks of the receipt's hash table (`CONTINUUM_CORE_RECEIPT.md:72-90`) and its `stdout_sha256`. Every pass/fail result, job count and hash in the receipt is therefore unconfirmed by me. I used only Read, Grep and Glob. I read all 18 files: the small files in full, and the three large Lean files through declaration-level grep plus full reads of every headline, tower, interval, ceil, decidability and Bernoulli section. I did not read every line of RatQ ring/order lemmas L525-1412 or ConstructiveReal L300-784. I covered them by grepping the forbidden tokens and checking the names against `VerifyAxioms.lean`.

## Verified / Clean Checks

**Toolchain, manifest and imports**
- Toolchain pin is `leanprover/lean4:v4.36.0` in both `core/lean-toolchain:1` and `analytic-bridge/lean-toolchain:1`.
- `core/lake-manifest.json:3` has `"packages": []`.
- `core/lakefile.toml:1-7` has no `[[require]]`.
- The only Lean imports are internal: `ContinuumCore.lean:1-3`, `ContinuumBridge.lean:9-10`, `VerifyAxioms.lean:9-12`.

**Forbidden-token sweep (outside comments):** zero hits for `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `@[extern`, `Classical.*`, `ofReduce*`, `trustCompiler`, `opaque`, `partial`, `skipKernelTC`, `set_option`, `Mathlib`, `AnalyticBridge`, `/home/` and `/Users/`. Every `Classical.choice` hit is inside a docstring or comment (for example `ConstructiveReal.lean:10,283,554`). All `decide` uses are plain kernel `decide`.

**Axiom audit list matches the code exactly**
- Grep finds 294 `theorem` declarations: RatQ 187, ConstructiveReal 78, ContinuumBridge 29.
- Private theorems:
  - RatQ has 9: `int_mul_right_cancel`, `sign_eq_of_eqv`, `nat_ceil_spec`, `nat_ceil_le_of_eq`, `le_of_mul_pos`, `lt_of_mul_pos`, `eqBool_iff`, `leBool_iff`, `ltBool_iff`.
  - ConstructiveReal has 4: `min4_le_max4`, `thetaHi_sq_lt_one`, `geomSum_step`, `geomSum_cleared`.
  - ContinuumBridge has 6: the firewall aux lemma, `golden_int_no_solution`, `kahler_square_combine`, `brahmagupta_add`, `brahmagupta_sub`, `kahler_cross_identity`.
- Public theorems are therefore 178 / 74 / 23 = 275. All 275 names appear one-for-one in `VerifyAxioms.lean:15-293`, along with 19 definitions (`:296-314`), for 294 in total. That matches receipt lines 6 and 57. No public theorem is missing from the list.

**Isolation boundary**
- Glob finds only 5 `.lean` files, all under `core/`; `analytic-bridge/` has none.
- In `core/`, `Mathlib` and `AnalyticBridge` appear only as banned-token strings in the Python checkers, plus one comment at `RatQ.lean:5`.

**Hand-checked mathematics**
- **Sandwich lower bound** (`ConstructiveReal.lean:1110-1112`): (1+t/3)(1−t/3+2t²/45) = 1 − t²/9 + 2t²/45 + 2t³/135 = 1 − t²(9−2t)/135. Correct, and ≤ 1 for 0 < t < 3.
- **Sandwich upper bound** (`:1180-1197`): t/s ≤ 3/(3−t) ⇔ s ≥ t(1−t/3). Correct.
- **Machin rate** (`:1053`): 20·(1/5)⁵/4 = 1/625 ≤ 1. Exponent identity 2(2(n+1))+1 = 5+4n (`:1024`) is correct. Archimedes and 5-digit bounds at k=2 are proved by `decide` (`:1073-1083`).
- **Riesz width** (`:1264-1334`): 2(b−a)(b+a)/(a²b²d²) ≤ 16/(81(k+1)), using 3 < a ≤ b < 4.
- **Steklov tail** (`:1492-1524`): π_hi²/π_lo² ≤ 16/9 ≤ 2, and θ_hi² < 1 when N ≥ 4d (`:1344-1364`).
- **Steklov modulus** (`:1585-1601`): ε/4 + 2ε/4 = 3ε/4 ≤ ε.
- **Bruhat–Tits** (`:1714-1836`): the cleared form (p−ρ)R_L = p(1−q^L) and the gap R_∞q^L are correct. Bernoulli gives q^L ≤ ρ/(L(p−ρ)), so the error is at most pρ/(L(p−ρ)²), which matches `bruhatModulus` (`:1752-1753`). Hand value: p=2, ρ=1, ε=1/10 gives 20 (`test_continuum_core_r5.py:80`). The critical case R_L ≥ L (`:1840-1853`) is correct.
- **N=10 descent** (`ContinuumBridge.lean:403-461`): if n and d are not both even, n²−nd−d² is odd in all three cases, so the infinite-descent argument is valid.
- **V120** (`:489-498`): substituting y = 2x turns 4x²−2x−1 into y²−y−1. Correct.
- **Plücker SOS** (`:607-644`): reIp and imIp equal ⟨w0,w1⟩ with w0 conjugated. detRe and detIm are the real and imaginary parts of w0₀w1₁ − w0₁w1₀. This is the Lagrange identity, correct.
- **RatQ core definitions:** `ceilNat` invariance (`RatQ.lean:239-257`) and the Bool-lifted `DecidableEq`/`≤`/`<` instances (`:430-520`) are constructive. Bernoulli (`:1517-1540`) and the Bishop squeeze (`:1489-1514`) are correct.

**Python oracle**
- It uses only `Fraction` and `int`; there are no `float`s and no bare `assert`s. All failures go through `check_cond` / `require` with named codes.
- The receipt's counts all match the code: 5·5·9 = 225 interval pairs; 6·3 = 18 sandwich points; 4·3·2 = 24 modulus checks; 4·5 = 20 subcritical and 4·10 = 40 pinch checks; 41·8 = 328 obstruction points; 64 SOS tuples; 8 Markov steps.

**LICENSE:** the Apache-2.0 text body is unmodified, and the file has 201 lines.

## Findings

### Critical
None.

### High
**H1 — Headline Theorem 1 never mentions sin, so it does not prove what the receipt says.**
- **Where:** `ConstructiveReal.lean:1366-1405, 1531-1539`; `CONTINUUM_CORE_RECEIPT.md:29`.
- **What the docstrings and receipt say:** that the normalized Steklov coupling g_d(N) = 2/(N² sin²(πd/N)) converges to 2/(π²d²).
- **What Lean actually proves:** `steklovCouplingInterval` is a rational interval built by the authors, roughly [r_lo(1+t_lo/3), r_hi(1+t_hi/(3−t_hi))]. The theorem shows its upper end converges to the lower end of the Riesz interval. Nothing in Lean connects it to the real g_d(N):
  - sin is never defined;
  - the hypotheses of `steklov_defect_ratio_sandwich` (that the true sin² lies in the Maclaurin bracket) are never met for any real input;
  - no theorem says g_d(N) lies inside `steklovCouplingInterval`.
- **Why it matters:** the result is close to "an interval designed to shrink onto a target does shrink onto it". The word "outward-sound" (`:1366`) is not backed by any Lean statement.
- **Fix:** restate the receipt and docstrings as convergence of a rational surrogate enclosure, conditional on the sin² Maclaurin bracket. Move the enclosure claim to the Tier-1 bridge (`steklov_normalized_tendsto_riesz`, `BRIDGE_SPEC.md:45-49`), and do not call it a Tier-0 headline result until that bridge is proved.

### Medium
**M1 — The lumpability theorem is just distributivity.**
- `two_block_markov_lumpability_exact` (`ContinuumBridge.lean:656-666`) proves a11·x + a12·x + r·y = (1−r)x + r·y.
- k only appears inside a `let`. No 4-state lifted chain is modeled and no block-constancy is proved for k steps.
- Its docstring (`:646-648`) and receipt line 44 claim lifted evolution is preserved "for ALL k". Only the Python oracle checks that, and only for 8 steps (`verify_continuum_core.py:458-465`).
- **Fix:** formalize the 4-state lift and prove the iterate commutes with the quotient by induction on k, or downgrade the claim.

**M2 — The tower interface has weak or vacuous parts.**
- `limitProof` is vacuous whenever `towerTarget = none` (`:698-699, 778-779`).
- `steklovN10ObstructionTower` is a constant interval [8/5, 5/3] with no link to `n10_golden_no_rational_root`, so "algebraicObstruction" is only a label.
- `fourDesign`, `kreinReal`, `kahlerPTKrein`, `boltzmannLumpability` and `metaShield` are all `exactFixedPointTower` with an arbitrary constant (`:733-742, 824-825, 844-845`).
- `wave33_all_categories_and_regimes_inhabited` (`:850-882`) only shows that a `Unit`-valued trajectory exists, which every tower here satisfies trivially. It says nothing about limits or obstructions, despite the "Non-Vacuity" name (receipt `:35`).
- **Fix:** add the obstruction proof as a structure field, or strengthen the coverage theorem to include the limit or obstruction statement for each witness.

**M3 — The mutation-tested gate is not the code the oracle runs.**
- `verify_continuum_core.py` does not import `continuum_core_gate.py`. It has its own copies of `IntervalQ`, `classify_axiom_profile`, the scanners and the axiom-stdout parser (`:83-134, 536-607, 743-756`).
- The copies have already drifted:
  - Tier-1 classification logic is written differently (`gate:126-127` vs `verify:562-564`).
  - The verifier's axiom-line parser accepts an unparseable line as an empty profile (`verify:751`); the gate rejects it (`gate:221`).
- So the receipt's "78/78 mutants killed" result (`:8, 64`) covers a module that is never on the verification path.
- **Fix:** have the verifier import and call the gate, or mutation-test the verifier itself.

**M4 — The static scanner and live audit have gaps.**
- The banned-pattern lists (`verify:546-554`, `gate:110-118`) leave out `opaque`, `partial`, `Classical.`, `Lean.ofReduceBool`/`ofReduceNat`, `trustCompiler`, `set_option … skipKernelTC`, `@[csimp]`, and `macro`/`elab`/`syntax`.
- Comment stripping uses a regex, `/-.*?-/` (`verify:600`, `gate:162`). It cannot handle nested comments, and string literals containing `--` or `/-` would be wrongly removed.
- `audited >= 250` (`verify:756`) leaves 44 declarations of slack against the actual 294, and no declaration names are checked.
- Instances such as `DecidableEq RatQ` are not printed. This is acceptable because they are covered transitively.
- **Fix:** require an exact count of 294, check the printed names against the theorem list, and extend the banned-token set.

**M5 — The firewall theorems are about a model of their own, not about real imports.**
- `tier0_cannot_import_tier1` is `rfl` on a function the file itself defines (`ContinuumBridge.lean:364-372`). `firewall_transitive_closure` is about the inductive `ValidImportChain` (`:377-399`). Neither constrains actual Lean or Lake imports.
- `analytic-bridge/README.md:12,14` says the real import rule is "Formalized in" these theorems.
- **Fix:** describe them as a formal model of the import policy; the real enforcement is the Python and manifest checks.

### Low
- **L1 — Licensing headers.** `LICENSE` has no filled-in copyright line; `:189` is still the template placeholder. There is no NOTICE file, and grep finds zero SPDX headers in any `.lean` or `.py` file. Add `SPDX-License-Identifier: Apache-2.0` and a copyright line.
- **L2 — Internal tracking identifiers in public files** (86 grep hits across 11 files). Examples include `track-s250-continuum-core-option2` (receipt `:3`); Wave-33, STRIKE-0…6, LOCK-C1/C2/C4/C6/C9/C11/C12/C13/C14, "Mirage-1 Gate-5" and "Directive II" (`ContinuumBridge.lean:19-35`); Law-4/Law-5 and N0/N1; Foundation-0; `aletheia.*`; "R5". The clean-room disclaimers also name third-party repositories (`README.md:15`, `BRIDGE_SPEC.md:7`). Strip or define these before release.
- **L3 — Unpinned Mathlib in the spec.** `analytic-bridge/lakefile.toml.spec:19` uses `rev = "v4.36.0"`, a tag. That breaks the file's own 40-hex SHA rule (`:3-4`) and the manifest's `pinning_policy` (`TIER1_MANIFEST.json:35-38`).
- **L4 — Python oracle coverage is narrower than its comments say.**
  - The comment at `verify:326-327` says "k = 2..4", but only k=2 is tested (`:334`), and it never exercises k ≥ N0 as the Lean theorem requires.
  - `verify_interval_and_regreal` (`:137-173`) tests no RegReal operations.
  - `ERR_STEKLOV_RATIO_OUT_OF_SANDWICH` (`:279-283`) cannot fail, since the Lean theorem already guarantees it.
- **L5 — Five of the ten must-fail controls only hit early input guards.**
  - R5-01, R5-02, R5-03, R5-05 and R5-10 hit argument checks. R5-10 stops at the row-sum guard and never reaches the evolution-drift check.
  - Only R5-04, R5-06, R5-07, R5-08 and R5-09 exercise real checking logic.
  - No control targets the live axiom-output parser, the Machin brackets, or the Steklov/Bruhat ε-convergence checks.
- **L6 — Wording about π and resistance is stronger than the proofs.**
  - The Lean "π" results are statements about Machin rational intervals. That the series encloses π is cited prior art, not proved (it is deferred to `piCReal_toReal_eq_real_pi`, `BRIDGE_SPEC.md:42-43`).
  - "Bruhat–Tits effective resistance" is a recurrence whose physical meaning is not formalized.
  - Receipt `:28,30` should say "Machin interval" and "Schur recurrence".

**READY_FOR_PUBLIC_RELEASE:** `NO`. Before release, fix H1 and M1–M5 or reword the claims, fill in the license and SPDX headers, remove the internal identifiers, and re-run the live build, axiom sweep and hash checks that I could not run here.
