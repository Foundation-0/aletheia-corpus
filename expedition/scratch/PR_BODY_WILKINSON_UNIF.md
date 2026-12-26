Lane: build

## What changed

Adds an add-only, zero-float verification study under `studies/wilkinson-tube-grand-unification/` (plus path-scoped CI workflow `.github/workflows/wilkinson-tube-grand-unification.yml`) unifying five finite-precision sign-flip domains through a single shared exact decision operator (`CertifiedSignDecision` in Python over `fractions.Fraction` and `certified_sign_decision` in standalone ISO C11 with zero floating-point types, zero `<math.h>`, and zero heap allocation).

Files for review:
- `studies/wilkinson-tube-grand-unification/README.md` — coordinate-free Universal Wilkinson-Tube Sign-Stability, Factor-of-2 Sharp Acceptance, Compositional Upstream-Drift, Group-Action Representation Dichotomy (Class I gauge-ejectable vs Class II intrinsic boundary), and Optimal Two-Tier Escalation framework, with cross-domain unification results and next-wave falsifiable predictions.
- `studies/wilkinson-tube-grand-unification/python/universal_tube_oracle.py` — zero-float exact rational oracle covering `1,100` cross-domain instances (`220` each across `qi_coupler`, `ac_schur_orbit`, `quant_logit_margin`, `quantum_hankel`, `fma_det2x2`), Factor-of-2 boundary sharpness, matched-rate random escalation nulls, Transfer 1 (impossibility of permutation-invariant NVFP4 transform gates under both fixed and adaptive `amax/6` scaling + `0`-regret 1-bit `sign(L1 - L0)` gate + `256/256` 1-sparse hyperoctahedral invariance), and Transfer 2 (`60/60` dyadic congruence `D*M*D` + fraction-free integer Bareiss `int128` collapse from `153` to `103` bits).
- `studies/wilkinson-tube-grand-unification/c/universal_tube_check.c` — zero-shared-code ISO C11 exact oracle (3072-bit static `BigInt`/`BigRat`, exact integer IEEE-754 binary32/binary64 and FMA emulation, standalone FIPS 180-4 SHA-256, `--verify-stream`) achieving byte-identical output and digest (`VERDICT_STREAM_SHA256=a8f220a4205e31dc39753fd88b28178e2396ebe850040b4b00bf301f4daea9f3`) against Python.
- `studies/wilkinson-tube-grand-unification/tests/test_universal_tube_mutations.py` — `20/20` non-vacuous adversarial mutations killed across three isolated Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`) and both compiled C11 binaries (`-O2` and ASan/UBSan), plus static AST zero-float and zero-bare-assert verification.
- `studies/wilkinson-tube-grand-unification/check.sh`, `results/unification_summary.json`, `SHA256SUMS`, and `.github/workflows/wilkinson-tube-grand-unification.yml`.

Headline exact counts:
- Outside-tube silent sign flips: `0 / 700` (`100.0%` exactness outside `|Phi_hat| <= rho`).
- Total silent sign flips: `298 -> 0` across `1,100` instances (`162/250 -> 0` on cliffs; `150/150` Class I gauge-ejectable; `0/0/200` controls).
- Natural calibration slice (`5.00%` escalation, `25/500`): `21 -> 0` silent flips vs `19` surviving flips under the matched-rate uniform random escalation null.
- Hardware FMA antisymmetry: `85/220` FMA row-swap violations vs `0` under symmetrised Dekker `TwoProd`+`TwoSum`.

## Author preflight

- [x] `git merge-tree --write-tree origin/main HEAD` is clean, and checks are green on this head (`e19c023577d7e89e811f3e71ec32f7701f3a91f8`, tree `477048954ae0b7e07438bf90ebbc917a4612993a`).
- [x] Every command behind a number in this pull request ran from a fresh worktree off `origin/main`. Commands and exit codes are below.
- [x] Each check fails when it should: `20/20` deliberately broken streams and mutated invariants (1-ULP envelope shrink, halved envelope, negative envelope, sign-check inversion, forged exact/certified signs, forged Class II ejection, congruence sign inversion, dropped upstream drift, FMA contraction injected as exact, Factor-of-2 violation, forged random null, disabled antisymmetry audit, Transfer 1/2 tampering, malformed/empty streams) are rejected in both Python (`-I -B`, `-I -O -B`, `-I -B -W error`) and ISO C11 (`-O2` and ASan/UBSan).
- [x] Every link and path added here resolves (`scripts/check_site.py` passed, `sha256sum -c SHA256SUMS` verified `6/6 OK`).
- [x] Claim words follow repository conventions (`exact` vs `sampled` regimes explicitly separated; no unverified claims).
- [x] Pull requests this one replaces: none (strictly add-only under `studies/wilkinson-tube-grand-unification/` and `.github/workflows/wilkinson-tube-grand-unification.yml`).

Commands and exit codes:

```text
git diff --name-status origin/main...HEAD                        -> rc=0 (8 A files, 0 modified/deleted)
git merge-tree --write-tree origin/main HEAD                     -> rc=0 (477048954ae0b7e07438bf90ebbc917a4612993a)
bash studies/wilkinson-tube-grand-unification/check.sh           -> rc=0 (C11 -O2 + ASan/UBSan, 5-way byte-identical parity, STREAM_VERIFY_PASS=1 x3, MUTATION_SUITE_PASS=20/20 x3 modes x2 C11 bins, SHA256SUMS 6/6 OK)
python3 -B scripts/check_site.py                                 -> rc=0
python3 -B scripts/gate.py                                       -> rc=0
python3 -B tests/run_golden.py                                   -> rc=0
python3 -B tests/run_regressions.py                              -> rc=0
python3 -B tests/run_gate_corruptions.py                         -> rc=0
python3 -B tests/run_site_corruptions.py                         -> rc=0
python3 -B tests/run_discussions.py                              -> rc=0
python3 -B tests/run_org.py                                      -> rc=0
```
