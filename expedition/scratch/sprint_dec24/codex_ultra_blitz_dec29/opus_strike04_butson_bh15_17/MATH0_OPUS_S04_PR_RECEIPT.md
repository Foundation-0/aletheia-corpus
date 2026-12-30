# MATH0 OPUS S04 PR RECEIPT

Date: 2026-12-29. Workdir:
`$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus_strike04_butson_bh15_17`

## PR

- Repo: `Foundation-0/math0`
- PR: **#491** (OPEN) — https://github.com/Foundation-0/math0/pull/491
- Branch: `feat/butson-bh12-abelian-cores` (pushed)
- Commit: `7974cf10` "Add butson-bh12-abelian-cores study: exhaustive
  bordered abelian-core search for BH(n,12) with exact Python verifier and
  Init-only Lean certificates"
- Staged directory: `studies/butson-bh12-abelian-cores/`
- Staging clone `$HOME/.cache/pr_stage/math0_opus_s04` and the fresh verify
  clone were deleted after push, as required.

## Staged files (SHA-256, from SHA256SUMS)

```
0eb939310a7ac06d890658ef2d0cf8256f491c7fad6f0cc1134a36547d3f803b  README.md
c9ea78d499646817fbced600d579310a6d12d5a864389c46929584c48d79b31d  verify_bh12_abelian_cores.py
b29b8fdabb80caaddc4f954f6e834a4b39cc130837be948227c3208142752539  ButsonBH12AbelianCores.lean
2f55456397574ffa949962a64d88a269e1487a32955d7598d33f498a3047905d  core_search.cpp
c6b80239fdac88b85e39a9a7275343f23a2f35c687be400ba11c7add5fb7234f  lakefile.toml
8fb7c58358b1b6d48fcc33c9b1346e0b3e1e0fca517e1e3c0f8d36860b75c205  lean-toolchain
```

## Rescue audit: fresh exhaustive re-runs

`core_search` was recompiled from the audited `explore/core_search.cpp`
(g++ 16.2.1, -O2) and every run re-executed fresh, sequentially, with clean
logs in `explore/audit_runs/`. All fresh results reproduce the original
logs exactly:

| n | run (K : kappa) | group G | pool | sumpairs | solutions |
|---|---|---|---|---|---|
| 7 | 3 : 1 / 0 / 2 | Z6 (all kappa) | 78 | 72 | 12 |
| 13 | 6 : 1 | Z12 | 67650 | 6912 | 0 |
| 13 | 6 : 0 | Z6xZ2 | 67650 | 6912 | 0 |
| 13 | 3 2 : 0 0 / 0 1, 2 3 : 0 0 | Z6xZ2 / Z12 | 67650 | 6912 | 0 |
| 15 | 7 : 1 | Z14 | 282240 | 0 | 0 |
| 15 | 7 : 0 | Z7xZ2 | 282240 | 0 | 0 |
| 17 | 8 : 1 | Z16 | 2657032 | 69632 | 0 |
| 17 | 8 : 0 | Z8xZ2 | 2657032 | 69632 | 0 |
| 17 | 4 2 : 0 1 | Z4xZ4 | 2657032 | 106496 | 0 |
| 17 | 4 2 : 0 0 | Z4xZ2xZ2 | 2657032 | 106496 | 0 |
| 17 | 2 2 2 : 0 0 0 | Z2^4 | 2657032 | 344064 | 0 |

All five abelian groups of order 16 and both of order 14 are covered; the
(K, kappa) realizations were checked group-theoretically during the audit
(e.g. K=Z4xZ2 with kappa=(0,1) gives Z4xZ4; kappa=(1,0) would give Z8xZ2,
already covered via K=Z8). Two original control logs had failed on a
missing `/usr/bin/time`; the equivalent runs were re-executed cleanly.
Zero orphan background jobs remain (verified with pgrep after all runs).

## Positive control (no false exclusion)

`core_search 7 3 : 1` finds 12 bordered Z6-core BH(7,12) solutions.
Witness c = (8,6,2,10,2,6) on Z6 verifies entry-exactly as a full 7x7
matrix in exact Z[zeta_12] arithmetic (4-tuple integer basis,
zeta^4 - zeta^2 + 1 = 0, zero floats): all 21 row pairs orthogonal, row
self-norms 7, sum c = -1, |chi_j(c)|^2 = 7 for j = 1..5. The independent
Python verifier re-derives the entire n = 7 search (pool 78, sumpairs 72,
solutions 12) and verifies all 12 solutions as complete matrices.

Audit note: the first verifier draft had a complement-key bug (subtracting
1 from every coordinate instead of only the constant coordinate of each
Z[zeta_12] block). The n = 7 positive control caught it (r-pairing gave 0
instead of 72); after the fix both the n = 7 re-derivation and the Z14
certificate reproduce the C++ counts exactly.

## Independent zero-float verifier

`verify_bh12_abelian_cores.py` (pure stdlib, ints and Fractions only, no
bare asserts, check() raises on failure):

- 3x R4: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` all
  exit RC=0 with byte-identical output, md5
  `3bcbd71837b1c0ba0baf9c8368aca3a1`, final line
  "ALL CHECKS PASSED (17128 checks)".
- Part A: Z[zeta_12] ring self-tests; BH(7,12) witnesses entry-exactly;
  full independent n = 7 re-derivation.
- Part B: Z14/Z7xZ2 sumpairs = 0 certified by exhaustive meet-in-the-middle
  over all 282240 pool assignments (152 multisets, 40200 distinct keys,
  zero complement matches) in exact Z[zeta_12]; reduction lemma
  machine-checked via the Z7 character-sum identity in exact Z[zeta_84],
  1536 exact character-value cross-checks on 256 sampled assignments, and
  end-to-end equivalence on the 72 real n = 7 pairs.
- Part C: CMS witness checked exactly (weights 23/2, 2/3, 17/6, 1 sum to
  16; all 43 final constraints hold, tightest margin exactly 0 at row 4;
  phi_X(z) recomputed by an independent exact rational DP and matched
  against the independent int128 `phi` binary table for all 4x43 pairs; DP
  validated against brute-force arrangement enumeration on small cases);
  enumerations re-derived: zfamily(17,12,2) = 41, vanishing classes = 214
  (raw 4800), z-classes = 459927 (raw 1789515) via exact Burnside over
  U(12).

## Lean module

`ButsonBH12AbelianCores.lean` (699 lines, 35 `by decide` certificates):
imports ONLY `Init`; zero sorry/admit/axiom/native_decide/unsafe/
implemented_by/partial (grep-verified). Certifies: Z[zeta_12] ring
arithmetic and ring-law samples; full BH(7,12) witness orthogonality for
all 5 embedded witnesses plus character norms; character-sum identities
for K = Z3, Z4xZ2, Z2^3 (in Z[zeta_12]), K = Z8 (exact Z[zeta_24] power
table with consistency checks), K = Z7 (exact Z[zeta_84] power table with
consistency checks); Phi_12/Phi_24/Phi_84 divisibility of x^m - 1 via
embedded quotient polynomials; the norm-reduction identity on samples; the
character-norm/autocorrelation equivalence on all 72 real n = 7 sum-pairs
plus the cross-term filter selecting exactly 12 solutions; the Z14 pool
stage (152 multisets pass the exact filter, assignment total 282240).

- `lake build` RC=0 and `lake env leanchecker --fresh ButsonBH12AbelianCores`
  RC=0, run under `flock $HOME/.cache/aletheia-pools/lean.lock`
  (Lean 4.37.1, commit 6be762c4573d467cf3159beda61a8e74cc269a36).
- Re-verified in a fresh verify clone of the committed branch: SHA256SUMS
  all OK, 3x R4 identical (md5 3bcbd71837b1c0ba0baf9c8368aca3a1), and
  `lake build && lake env leanchecker --fresh ButsonBH12AbelianCores`
  RC=0 under the same flock.

## apros gate

- `README.md`: `verify_apros_gate.py --dupes --strict` -> PASS, 0 failures,
  0 warnings.
- PR body: same gate -> PASS, 0 failures, 0 warnings; live fetched body
  re-gated -> PASS 0/0; body identical to the staged file (modulo trailing
  newline); automated-workflow note present exactly once.
- Zero em dashes, zero @-mentions, zero internal IDs, zero host paths,
  zero model names in README and PR body.

## CMS LP finding (honest scope)

The Czifra-Matolcsi-Szolosi positive-definite relaxation for (17,12) is
FEASIBLE over all 459927 Galois constraint classes (column generation
converged; witness weights 23/2, 2/3, 17/6, 1 on four vanishing classes,
sum 16 = n-1). Documented as an explicit negative/obstruction finding: this
relaxation cannot prove nonexistence of BH(17,12). The all-classes
separation claim rests on the floating-point `sep` oracle and is NOT
re-proven exactly; the shipped verifier exactly certifies the witness, the
final 43 constraints (tightest margin exactly 0), and all enumerations.
No unconditional nonexistence of BH(15,12) or BH(17,12) is claimed anywhere;
all nonexistence statements are scoped to bordered abelian-group-developed
cores (plus the 2-row/CMS LP barrier documentation).

## Cleanup

- Staging clone and fresh verify clone deleted post-push.
- Zero orphan background jobs (pgrep-verified: no core_search, no
  run_audit, no leanchecker processes owned by this session).
- Intermediate assembly files removed; audit evidence retained in
  `explore/audit_runs/` (fresh logs + driver log + exact CMS phi table).
