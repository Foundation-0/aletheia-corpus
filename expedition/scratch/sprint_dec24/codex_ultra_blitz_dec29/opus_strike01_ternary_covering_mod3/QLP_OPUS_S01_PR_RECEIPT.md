# PR Receipt: Mixed Ternary/Binary Covering Code Lower Bounds

## PR URL

https://github.com/Foundation-0/quotient-lp-bounds/pull/49

## Commit SHA

`751cfbd36a6345b0c0cbfb0021a2125033fd021b`

Branch: `feat/ternary-covering-mod3-certs`
Base: `main`

## Strict Beats (N1) vs Matches (N0)

### N1: 19 strict improvements over ALL prior art

| R | t | b | Certified | Prior Best | Margin | Prior Source |
|---|---|---|-----------|------------|--------|--------------|
| 1 | 1 | 13 | 1555 | 1549 | +6 | van Lint-van Wee Thm 5 |
| 1 | 3 | 11 | 3138 | 3134 | +4 | van Lint-van Wee Thm 5 |
| 1 | 4 | 10 | 4502 | 4497 | +5 | van Lint-van Wee Thm 5 |
| 1 | 5 | 9 | 6399 | 6389 | +10 | van Lint-van Wee Thm 5 |
| 1 | 7 | 7 | 13143 | 13122 | +21 | van Lint-van Wee Thm 5 |
| 1 | 9 | 5 | 27171 | 27129 | +42 | van Lint-van Wee Thm 5 |
| 1 | 11 | 3 | 56499 | 56417 | +82 | van Lint-van Wee Thm 5 |
| 2 | 1 | 13 | 225 | 223 | +2 | van Lint-van Wee Thm 5 |
| 2 | 2 | 12 | 296 | 294 | +2 | van Lint-van Wee Thm 5 |
| 2 | 3 | 11 | 381 | 380 | +1 | math0 merged study |
| 2 | 4 | 10 | 514 | 512 | +2 | van Lint-van Wee Thm 5 |
| 2 | 5 | 9 | 714 | 711 | +3 | van Lint-van Wee Thm 5 |
| 2 | 7 | 7 | 1279 | 1277 | +2 | van Lint-van Wee Thm 5 |
| 2 | 8 | 6 | 1776 | 1772 | +4 | van Lint-van Wee Thm 5 |
| 2 | 11 | 3 | 4579 | 4575 | +4 | van Lint-van Wee Thm 5 |
| 3 | 2 | 12 | 60 | 59 | +1 | van Lint-van Wee Thm 5 |
| 3 | 3 | 11 | 79 | 78 | +1 | math0 merged study |
| 3 | 6 | 8 | 158 | 157 | +1 | van Lint-van Wee Thm 5 |
| 3 | 7 | 7 | 206 | 205 | +1 | van Lint-van Wee Thm 5 |

### N0: 16 matches or weaker (no overclaim)

| R | t | b | Certified | Best Known | Note |
|---|---|---|-----------|------------|------|
| 1 | 2 | 12 | 2269 | 2269 | ties vLvW Thm 5 |
| 1 | 13 | 1 | 118098 | 118098 | reproduces known exact value |
| 2 | 6 | 8 | 959 | 961 | below math0 by 2 |
| 2 | 9 | 5 | 2497 | 2504 | below math0 by 7 |
| 2 | 10 | 4 | 3340 | 3341 | below math0 by 1 |
| 2 | 12 | 2 | 6671 | 6689 | below math0 by 18 |
| 2 | 13 | 1 | 9010 | 9020 | below math0 by 10 |
| 3 | 1 | 13 | 45 | 45 | ties vLvW Thm 5 |
| 3 | 4 | 10 | 99 | 99 | ties vLvW Thm 5 |
| 3 | 5 | 9 | 124 | 125 | below math0 by 1 |
| 3 | 8 | 6 | 277 | 277 | ties math0 |
| 3 | 9 | 5 | 371 | 373 | below math0 by 2 |
| 3 | 10 | 4 | 477 | 479 | below math0 by 2 |
| 3 | 11 | 3 | 616 | 617 | below math0 by 1 |
| 3 | 12 | 2 | 820 | 821 | below math0 by 1 |
| 3 | 13 | 1 | 1182 | 1186 | below math0 by 4 |

## 3x R4 Verification Hashes

All three parity modes produce byte-identical output:

| Mode | Command | RC | Output SHA-256 |
|------|---------|-----|----------------|
| 1 | `python3 -I -B` | 0 | `a2f501a6f64f4a4bd39900aef651fd9a280ceb9fd65d00da7a8a78864e2b3b50` |
| 2 | `python3 -I -O -B` | 0 | `a2f501a6f64f4a4bd39900aef651fd9a280ceb9fd65d00da7a8a78864e2b3b50` |
| 3 | `python3 -I -B -W error` | 0 | `a2f501a6f64f4a4bd39900aef651fd9a280ceb9fd65d00da7a8a78864e2b3b50` |

Verifier SHA-256: `f9593f939d501ffaee05f89c7cb0b83de941fb2a4bc8bd3b91045c529622d78d`

Results: 35 cells verified, 0 failures. 1074/1074 adversarial mutations
rejected. 70/70 constraint ablations load-bearing. 57 small explicit covering
codes checked pointwise. Zero bare asserts. Zero floats in verification path.

Fresh-clone re-verification of pushed commit `751cfbd`: all 3 modes RC=0,
identical output hash `a2f501a6...`, verifier hash `f9593f93...` (matches).

## Lean Certification

Module: `TernaryCoveringMod3.lean`
Lean version: 4.37.1 (`leanprover/lean4:v4.37.1`)
Imports: `Init` only
Forbidden constructs: 0 `sorry`, 0 `admit`, 0 `axiom`, 0 `native_decide`, 0 `unsafe`

Theorem count: 8
- `lp_dual_soundness`: division-free LP dual soundness (zero axioms)
- `ceil_bound_equiv`: ceil bound equivalence (zero axioms)
- `sphere_covering_1_2_1`, `sphere_covering_2_1_1`, `sphere_covering_1_3_1`: worked examples (zero axioms)
- `all_n1_strict`: all 19 N1 certificates strictly beat prior best (zero axioms)
- `n1_count`: exactly 19 N1 certificates (zero axioms)
- `all_n1_sum14`: all N1 cells have t+b=14 (zero axioms)

`leanchecker --fresh TernaryCoveringMod3`: RC=0 (both in original build and
fresh-clone re-verification of pushed commit).

Lean file SHA-256: `5beb4c4a5f5f6c2d73cf6b8e623838609cb39730db268876e797ead78b25ec92`

## apros Gate Result

Command: `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict`

| File | Failures | Warnings | RC |
|------|----------|----------|-----|
| `README.md` | 0 | 0 | 0 |
| `PR_BODY.md` | 0 | 0 | 0 |

Zero em dashes. Zero @-mentions. Zero internal IDs. Zero home-directory paths.
Zero model/vendor/CLI names. PR body ends with automated posting disclosure.

## Prior Art Sources Checked

- Keri mixed tables (Nov 2011)
- Shao et al. (Zenodo 25434359, covers only b+t <= 13)
- van Lint and van Wee (1991) Theorem 5 (independent implementation)
- Foundation-0/math0 PR #402 (merged 2026-12-29) mixed.tsv lower bounds
- Foundation-0/math0 all open PRs (no t+b=14 mixed covering bounds found)
- Foundation-0/quotient-lp-bounds main (no ternary covering content)
- Foundation-0/quotient-lp-bounds all open PRs (PR#41 has pure-alphabet
  covering codes, not mixed; PR#45 is ternary linear code upper bounds)
- Sphere-covering bound (computed exactly)

## Cleanup

Staging directory `$HOME/.cache/pr_stage/qlp_opus_s01` removed post-push.
Fresh-clone verification directory `/tmp/qlp_verify_fresh` removed.
