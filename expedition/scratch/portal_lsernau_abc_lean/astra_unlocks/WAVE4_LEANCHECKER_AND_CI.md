# Wave-4 leanchecker + Live CI Check

- Date UTC: 2026-12-18 (session)
- Tool: `leanchecker` from `[REDACTED_SECRET:unix_home_path]/.elan/toolchains/leanprover--lean4---v4.36.0/bin/leanchecker`
- Oleans: `astra_unlocks/wave4_erdos/.out/*.olean` (NOT in `repo/.lake/build/lib/lean`)
- LEAN_PATH: `wave4_erdos/.out` + `astra_unlocks/.verify/4.36.0` + `repo/.lake/build/lib/lean` + all `repo/.lake/packages/*/.lake/build/lib/lean` + math0 SP build + `$LEAN_SYSROOT/lib/lean`

## 1. leanchecker results (replay mode, exact exit codes)

| Module | RC | Elapsed |
|---|---|---|
| `Erdos367FromAbc` | 0 | 12s |
| `Erdos935FromAbc` | 0 | 5s |
| `Erdos393FromAbc` | 0 | 4s |
| `Erdos364FromAbc` | 0 | 4s |
| `Wave4ABC` | 0 | 5s |
| `Wave4Block` | 0 | 4s |
| `Wave4Factorial` | 0 | 4s |

**VERDICT: 7/7 PASSED (RC=0).** All four Wave-4 Erdős modules plus the three Wave-4 support modules kernel-verify cleanly under v4.36.0.

## 2. Live CI status (read-only `gh pr view`)

| PR | Title (short) | State | CI |
|---|---|---|---|
| google-deepmind/formal-conjectures#10794 | Fermat–Catalan from abc | OPEN | All checks SUCCESS/SKIPPED (check-changes, cla/google); no reviews/comments |
| facebookresearch/atlas-lean#59229 | Erdős #936/#977/#364 from abc | OPEN | **Meta CLA Check = ACTION_REQUIRED** — bot `meta-cla` requests CLA signature before merge; `public-references` still IN_PROGRESS |
| Foundation-0/math0#190 | ABC constant + Erdős #936/#977/#367/#935 closures | OPEN | No failures; many verify-* checks SUCCESS, several still IN_PROGRESS (coxeter-600cell, echelon-delsarte-schur, mesanet-2dca, strongly-poly-lp-parity across 3.11/3.12/3.13) |
| lsernau/abc-lean#1 | Sharpen explicit ABC constant | OPEN | No checks reported yet; no reviews/comments |

**Action item:** atlas-lean#59229 is blocked on the Meta CLA signature ( ACTION_REQUIRED ), not on code/CI failures.
