# MATH0 OPUS S05 PR Receipt — CoreCertKernelV2 Tier-1

**PR:** https://github.com/Foundation-0/math0/pull/492 (OPEN)
**Branch:** `feat/corecert-kernel-v2-tier1`
**Commit:** `72bcb301` ("Add CoreCertKernelV2 Tier-1: 345 pure-Init Lean 4.37.1 theorems")
**Study path:** `studies/corecert-kernel-v2-tier1/` (8 files: root module, K9.lean, K11a.lean, GapRows.lean, lakefile.toml, lean-toolchain, README.md, SHA256SUMS)

## K-10 decision

`scratch/K10.lean` was inspected and left OUT of the shipped package. Confirmed blockers (build_logs/round4.out): four `(kernel) excessive memory consumption` errors on the d=540 `decide +kernel` cap theorems `line5_ok`…`line8_ok` (lines 343-349, peak RSS 1.5 GB) plus one `Unknown identifier a1` script error (line 463). The proposed fix (shard the hF tables, kernel-check only k < K0 = 323/324 via the Pell bound) is deeper proof work, not a quick fix. README.md and the PR body state honestly that this PR delivers the 345-theorem Tier-1 core (K9 + K11a + GapRows) while Landau K-10 remains open follow-up.

## Build / fresh-check receipts (workdir, under flock on ~/.cache/aletheia-pools/lean.lock)

Heavy-model-loader lock checked idle first; lean.lock acquired 2026-12-30T00:02:21Z.

- `lake build`: RC=0 ("Build completed successfully (11 jobs)").
- `leanchecker --fresh CoreCertKernelV2.K9`: RC=0.
- `leanchecker --fresh CoreCertKernelV2.K11a`: RC=0.
- `leanchecker --fresh CoreCertKernelV2.GapRows`: RC=0.
- `leanchecker --fresh CoreCertKernelV2`: RC=0.
- `#print axioms` (AXIOMS_RC=0): `famG_pos`, `dichotomy`, `hookLaw`, `lockArithmetic`, `noNormOne`, `hermitianBound`, `planeBound` depend only on [propext, Classical.choice, Quot.sound]; `pairData` depends on no axioms. Zero custom axioms.
- Token scan of all package files: 0 `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`implemented_by`/`partial`. Imports: only `Init` (root module imports the three local modules). Theorem counts: K9=42, K11a=50, GapRows=253, total 345.
- Full log: `build_logs/final_locked.out`.

## Fresh verify clone of the pushed commit (72bcb30)

Clone under `~/.cache/pr_stage/math0_corecert_v2/verify`, lock acquired 2026-12-30T00:08:40Z:

- `sha256sum -c SHA256SUMS`: RC=0 (all 7 files OK).
- `lake build`: RC=0 (11 jobs).
- `leanchecker --fresh` on CoreCertKernelV2, .K9, .K11a, .GapRows: all RC=0.

## apros gate

`python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict`:

- README.md: PASS, 0 failures, 0 warnings.
- PR body (staged file): PASS, 0 failures, 0 warnings.
- PR body (live, re-fetched via `gh pr view 492 --json body`): PASS, 0 failures, 0 warnings. Zero em dashes, zero @-mentions, zero internal IDs/host paths/model names; ends with the plain automated-workflow disclosure line.

## Cleanup

`~/.cache/pr_stage/math0_corecert_v2` deleted after the PR was opened and the live body re-verified.
