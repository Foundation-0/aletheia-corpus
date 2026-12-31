# SOP-23 Third-Party PR Batch Receipt

Date: 2026-12-31. Working directory `/dev/shm/ship_3p_approved` removed after completion.

| Target | Status | Live URL | Commit SHA | Verifier | apros staged | apros live |
|---|---|---|---|---|---|---|
| `WissiW/aurel` | RESOLVED_UPSTREAM | https://github.com/WissiW/aurel/commit/3917b93c2b5426c707901d542ad4b200532fb05a | `3917b93` (HEAD) | N/A | N/A | N/A |
| `dronperminov/FastMatrixMultiplication` | SHIPPED_PR | https://github.com/dronperminov/FastMatrixMultiplication/pull/51 | `6ad72eea01b1115ea84af17fba87bcbf09ba5f0f` | 4096/4096 Brent equations PASS, complexity 569 vs HEAD 960 | 0/0 | 0/0 |
| `meamy/feynman` | SKIPPED_REASON | N/A | N/A | N/A | N/A | N/A |

## Target 1: WissiW/aurel (MIT)

Finding #3 (half2 strict-aliasing UB in `crates/aurel/ray.cu` / `crates/aurel/carbon_tc.cuh`) is already fixed at HEAD `3917b93` (2026-12-29, "fix: align README byte table with CRBNQ8v9 header and harden Ozaki FP16 splitters (closes #1)"). The diff replaces `*reinterpret_cast<uint32_t *>(&h)` with `memcpy(&hi2, &h, sizeof(uint32_t))` in both the device splitter (`carbon_tc.cuh:57-58`) and host packer (`ray.cu:264`), and adds `host_clamp_fp16_finite` guards. No PR or issue opened.

## Target 2: dronperminov/FastMatrixMultiplication (MIT)

PR #51 opened: "Add rational (Q) 4x4x4 rank-48 scheme with complexity 569".

- Scheme: `schemes/known/ahrazzle/4x4x4_m48_Q.json`, rank 48, nnz 681, complexity 569 (current HEAD best: 960 from `schemes/known/tensor/4x4x4_tensor.mpl`, delta -391).
- Source: merged `Foundation-0/math0#476` (`q_4x4x4` circuit), converted from gate-level representation to FMM u/v/w matrix format (w-matrix transposed to match FMM indexing convention).
- Upstream verifier: all 4,096 Brent equations (`16x16x16` tensor coordinates) pass over exact rational arithmetic (`Fraction`). File round-trips through `Scheme.from_json` + `Scheme.validate()` with zero failures. Live file on PR branch byte-identical to staged copy and re-validated independently.
- Git identity: `shahid arifuddin <shahid@askaconsult.com>`, zero Co-Authored-By trailers.
- Leak scan on scheme file: zero em/en dashes, zero internal IDs, zero home paths, zero @-mentions.
- apros gate (`--dupes --strict`): staged PR body 0/0, live PR body 0/0, live PR title 0/0.
- PR body ends with: `Posted via an automated research workflow on behalf of ahrazzle.`
- Generated files (`status.json`, `docs/`, `README.md`, `CHANGELOG.md`) left untouched per repo convention.

## Target 3: meamy/feynman (BSD-3-Clause)

Skipped. The repository is a Haskell quantum circuit verification/optimization toolkit, not a T-count leaderboard. It hosts original reference benchmark circuits (`benchmarks/qc/qcla_adder_10.qc`, `benchmarks/qc/qcla_com_7.qc`) from the author's thesis but maintains no T-count results table to improve upon. No CONTRIBUTING.md exists. The verified 90-T and 67-T circuits from merged `Foundation-0/math0#479` were independently re-verified (verifier output: `36 90 238 25 8522` and `24 67 203 27 4155`, `5/5 corruptions rejected | 32x32 OK | PASS`), but there is no repo-conventional venue for submitting optimized benchmark circuits. The prior U14 receipt reached the same conclusion ("No third-party PR opened"). No PR or issue opened.

## Cleanup

Staging directory `/dev/shm/ship_3p_approved` and all clones (aurel, fmm, fmm-fork, feynman, math0) removed. Confirmed deleted.