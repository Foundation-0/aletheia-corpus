# Task: Re-Verify Against Live Upstream HEAD & Post PI-Approved 3rd-Party PR Batch (SOP-23)

Working directory: `/dev/shm/ship_3p_approved` (create it; clean up staging clones on exit)
Output receipt (exact path): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/SHIP_3P_APPROVED_BATCH_RECEIPT.md`

## Standing Authorization & Strict SOP-23 Guardrails
The PI explicitly approved posting the staged 3rd-party PR batch on 2026-12-31. Every external GitHub action MUST obey ALL of the following fail-closed rules:
1. **Live `isPrivate == false` & License & `CONTRIBUTING.md` Check:** Verify via `gh api repos/<owner>/<repo>` right before any fork/push/PR. Never fork/push to an unlicensed repo.
2. **Zero Duplicates / Zero Stale Fixes:** Check live upstream `HEAD`, existing open/closed PRs, and open/closed issues FIRST. If a bug or record is already fixed or superseded upstream, record `RESOLVED_UPSTREAM` or `NOT_IMPROVED_AT_HEAD` and skip posting!
3. **Clean Git Identity & Zero Leaks:**
   - Git author/committer: `shahid arifuddin <shahid@askaconsult.com>` (zero `Co-Authored-By`).
   - Zero internal tracking IDs (`LPI-*`, `SOP-*`, `EXP-*`, `AUDIT-*`, `CS-*`, `K-*`, `META-*`, `CLOUD-*`, `ASTRA-*`, `OPUS-*`, `VIBE-*`, `Door *`), zero model/vendor names, zero `/home/` or `/Users/` paths, zero em-dashes (`—`) or en-dashes (`–`), zero `@`-mentions of external users unless replying in-thread.
4. **Mandatory `apros` Writing Gate (`0/0`):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first.
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict <draft_file>` on EVERY PR/issue body before posting, AND re-verify on the live posted body via `gh pr view` / `gh issue view` (`0/0` violations).
   - End every posted PR/issue body with the exact line:
     `Posted via an automated research workflow on behalf of ahrazzle.`

## Targets to Re-Verify & Post (Check all 3; already-live Wave 1 `Cyphrme/factoring-trust#2` and `heht24-cyber/fmm-oblique-records#1` need NO duplicate posts!)

### Target 1: `WissiW/aurel` (MIT)
- Reference report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec28/aurel_ozaki_sm86/ASTRA_AUREL_OZAKI_REPORT.md`
- NOTE: Upstream commit `3917b93c2b` (2026-12-29) ALREADY closed `#1` fixing README byte table + Ozaki FP16 splitters!
- **Check live `HEAD` ONLY for Finding #3 (`half2` strict-aliasing UB in `crates/aurel/ray.cu` / `crates/aurel/carbon_tc.cuh` or sibling `.cuh` files).**
- If Finding #3 is ALREADY fixed at `HEAD`, record `RESOLVED_UPSTREAM` and DO NOT open a PR/issue.
- If Finding #3 is STILL unfixed at `HEAD`, check whether a minimal, rock-solid fix (e.g. `memcpy` or union-free load matching CUDA strict aliasing) compiles/passes cleanly (or if CUDA toolchain check is clean without GPU) -> fork `WissiW/aurel`, open a concise, respectful PR (or focused technical issue if compile-check is unavailable), verify `apros 0/0` staged & live.

### Target 2: `dronperminov/FastMatrixMultiplication` (MIT) — Verified Exact Rational Circuit Records (`math0#476`)
- Reference: merged `Foundation-0/math0#476` (commit `d81ace6ee9e0524631765cb62987c158fa67e6c0`) and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/MATH0_META04_PR_RECEIPT.md` (plus any `C09` / `META-04` exact rational circuit files in `codex_ultra_blitz_dec29/` or `Foundation-0/math0` `main`).
- Clone `dronperminov/FastMatrixMultiplication` to `/dev/shm/ship_3p_approved/fmm`.
- Check its exact repo layout, schema, `CONTRIBUTING.md`, existing open PRs/issues, and best existing addition counts for the exact matrix multiplication shape(s) covered by `math0#476` (`310`-add / `300`-add rational schemes).
- Run `dronperminov/FastMatrixMultiplication`'s OWN upstream verifier on our candidate scheme(s) to confirm 100% exact verification and strict improvement over current `HEAD`!
- Only if it strictly beats current `HEAD` AND passes upstream's verifier with zero schema/format violations: open a clean PR on `dronperminov/FastMatrixMultiplication` following its exact file naming/schema, verified `apros 0/0` staged & live.

### Target 3: `meamy/feynman` — Verified Clifford+T Records (`qcla_adder_10` 90-T / `qcla_com_7` 67-T from `math0#479`)
- Reference: merged `Foundation-0/math0#479` (commit `ec9ac9ba54654b00c9f6eeb0136ad20b4f65cd97`) and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/MATH0_U14_PR_RECEIPT.md`.
- Check `meamy/feynman` license, `CONTRIBUTING.md`, `benchmarks/` directory, and whether `meamy/feynman` accepts benchmark circuit PRs or prefers a concise issue linking our verified circuits / `Foundation-0/math0` study.
- Independently verify both circuits (exact unitary/reversible equivalence + T-count = 90 and 67) against `meamy/feynman`'s `benchmarks/qcla_adder_10.qc` and `benchmarks/qcla_com_7.qc`!
- Only if independently verified 100% equivalent and strictly lower T-count than `meamy/feynman`'s current benchmark/results table: open the appropriate clean PR or concise issue (matching repo convention), verified `apros 0/0` staged & live.

## Cleanup & Receipt (`SHIP_3P_APPROVED_BATCH_RECEIPT.md`, `<= 40` lines)
Remove `/dev/shm/ship_3p_approved` before finishing. Write a crisp receipt table with per-target status (`SHIPPED_PR` / `SHIPPED_ISSUE` / `RESOLVED_UPSTREAM` / `SKIPPED_REASON`), live URLs, commit SHAs, upstream verifier results, and `apros 0/0` confirmation.
