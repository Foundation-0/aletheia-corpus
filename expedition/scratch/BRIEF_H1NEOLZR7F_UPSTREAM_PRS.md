# Brief: Greenlit Upstream Value PRs to `h1neolzr7f` Permissive Repos (`SOP-23` + `SOP-24`)

**Role:** Precision Upstream Contributor & Verification Engineer (`gemini-4-neon-xhigh`)
**PI Authorization:** Explicitly greenlit (`2026-12-12T20:52Z`) to open high-value verified PRs to `h1neolzr7f` permissive repos (`MIT` / `Apache-2.0` ONLY — NEVER touch GPL/AGPL repos!).
**Constraints:**
- `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `python3 -I -B`, `< 600 MiB` peak RSS.
- **MANDATORY `SOP-24` (`apros`):** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` BEFORE writing any PR title, PR body, commit message, or prose!
- **STRICT `SOP-23` Hygiene:** Check each repo's `LICENSE`, `CONTRIBUTING.md`, open PRs (`gh pr list`), and open issues (`gh issue list`) first. **ZERO** internal IDs (`LPI-*`, `SOP-*`, `Portal 581`, `B29`, `EXP-Q*`, `Track S*`, `AUDIT-*`, `K-11`), **ZERO** `/home/<user>` paths, **ZERO** secrets, **ZERO** unverified claims, **100%** reproducible exact tests!
- Keep **1 clean, surgical, self-contained PR per repo** (fork under `ahrazzle` with `gh repo fork` if push access is fork-based, branch cleanly off upstream `main`).

## Target Repos & Verified High-Value Contributions

### Target 1 (Priority #1): `h1neolzr7f/lean-harness-audit` (`MIT`)
- Local clone already available at `[REDACTED_SECRET:unix_home_path]/Projects/portal-h1neolzr7f/lean-harness-audit` (fetch latest upstream `origin/main` first!).
- **Verified Bug (`preflight.py:148`):** Guillemet-escaped identifiers such as `«sorryAx»` and `«bv_decide»` (and check related Lean 4 identifier-escaping / comment / Unicode bypasses!) compile cleanly in Lean 4.36.0 while `preflight.py` reports `findings=[]`.
- **Implementation & Verification:**
  - Read `preflight.py` and the full test suite carefully so the fix fits the exact architecture and coding style of the repo.
  - Fix the identifier/token scanning so guillemet-escaped / underscore-masked forbidden axioms & tactics (e.g., `«sorryAx»`, `«bv_decide»`, `«native_decide»`, etc.) are accurately detected with zero false positives on comments/strings/harmless identifiers.
  - Add clean, focused regression tests AND run the repo's ENTIRE test suite + a live Lean 4.36.0 reproduction check (confirming the bypass compiles in Lean 4.36.0 and is now caught with 0 false positives!).
  - Open 1 clean, `apros`-written PR to `h1neolzr7f/lean-harness-audit` with the exact reproducer & verification output.

### Target 2 (Priority #2): `h1neolzr7f/veric-systems` (`Apache-2.0`)
- Local clone already available at `[REDACTED_SECRET:unix_home_path]/Projects/portal-h1neolzr7f/veric-systems` (fetch latest upstream `origin/main` first!).
- **Verified Issue (`include/vs_crouting.h:169-189`):** The 2-block stride permutation `S_64` traps 1-sparse spikes in at most `2` blocks (leaving `66.7%–91.7%` of blocks unmixed for `B >= 3` blocks), and applies double `1/sqrtf(128)` scaling instead of an exact dyadic `2^-7` factor on 2-pass `B=128` FWHT.
- **Implementation & Verification:**
  - Inspect ALL files referencing `vs_crouting.h`, tests, benchmarks, and Lean 4 proofs in `veric-systems` BEFORE editing! Do NOT break any existing Lean theorem, C99 API contract, or benchmark.
  - Design the cleanest, most idiomatic upstream contribution (either fixing the mixing stride / scaling directly if tests/Lean align cleanly, OR adding a backwards-compatible dyadic Monarch-stride cross-block mixer + exact `2^-7` scaling helper + full regression test demonstrating 1-sparse mixing across all `B >= 3` blocks and exact L2 norm preservation!).
  - Compile and verify ALL C99 tests (`-Wall -Wextra -Werror`, ASan/UBSan) and any Lean/Python checks in `veric-systems` (`100% PASS`).
  - Open 1 clean, `apros`-written PR to `h1neolzr7f/veric-systems` with exact measured before/after mixing & precision numbers.

### Target 3 (Optional — ONLY If Unmistakably High-Value & Fast):
- Briefly check `h1neolzr7f/veriroute-sq8-dynamic-ann` (Apache-2.0/MIT — verify license!) and `h1neolzr7f/spectr-gbv-erratum-zerosort` / `h1neolzr7f/geovec-math-flow` (MIT) ONLY if Targets 1 & 2 finish fast and you find a genuine, live-reproduced bug or edge-case hazard (e.g., `CacheLineEF` span guard edge case, boundary overflow, or Lean/C99 mismatch). If nothing rises to rock-solid upstream quality, STOP at Targets 1 & 2 — never open filler PRs!

## Final Ledger & Receipt
1. Update the `h1neolzr7f/*` rows in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/UPSTREAM_PR_QUEUE.md` with the live PR URLs, commit SHAs, and test verification receipts, then verify `aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/UPSTREAM_PR_QUEUE.md --safety-scan --include-host-hygiene` exits `0`.
2. Write compact `<= 28`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_H1NEOLZR7F_UPSTREAM_PRS_DEC12.md`.
3. Final turn: call `post_message` (`<= 8` lines, `<= 1,500 B`, `[done]` with PR URLs, SHAs, test verdicts, receipt path) AND `swarm_wait(since=<head>)` in the SAME final turn.
