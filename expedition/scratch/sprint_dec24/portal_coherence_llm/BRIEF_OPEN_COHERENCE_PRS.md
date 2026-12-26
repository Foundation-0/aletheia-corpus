# Open 3 Verified P1 Bug-Fix PRs on `project-89/coherence-llm` (`LPI-368`, PI-Approved)

**Scope:** Non-Claude (`H4`), CPU-only (ZERO GPU, ZERO Lean). PI explicitly approved opening all 3 PRs (`2026-12-26T02:34:57-06:00`).

**Inputs:**
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_coherence_llm/PR_CANDIDATES.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_coherence_llm/evidence/patches/{01-qk-norm.patch,02-prefix-causality.patch,03-fold-batch-state.patch}`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_coherence_llm/evidence/{run_r4.sh,verify_candidates.py}`

## Mandatory Pre-PR Gates (`SOP-23` + `SOP-24` `apros`)
1. **Verify Clean Diffs & Regression Tests:**
   - Re-verify all 3 patches apply cleanly onto `project-89/coherence-llm@a32095c4d5c3d94913367ed0063359010e6ccfbb` (`main`) independently (and check if `origin/main` moved; if `main` moved, verify clean rebase/apply!).
   - Run `bash evidence/run_r4.sh` and confirm all 3 fail on base and pass after patch in `-I -B`, `-I -O -B`, and `-I -B -W error`, plus core `pytest` suite (`37 passed, 1 skipped`).
   - Run a **blinded independent code audit** of the 3 patches via `ext_worker_run.py` (`--cli opencode --model opencode/deepseek-v4.1-flash-free` or `--cli commandcode --model tencent/hy4.1-flash` — ZERO Claude, ZERO model/vendor names inside the prompt!) verifying scope, minimality, zero unintended behavior changes, and zero regressions (`PASS` required before opening each PR).
2. **Mandatory `apros` Writing Gate (`SOP-24`):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` completely.
   - Draft 3 concise, direct, honest PR titles & bodies in Raz's natural engineering voice (no stock intros, no hype, zero em-dashes, zero internal IDs like `LPI-*`/`SOP-*`/`R4`/`H4`, zero `/home/` host paths, exact reproduction witness + minimal root-cause fix + verification summary; follow `apros` rules on automated posting / disclosure if required).
   - Run `verify_apros_gate.py --dupes` on all 3 PR body files and require `0/0` clean PASS.
   - Verify `0` host paths, `0` secrets, `0` internal IDs, `0` weights (`WEIGHTS=0`), and Apache-2.0 runtime alignment (`STEWARDSHIP.md` / `LICENSE`).
3. **Fork, Push 3 Independent Branches, Open 3 PRs:**
   - Work in a fresh clean clone `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_coherence_llm/pr_worktree` (do NOT dirty `repo/`).
   - Fork `project-89/coherence-llm` to `ahrazzle/coherence-llm` (`gh repo fork project-89/coherence-llm --clone=false` if not already forked).
   - Create 3 clean branches from upstream `main`:
     1. `fix/olmo2-qk-norm-axis` (Patch 01 + focused unit test if appropriate or exact minimal patch — keep diffs minimal and faithful to verified patches!)
     2. `fix/monoid-fold-prefix-causality` (Patch 02)
     3. `fix/foldkv-batch-remap` (Patch 03)
   - Verify `git diff --check` clean, push each branch to `ahrazzle/coherence-llm`, and open each PR against `project-89/coherence-llm:main` via `gh pr create --repo project-89/coherence-llm --head ahrazzle:<branch> ...`.
   - Record all 3 live PR URLs, commit SHAs, blinded audit verdict, and `apros` check output in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_coherence_llm/OPENED_PRS_RECEIPT.md` (`<=30L`), and log them cleanly in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/UPSTREAM_PR_QUEUE.md`.
