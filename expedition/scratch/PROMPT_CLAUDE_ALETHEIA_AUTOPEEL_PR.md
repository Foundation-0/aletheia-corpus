ALETHEIA-SCOPE: systems

# Task: Push Automated SOP-27 Auto-Peel (`K-15`) + PDF Layout Gate PR to `Foundation-0/aletheia`

**Scope:** Systems/tooling PR (`0` `lake build`s). Sync our newly verified Aletheia plugin upgrades into a clean branch-protected PR on `Foundation-0/aletheia` (matching the repo's exact layout).

## 1. Clone & Inspect `Foundation-0/aletheia`
- Clone `https://github.com/Foundation-0/aletheia.git` into `$HOME/.cache/aletheia-work/aletheia_autopeel_pr` (`--depth 20`).
- Inspect the repo layout (`ls -la`, `hooks.json`, `scripts/`, `tests/`, `references/`). Note if `Foundation-0/aletheia` mirrors `$HOME/.gemini/config/plugins/aletheia-research/` directly or inside a subdirectory; place files strictly matching the existing repo layout!
- Create branch `feat/auto-sop27-breakthrough-peel-and-pdf-gate` off `origin/main`.

## 2. Files to Sync (Copy Cleanly from Local Verified Sources; Scrub Any `/home/` Paths or Private Info)
1. `$HOME/.gemini/config/plugins/aletheia-research/scripts/breakthrough_autopeel_check.py` (`1d6cce3e…`)
2. `$HOME/.gemini/config/plugins/aletheia-research/tests/test_breakthrough_autopeel.py` (`c834f4f6…`)
3. `$HOME/.gemini/config/plugins/aletheia-research/hooks.json` (merge ONLY the new `"aletheia-breakthrough-autopeel"` hook cleanly into the repo's `hooks.json` without clobbering unrelated repo differences!)
4. `$HOME/.gemini/config/plugins/aletheia-research/scripts/epistemic_health_check.py` (merge ONLY the `K-15` advisory gate cleanly if `epistemic_health_check.py` exists in repo, or copy if mirrored)
5. `$HOME/Projects/expedition/scripts/pdf_layout_audit.py` (`e92eff6e…` — standalone stdlib + `pdftotext`/`pdfinfo`/`mutool` fail-closed PDF layout & margin overflow gate) -> into `scripts/pdf_layout_audit.py`
6. Updated sections from `$HOME/.gemini/config/plugins/aletheia-research/references/RETRODICTIVE_RECURSIVE_WHY.md` (§7 target-repo persistence + §8 auto-peel hook) and `references/BREAKTHROUGH_CASCADE_PROTOCOL.md` (§4 PDF layout gate + §5 auto-peel hook) -> merge cleanly into repo's `references/` docs.

## 3. Verification Gates (ALL MUST PASS)
- Run `3x -I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`) on `tests/test_breakthrough_autopeel.py` and `scripts/pdf_layout_audit.py --help` (or `--self-test` if supported).
- Validate `hooks.json` via `python3 -I -B -m json.tool`.
- Run `$HOME/.local/bin/aletheia audit-check --safety-scan` on ALL modified/added files (`0` leaks, `0` bare `assert`s, `0` `/home/` paths, `0` private repo mentions, `PYCACHE=0`).
- Verify `AGENTS.md` / `SKILL.md` untouched (or strictly `< 24,000 B`).

## 4. Commit, Push & Open PR
- Commit cleanly (author Ahraz Arifuddin, NO `Co-Authored-By` trailer).
- Push branch `feat/auto-sop27-breakthrough-peel-and-pdf-gate` to `origin`.
- Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and open a crisp `apros` PR on `Foundation-0/aletheia` (`--body-file - <<'EOF' ... EOF`, zero private refs).
- Clean `$HOME/.cache/aletheia-work/aletheia_autopeel_pr` if permitted (otherwise note `WORKTREE_CLEANED=NO`).

## 5. Receipt (Write to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/aletheia_autopeel_pr_receipt.txt`, <=16 lines)
Include: `STATUS`, `PR_URL`, `COMMIT_SHA`, `BRANCH`, `FILES_CHANGED`, `THREE_X_I_PARITY`, `AUDIT_CHECK`, `WORKTREE_CLEANED`.
