# Resume & Ship PR: Spherical t-Designs on S2/S3/S4 + 5 Algebraic SIC-POVMs (`Foundation-0/quotient-lp-bounds`)

Workspace: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door70_spherical_tdesigns_wave2`
Existing PR Stage: `$HOME/.cache/pr_stage/quotient-lp-door70` (git clone in `$HOME/.cache/pr_stage/quotient-lp-door70/repo`, branch `feat/spherical-designs-high-strength`).

## Why you are resuming
A previous run timed out only because it ran the 3-mode R4 parity script (`-I -B`, `-I -O -B`, `-I -B -W error`) repeatedly (`r4_run1.out` and `r4_run2.out` BOTH already passed all three modes with byte-identical receipt SHA `7daf72b4197f6f8c7e7a6d6cc075286b43e96a91ea1b7a68af60e92cfbd89974`!).
**DO NOT re-run the full R4 script unless you modify a `.py` or certificate file.**

## Steps to Finish & Ship Cleanly
1. Inspect `$HOME/.cache/pr_stage/quotient-lp-door70/repo` (`git status`, `git log -n 2`, `ls studies/`), `pr_title.txt`, `pr_body.md`, and `r4_run1.out`. Verify `git diff` / files match the workspace deliverables with zero logs/caches/internal scratch files (`.lake/`, `lake-manifest.json`, `*.log`, `__pycache__` MUST NOT be committed).
2. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and run:
   `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/verify_apros_gate.py" --dupes --strict <README.md> "$HOME/.cache/pr_stage/quotient-lp-door70/pr_title.txt" "$HOME/.cache/pr_stage/quotient-lp-door70/pr_body.md"`
   Fix any failure (zero em dashes, zero `@`-mentions, zero internal IDs `Door *`/`META-*`/`CLOUD_*`/`LPI-*`/`SOP-*`/`CS-*`/`KG-*`/`Track S*`, zero `/home/<user>` paths, zero model/vendor/CLI names). Also grep the staged study files for `/home/` or internal IDs.
3. Run Lean 4.37.1 verification on the exact committed `.lean` bytes inside the study directory via:
   `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --pool lean --min-mem-gib 10 --timeout-seconds 900 -- bash -lc 'lake build && lake env leanchecker --fresh <ModuleName>'`
   (Check exact module name from `lakefile.lean`; confirm `RC=0` and `0` sorry/admit/axiom/native_decide/unsafe). Delete `.lake/` and `lake-manifest.json` immediately after Lean passes.
4. Confirm `SHA256SUMS` matches all committed study files (`sha256sum -c SHA256SUMS`).
5. Commit (if needed) on `feat/spherical-designs-high-strength`, push to `origin`, and open PR via `gh pr create --repo Foundation-0/quotient-lp-bounds --title "$(cat ...)" --body-file ...`.
6. Fetch live PR title + body via `gh pr view` and re-run `verify_apros_gate.py --dupes --strict` (`0` failures). Verify `headRefOid` matches local HEAD.
7. Delete `$HOME/.cache/pr_stage/quotient-lp-door70` cleanly (`rm -rf`).
8. Write `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door70_spherical_tdesigns_wave2/QUOTIENT_LP_DOOR70_PR_RECEIPT.md` with live PR URL, branch, commit SHA, Lean theorem count & `leanchecker RC=0`, R4 SHA `7daf72b4...` & mutation count, and live `apros 0/0` receipt.
