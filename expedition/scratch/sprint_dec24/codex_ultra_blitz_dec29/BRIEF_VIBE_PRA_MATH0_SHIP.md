# Ship PR-A: `studies/nonabelian-2bga-css-192-12-14` -> `Foundation-0/math0`

## Source Directory (DO NOT re-run `lake build` or `leanchecker`!)
`$HOME/.cache/pr_stage/opus08_dedup_ship/math0/studies/nonabelian-2bga-css-192-12-14/`

All 13 Lean 4.37.1 modules ALREADY passed clean `lake build` (`15.46 s`) and `leanchecker --fresh` (`rc=0`, max RSS `702.2 MiB`, `43/43` original signatures preserved, `71/71` standard-axiom only `[propext, Classical.choice, Quot.sound]`), documented in:
`$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/PRA_LEAN_SHARD_RECEIPT.md`
Do NOT run `lake build`, `lean`, or `leanchecker` (GPU worker is running in parallel; strictly zero GPU+Lean overlap!).

## Step-by-Step Shipping Protocol (CPU ONLY: `CUDA_VISIBLE_DEVICES=""`)
1. **Inspect & verify staging repo** `$HOME/.cache/pr_stage/opus08_dedup_ship/math0/`:
   - Check `git status`, `git branch`, `git remote -v`, and rebase/fetch onto latest `origin/main` of `Foundation-0/math0` (or create a clean fresh clone in `$HOME/.cache/pr_stage/math0_pra_ship/` on a new branch `feat/nonabelian-2bga-css-192-12-14` from `origin/main` and copy ONLY `studies/nonabelian-2bga-css-192-12-14/` excluding `lean/.lake/` and `__pycache__/` — a clean fresh clone is cleanest!).
   - Ensure a study-local `.gitignore` ignores `lean/.lake/` and `__pycache__/`. Confirm ZERO `.lake/` and ZERO `__pycache__/` files are tracked!
2. **Zero-Tolerance Leak & Quality Audit** across EVERY tracked file under `studies/nonabelian-2bga-css-192-12-14/`:
   - ZERO `/home/` host paths (`git grep -n '/home/'` = `0` hits).
   - ZERO internal IDs (`OPUS-8`, `ASTRA-*`, `LPI-*`, `SOP-*`, `Track S*`, `EXP-*`, `KG-*`, `CS-*`, `AUDIT-*`).
   - ZERO model/vendor/CLI names (`claude`, `opus`, `codex`, `astra`, `gemini`, `mistral`, `vibe`, `openai`, `anthropic`, etc.) — also omit any model/vendor co-author trailer in the git commit message!
   - ZERO bare `assert` statements in all Python files (AST scan).
   - ZERO secrets / private keys / tokens.
   - Check `README.md` and `REPORT.md` with `apros` gate:
     `python3 -I -B "$HOME/.agents/skills/apros/scripts/verify_apros_gate.py" --dupes --strict <file>`
     If any warnings/failures exist (e.g. em/en dashes, internal IDs, stock AI prose), edit `README.md` / `REPORT.md` cleanly in Raz's voice (`$HOME/.agents/skills/apros/SKILL.md`), re-run `verify_apros_gate.py --dupes --strict` until `0` failures and `0` warnings, and regenerate `SHA256SUMS` (excluding `SHA256SUMS` and `lean/.lake/`).
3. **3× R4 CPU-only parity** (`CUDA_VISIBLE_DEVICES=""`) on `verify_2bga_css_codes.py`:
   - Run `-I -B`, `-I -O -B`, `-I -B -W error`; verify exit 0, empty stderr, byte-identical stdout (`ALL CHECKS PASSED`, `floats_used: false`).
   - Verify `sha256sum -c SHA256SUMS` passes `100%`!
4. **Push branch & open PR to `Foundation-0/math0`**:
   - Draft `PR_BODY.md` in Raz's voice (read `$HOME/.agents/skills/apros/SKILL.md`), summarizing the `[[192, 12, 14]]` weight-6 non-Abelian 2BGA CSS code over `SmallGroup(96, 17)`, exact Python verification, and the 13-module pure-`Init` Lean 4.37.1 proof (`15.46 s` clean `lake build`, `13/13` `leanchecker --fresh` `rc=0`, max `702.2 MiB` RSS, `71/71` standard-axiom only). End with:
     `Posted via an automated research workflow on behalf of ahrazzle.`
   - Gate `PR_BODY.md` with `verify_apros_gate.py --dupes --strict` (`0/0`!).
   - `git push -u origin feat/nonabelian-2bga-css-192-12-14`
   - `gh pr create --repo Foundation-0/math0 --base main --head feat/nonabelian-2bga-css-192-12-14 --title "..." --body-file PR_BODY.md`
   - Re-fetch live PR body via `gh pr view <N> --repo Foundation-0/math0 --json body -q .body` and run `verify_apros_gate.py --dupes --strict` on the live body (`0/0`!).
5. **Fresh-Clone Verification & Stage Cleanup**:
   - Fresh-clone the pushed branch into `$HOME/.cache/pr_stage/math0_pra_fresh_verify/`, confirm `git grep -n '/home/'` = `0`, zero `.lake/` tracked, `sha256sum -c SHA256SUMS` = `100%` OK, and `3× R4` byte-identical stdout matching the staged run!
   - Delete `$HOME/.cache/pr_stage/math0_pra_ship/`, `$HOME/.cache/pr_stage/math0_pra_fresh_verify/`, `$HOME/.cache/pr_stage/opus08_dedup_ship/`, AND ONLY these 8 confirmed already-shipped leftover cache dirs if present in `$HOME/.cache/pr_stage/`:
     `physics0_j1j2_exact`, `cuprate_lean_build`, `door75_evidence`, `pr32_snapshot`, `hf_spotcheck`, `pr_context_verify`, `r4_parity_meta08`, `ref102`.
     (Do NOT delete any other directory in `$HOME/.cache/pr_stage/` or `$HOME/.cache/aletheia-snaps/`!)
6. **Write Final Receipt** to:
   `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/PRA_2BGA_CSS_MATH0_SHIP_RECEIPT.md`
   including PR URL, commit SHA, file count, `SHA256SUMS` count (staged + fresh clone), `3× R4` SHA-256, Lean table summary (citing `PRA_LEAN_SHARD_RECEIPT.md`), `apros 0/0` verdicts (README, REPORT, staged & live PR body), leak scan = 0, and confirmed stage cleanup list.
