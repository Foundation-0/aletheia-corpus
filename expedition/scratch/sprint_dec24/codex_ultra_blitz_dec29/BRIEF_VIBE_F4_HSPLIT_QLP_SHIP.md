# Ship Verified F4 Hermitian Rank-Split Bounds Study (PR-B) to Foundation-0/quotient-lp-bounds

**Target Repo:** `Foundation-0/quotient-lp-bounds`
**Staged Repo Dir:** `$HOME/.cache/pr_stage/opus08_dedup_ship/quotient_lp` (branch `feat/f4-hermitian-rank-split-bounds`, study path `studies/f4-hermitian-rank-split-bounds/`)
**Draft PR Body Reference:** `$HOME/.cache/pr_stage/opus08_dedup_ship/work/prB_pr_body.md`
**Lean Verification Log (ALREADY PASSED 100%):** `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus08_prB_lean_verify.log`
  - `lake build`: PASS (`2m27s`, all 7 theorems depend ONLY on `[propext, Classical.choice, Quot.sound]`: `cell_98_16_d61`, `noCode_98_16_d61`, `noCode_116_7_d83`, `noCode_143_13_d97`, `noCode_191_10_d136`, `noCode_195_10_d139`, `noCode_197_7_d144`).
  - `leanchecker --fresh`: PASS `rc=0` on ALL 4 modules (`LibPart` `34.7s`, `CertData` `2m41s`, `LPPart` `43.0s`, `Main` `3m05s`).
**Fresh-Clone Verification Dir (MUST use this, NEVER `/tmp`):** `$HOME/.cache/pr_stage/f4_hsplit_fresh_verify`
**CRITICAL:** Do NOT delete `$HOME/.cache/pr_stage/opus08_dedup_ship/`! It still contains another unshipped study (`math0/`). Delete ONLY `$HOME/.cache/pr_stage/f4_hsplit_fresh_verify/` when done!
**Receipt to write:** `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/F4_HERMITIAN_RANK_SPLIT_QLP_SHIP_RECEIPT.md`

## Step-by-Step Requirements (Zero Shortcuts)
1. **Read `apros` skill FIRST:** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`.
2. **Check `origin/main` & Repo Hygiene on `Foundation-0/quotient-lp-bounds`:**
   - Check `git fetch origin` in `$HOME/.cache/pr_stage/opus08_dedup_ship/quotient_lp` and verify no open PR already covers `f4-hermitian-rank-split-bounds` (`gh pr list -R Foundation-0/quotient-lp-bounds --state all --limit 15`).
   - Rebase or branch cleanly off `origin/main` if `origin/main` moved ahead (without losing any file in `studies/f4-hermitian-rank-split-bounds/`).
   - **CRITICAL:** Make sure `.lake/` build artifacts inside `studies/f4-hermitian-rank-split-bounds/lean/.lake/` are NOT committed (add `.lake/` to `.gitignore` or remove from git index; do NOT delete `lean/.lake` before you finish if not needed, just ensure `git status` excludes `.lake/` and `__pycache__/`!).
3. **Hard Leak & Quality Gate (ZERO Tolerance):**
   - Scan EVERY file to be committed under `studies/f4-hermitian-rank-split-bounds/` (excluding `.lake/`):
     * **ZERO** `/home/<user>` paths!
     * **ZERO** internal IDs (`OPUS-8`, `ASTRA-*`, `LPI-*`, `SOP-*`, `Track S*`, `EXP-*`, `KG-*`, `CS-*`, `AUDIT-*`)!
     * **ZERO** model/vendor/CLI names (`claude`, `opus`, `codex`, `astra`, `gemini`, `mistral`, `vibe`, etc.)!
     * **ZERO** bare `assert` statements in Python scripts (AST check)!
     * **ZERO** secrets, `WEIGHTS=0`, ZERO em/en dashes (`—`/`–`) in authored `.md` docs!
   - Gate `studies/f4-hermitian-rank-split-bounds/README.md` with `python3 -I -B "$HOME/.agents/skills/apros/scripts/verify_apros_gate.py" --dupes --strict` (`0` failures, `0` warnings — fix any violations without altering mathematical numbers!).
   - Generate `studies/f4-hermitian-rank-split-bounds/SHA256SUMS` covering all committed files inside that study directory (excluding `SHA256SUMS` and `.lake/`) and confirm `sha256sum -c SHA256SUMS` passes 100%.
4. **Verify `3x R4` Parity on `verify_f4_hsplit_sweep.py` (CPU ONLY, `CUDA_VISIBLE_DEVICES=""`):**
   - Run `python3 -I -B verify_f4_hsplit_sweep.py`, `python3 -I -O -B verify_f4_hsplit_sweep.py`, and `python3 -I -B -W error verify_f4_hsplit_sweep.py` (check its CLI flags first with `--help` or reading the file — never assume arguments!). Confirm exit 0, empty stderr, and byte-identical stdout across all 3 runs!
   - Do NOT re-run `lake build` or `leanchecker` (already verified `rc=0` in `opus08_prB_lean_verify.log`!).
5. **Commit, Push, Open PR, and Fresh-Clone Verify:**
   - Stage ONLY clean study files (`git status` verified zero `.lake/` and zero `__pycache__/`).
   - Commit cleanly on `feat/f4-hermitian-rank-split-bounds`.
   - Push via standalone `git push -u origin feat/f4-hermitian-rank-split-bounds` (no chained operators).
   - Prepare `PR_BODY.md` (based on `work/prB_pr_body.md`, updated with the verified `lake build` + `leanchecker --fresh` `rc=0` results across all 4 modules `LibPart`, `CertData`, `LPPart`, `Main` and `3x R4` SHA-256, ending with `Posted via an automated research workflow on behalf of ahrazzle.`).
   - Verify `verify_apros_gate.py --dupes --strict PR_BODY.md` returns **`0` failures, `0` warnings** BEFORE opening PR.
   - Open PR on `Foundation-0/quotient-lp-bounds` via `gh pr create`.
   - Immediately re-fetch live PR body via `gh pr view <num> -R Foundation-0/quotient-lp-bounds --json body --jq .body > live_pr_body.md` and verify `verify_apros_gate.py --dupes --strict live_pr_body.md` returns **`0` failures, `0` warnings**!
   - Fresh-clone `feat/f4-hermitian-rank-split-bounds` into `$HOME/.cache/pr_stage/f4_hsplit_fresh_verify/`, confirm:
     * `git grep -n '/home/' studies/f4-hermitian-rank-split-bounds/` returns **0 hits**,
     * `sha256sum -c SHA256SUMS` passes 100%,
     * `3x R4` parity on `verify_f4_hsplit_sweep.py` passes byte-identically in the fresh clone!
6. **Cleanup & Receipt:**
   - Delete ONLY `$HOME/.cache/pr_stage/f4_hsplit_fresh_verify/` (do NOT touch `opus08_dedup_ship/`!).
   - Write `F4_HERMITIAN_RANK_SPLIT_QLP_SHIP_RECEIPT.md` with PR URL, commit SHA, branch, file count, `SHA256SUMS` count, `3x R4` SHA-256, Lean `lake build` + `leanchecker --fresh` summary, `apros 0/0` verdicts, and `0`-leak confirmation.
