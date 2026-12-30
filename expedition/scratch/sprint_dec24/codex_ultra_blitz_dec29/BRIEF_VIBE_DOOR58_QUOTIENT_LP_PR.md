# Mission: Compile CohnElkiesSOS.lean (--pool lean) & Ship Door 58 Exact-Rational Cohn-Elkies Sphere-Packing Atlas (d=2..36) to Foundation-0/quotient-lp-bounds

## CRITICAL K-06 PRE-FLIGHT CHECK
Before running `lake build` or `leanchecker`, verify `host_resource_guard.py --status` shows `heavy=0/1` (ZERO GPU jobs running!) AND run `lake build` + `leanchecker --fresh` ONLY via:
`python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --pool lean --min-mem-gib 10 --timeout-seconds 900 -- ...`

## Source Payload
`$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door58_cohn_elkies_exact_sos/`
Inspect `STAGING.md` inside that directory first to follow its exact verification steps and file allowlist!

## Target Repository & Staging Rules
- **Repo:** `Foundation-0/quotient-lp-bounds`
- **Branch:** `feat/cohn-elkies-exact-rational-sos-d2-36` (off fresh `origin/main`)
- **Destination directory:** `studies/cohn-elkies-exact-sos-d2-36/` (do NOT modify existing studies!)
- **Stage ONLY in `$HOME/.cache/pr_stage/quotient-lp-door58/`** (NEVER `/tmp`). Delete after live PR verification!
- **Exclude:** `astra_ultra_door58_sos.log`, `vibe_*.log`, `.lake/`, `__pycache__`, `.pyc`, and any file `> 15 MB`.

## Mandatory Cleanliness, Lean Build & Verification
1. **Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first.** Apply `apros` strictly to ALL external prose (PR title, PR body, `README.md`, `REPORT.md`, `ENERGY.md`, `STAGING.md`): Raz's voice, zero em dashes (`—`), zero `@`-mentions, zero internal IDs (`Door 58`, `door58`, `D58`, `LPI-*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`), zero `/home/<user>` paths, zero model/vendor/CLI names, zero duplicate URLs under `--dupes`.
2. **Public renames & scrub:**
   - Rename `DOOR58_COHN_ELKIES_REPORT.md` -> `REPORT.md`, `verify_door58_cohn_elkies_exact.py` -> `verify_cohn_elkies_exact.py` (update all references in `check_parity.sh`, `STAGING.md`, `README.md`, `REPORT.md`, `ENERGY.md`, etc. consistently!).
   - Scrub `Door 58` / `door58` / `D58` from Lean namespaces, comments, Python scripts, and Markdown docs! Confirm `git grep -iE 'door.?58|\bD58\b|LPI-|SOP-|CS-[0-9]|Track S|KG-|[REDACTED_SECRET:unix_home_path]|codex|astra|claude|opus|gemini|mistral|vibe'` returns ZERO matches!
3. **Compile & Kernel-Verify `CohnElkiesSOS.lean` (`leanprover/lean4:v4.37.1`, `import Init` only):**
   - Run under `host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 900`:
     - `lake build` -> MUST exit `0` with ZERO warnings (apply minimal Lean `v4.37.1` syntax repairs if needed and record every repair in receipt!).
     - `lake env "$HOME/.local/bin/leanchecker" --fresh CohnElkiesSOS` -> MUST exit `0`!
   - Confirm zero `sorry`, `admit`, `axiom`, `unsafe`, `native_decide`, `partial`, zero custom axioms!
   - Delete `.lake/` BEFORE committing!
4. **R4 3-Mode Exact Rational Verification (`CUDA_VISIBLE_DEVICES=""`):**
   - Run `./check_parity.sh` (or all 3 Python modes `-I -B`, `-I -O -B`, `-I -B -W error` on `verify_cohn_elkies_exact.py`) -> ALL 3 MUST exit `0` with byte-identical stdout! Refresh `R4.txt` / `R4-parity.txt` if script name changed and verify exact match!
5. **Regenerate `SHA256SUMS` & Verify `apros` Gate (`--dupes --strict`):**
   - Regenerate `SHA256SUMS` over all committed files (excluding `.lake/` and `SHA256SUMS`) and verify `sha256sum -c SHA256SUMS` `100% OK`.
   - Run `python3 -I -B "$HOME/.agents/skills/apros/scripts/verify_apros_gate.py" --dupes --strict` on PR title, PR body, `README.md`, `REPORT.md`, `ENERGY.md`, `STAGING.md` -> ALL MUST exit `0` with `0` failures and `0` warnings!
6. **Open PR & Verify Live:**
   - Commit, push branch, open PR via `gh pr create --repo Foundation-0/quotient-lp-bounds --base main --head feat/cohn-elkies-exact-rational-sos-d2-36 ...`.
   - Re-fetch live PR title and body (`gh pr view <num> --repo Foundation-0/quotient-lp-bounds --json title,body`) and re-run `verify_apros_gate.py --dupes --strict` on BOTH!
   - Delete `$HOME/.cache/pr_stage/quotient-lp-door58/` after verification.
7. **Write Receipt:**
   - Save concise verification receipt to `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door58_cohn_elkies_exact_sos/QUOTIENT_LP_DOOR58_PR_RECEIPT.md`.
