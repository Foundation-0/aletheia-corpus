# Vibe Flash PR Shipper Brief: Ship Door 47 (Original-Width Clifford+T Synthesis Wave 2 — 45/45 Verified Circuits, 15 Strict T-Count + 25 Strict T-Depth Improvements) to `Foundation-0/math0`

**Model:** `vibe mistral-5-0-flash`. **Zero Gemini tokens.** Follow `apros` (`~/.agents/skills/apros/SKILL.md`, `verify_apros_gate.py --dupes --strict` MUST exit `0` with `0` failures and `0` warnings on PR title, staged PR body, live re-fetched PR body, and `README.md`!).

## Source Directory & Pre-Staged Manifest
Source dir: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door47_clifford_t_wave2`
- Read `PR_STAGING_MANIFEST.md` first! Notice `clifford-t-wave2.zip` already holds a pre-staged directory tree (`studies/clifford-t-wave2/` or single study directory) — **UNPACK IT cleanly into `studies/clifford-t-wave2/`** inside a fresh clone of `Foundation-0/math0` at **`$HOME/.cache/pr_stage/math0-door47`** (NEVER `/tmp`!). **DO NOT commit `clifford-t-wave2.zip` itself** (only its unpacked files!).
- **EXCLUDE:** `clifford-t-wave2.zip`, `astra_ultra_door47.log`, `vibe_*.log`, `.ruff_cache`, `__pycache__`, `.pyc`, any files > 15 MB.
- **Public Cleanliness Scrub (ZERO internal IDs!):**
  - Check all unpacked Markdown/text files (`README.md`, `PR_STAGING_MANIFEST.md` if kept, `prior/BASELINES.md`, etc.) for ANY occurrence of `Door 47`, `door47`, `Door 32`, `door32`, `LPI-`, `SOP-`, `CS-[0-9]`, `Track S`, `KG-`, `[REDACTED_SECRET:unix_home_path]`, or model/vendor/CLI names!
  - Replace `Door 32` references cleanly with `PR #454` (`Foundation-0/math0#454`), replace `Door 47` with `this study` / `Wave 2` (or `Current` in table column headers), scrub any `/home/<user>` paths, and if you edit `README.md` (or any file listed in `SHA256SUMS`), regenerate `SHA256SUMS` cleanly so `sha256sum -c SHA256SUMS` exits `0` with `100% OK`!

## Verification Required INSIDE the Final Staged Git Clone (`studies/clifford-t-wave2/`)
1. Run `sha256sum -c SHA256SUMS` -> MUST exit `0` (`100% OK`).
2. Follow `PR_STAGING_MANIFEST.md` verification replay (using local cached reference/seed files or `python3 -I -B fetch.py --seeds` if needed, making sure NOT to commit downloaded `.gitignore`'d upstream reference files!):
   - Verify `python3 -I -B -W error engine/test_core.py` exits `0`.
   - Run `R4_PARALLEL=1 bash run_r4.sh` (or 3-mode R4 parity `-I -B`, `-I -O -B`, `-I -B -W error` on `verify.py` — check how long `run_r4.sh` takes; if it completes cleanly in a few minutes, run it and confirm byte-identical stdout across all 3 modes; then `git status` to ensure zero untracked/downloaded files are committed!).
   - Re-confirm `sha256sum -c SHA256SUMS` exits `0` and `find . -size +15M` is empty.
3. Run `python3 -I -B "$HOME/.agents/skills/apros/scripts/verify_apros_gate.py" --dupes --strict` on PR title, staged PR body, and `README.md` — MUST exit `0` with **`0` failures, `0` warnings**!
   - Key verified facts to include crisply (zero em dashes, zero `@`-mentions, Raz voice, honest Law-4 framing):
     - **45 of 45 pinned `meamy/feynman` benchmark circuits verified at exact original qubit width (zero added wires).**
     - Across the 43 unambiguous inputs: **15 strict T-count improvements** against all audited baselines (papers, public repositories, seeds, and PR #454) plus **25 T-count ties with improved measured T-depth** (`40/43` strictly improved; 3 reproduced; 2 conditional inputs `cycle_17_3` and `mod_adder_1048576` explicitly excluded from record claims).
     - Highlight selected verified improvements: `gf2^32_mult` (`3,213 -> 437 T`, depth `5`), `gf2^64_mult` (`3,817 -> 1,333 T`, depth `7`), `gf2^256_mult` (`6,237 -> 6,037 T`, depth `8`), `ham15-high` (`936 -> 749 T`, depth `265`), `hwb12` (`85,233 -> 74,973 T`, depth `24,376`), `ham15-med` (`180/139 -> 153/46`), `qcla_mod_7` (`187/120 -> 155/44`), `fprenorm` (`94/40 -> 60/12`), `csum_mux_9` (`71/69 -> 71/6`).
     - No changes to the Lean library (`studies/clifford-t-wave2/` only).

## Open PR & Cleanup
1. Branch: `feat/clifford-t-wave2-45-circuits` (base `main`).
2. Push branch and open PR on `Foundation-0/math0` via `gh pr create`.
3. Re-fetch live PR title & body via `gh pr view <num> --json title,body` and re-run `verify_apros_gate.py --dupes --strict` on the live body -> `0/0`!
4. Delete `$HOME/.cache/pr_stage/math0-door47` cleanly after live verification.
5. Write `MATH0_DOOR47_CLIFFORD_T_PR_RECEIPT.md` in the current working directory (`door47_clifford_t_wave2/`) with PR URL, branch, commit SHA, file count & size, verification/R4 summary, `sha256sum -c` result, `apros 0/0` confirmation, and staging cleanup confirmation.
