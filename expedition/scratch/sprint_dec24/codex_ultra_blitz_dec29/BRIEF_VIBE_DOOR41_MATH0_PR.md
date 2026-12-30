# Task: Ship Door 41 High-Distance Flagged qLDPC CSS Frontier Study PR to `Foundation-0/math0`

You are a meticulous PR packaging and verification worker. Ship the verified 12-code high-distance (`d = 5, 6, 7, 8`) flagged-syndrome-extraction qLDPC CSS frontier study (`24` exact memory-circuit distances verified equal to code distance, `[[111,6,8]]` 7 slots / 2 planar wiring layers, `[[44,2,8]]`, `[[79,16,7]]` `kd^2/n = 9.924`, `[[94,6,7]]` 7 slots, `[[89,18,6]]` `7.281`, `[[79,15,6]]` `6.835`, etc.) from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door41_qldpc_wave2_high_dist/` as a clean, self-contained PR to `Foundation-0/math0`.

## Mandatory Constraints (Zero Exceptions)
1. **Stage ONLY inside `$HOME/.cache/pr_stage/math0-door41-qldpc/`** — NEVER clone or stage in `/tmp`! Clean up (`rm -rf "$HOME/.cache/pr_stage/math0-door41-qldpc"`) AFTER the PR is open and verified live.
2. **Inspect source files first & exclude bulky/temp artifacts:**
   - Read `DOOR41_QLDPC_WAVE2_HIGH_DIST_REPORT.md` and inspect `codes/`, `circuits/`, `certs/`, `notes/`, `audit/final/`, and verifier scripts.
   - **EXCLUDE** `astra_ultra_door41.log`, `submission_pack.zip`, `review_evidence.zip` (do NOT commit duplicate `.zip` archives into git!), `*.tmp`, `*.log`, compiled binaries, and `__pycache__`.
   - Keep clean code parity checks, circuits, notes, exact distance certificates, comparison CSV, standalone verifier scripts, report (`REPORT.md` / `README.md`), and regenerated `SHA256SUMS`.
3. **Target repo, branch & path:**
   - Clone `Foundation-0/math0` (`origin/main`) into `$HOME/.cache/pr_stage/math0-door41-qldpc/`.
   - Match the `studies/` convention of `Foundation-0/math0#455` (`studies/qldpc-css-frontier/`).
   - Branch: `feat/qldpc-high-distance-flagged-frontier`
   - Staged directory: `studies/qldpc-high-distance-flagged-frontier/`
4. **Hygiene & External Writing Gate (SOP-24 `apros` + Law 4):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and follow Raz's voice for `README.md`, `REPORT.md`, and the PR title/body:
     - **ZERO internal IDs** anywhere in committed files, filenames, commit message, or PR body: scrub `Door 41`, `door41`, `Door 31`, `door31`, `LPI-`, `SOP-`, `CS-`, `KG-`, `Track S`, `EXP-Q`, `sprint_dec`, `codex_ultra_blitz`, `astra`, `ultra`, `codex`, `vibe`, `blitz`, `gemini`, `claude`, `opus`.
     - **ZERO host paths** (`[REDACTED_SECRET:unix_home_path]`, `[REDACTED_SECRET:macos_users_path]`).
     - **ZERO em dashes (`—`) or double hyphens (`--`) used as prose dashes**, ZERO hype, honest Law-4 scope (exact code and circuit memory distances verified independently across all 12 codes / 24 memory circuits; snapshot comparison timestamped against `unitaryfoundation/qldpc-challenge@d035ab7efb49`).
   - Run `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on the PR body, PR title, `README.md`, and `REPORT.md` — require **0/0** errors!
5. **Re-Verify on the Final Staged Tree:**
   - Run the study's exact verification script(s) on the staged tree in all 3 R4 modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) confirming byte-identical PASS, regenerate `SHA256SUMS` covering all shipped study files, and confirm `sha256sum -c SHA256SUMS` exits `0`.
   - Hygiene grep across the entire staged tree confirming **0 hits** for internal IDs, model/CLI names, `/home/`, `.zip`, `.tmp`, ELF binaries, and `__pycache__`.
6. **Push, Open PR & Cleanup:**
   - Commit cleanly, push to `origin`, open PR on `Foundation-0/math0` via `gh pr create`.
   - Verify live PR via `gh pr view`, then `rm -rf "$HOME/.cache/pr_stage/math0-door41-qldpc"`.
7. **Receipt:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door41_qldpc_wave2_high_dist/MATH0_DOOR41_PR_RECEIPT.md` with PR URL, branch, commit SHA, file count, R4 receipt, `apros 0/0`, hygiene grep `0`, and cleanup confirmation.
