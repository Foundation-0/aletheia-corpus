# Task: Ship Door 42 Exact-Rational Spherical Codes Wave 2 (280 Records, Dims 13–20 & 25–32) PR to `Foundation-0/quotient-lp-bounds`

You are a meticulous PR packaging and verification worker. Ship the verified 280 exact-rational spherical code improvements (`44,410` exact unit vectors, `3,714,523` exact pairs verified with zero floats, `18/18` adversarial mutations rejected, R4 `3/3 PASS`) from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door42_spherical_codes_wave2/` as a clean, self-contained PR to `Foundation-0/quotient-lp-bounds`.

## Mandatory Constraints (Zero Exceptions)
1. **Stage ONLY inside `$HOME/.cache/pr_stage/quotient-lp-door42/`** — NEVER clone or stage in `/tmp`! Clean up (`rm -rf "$HOME/.cache/pr_stage/quotient-lp-door42"`) AFTER the PR is open and verified live.
2. **Exclude bulky third-party / duplicate / binary files (CRITICAL for git hygiene):**
   - **EXCLUDE `prior_art/` (`103M` of raw downloaded Henry Cohn snapshots)** — instead include ONLY `DATA_SHA256SUMS`, `comparisons.csv`, and compact `receipts/` (check `verify_door42_spherical_codes.py` to make sure the verifier works cleanly without `prior_art/` OR pass its exact flag / keep only the tiny JSON/CSV table summary needed for exact verification; inspect `audit_release.py`, `run_r4.sh`, and `verify_door42_spherical_codes.py` first!).
   - **EXCLUDE `review_integer_directions.zip` (`12M` redundant archive)**, `astra_ultra_door42.log`, `__pycache__`, and any compiled binaries or bulky intermediate checkpoints inside `search/` (`24M` — check `search/` and keep ONLY clean small source files `.py`/`.c`/`.md`!).
   - **KEEP** all 280 exact certificates in `codes/` (`42M`, check no single file exceeds 5 MB — GitHub limit is 100 MB/file), `designs/`, `higher/`, `controls/`, `comparisons.csv`, `DATA_SHA256SUMS`, `receipts/`, clean scripts (`build_codes.py`, renamed `verify_spherical_codes_wave2.py`, `audit_release.py`, `replay.sh`, `run_r4.sh`), report/README, and regenerated `SHA256SUMS`.
   - Confirm total staged size before `git add` is clean (`~43–45 MB`, 0 files `> 10 MB`, 0 ELF binaries, 0 `.zip` archives, 0 third-party raw HTML dumps!).
3. **Target repo, branch & path:**
   - Clone `Foundation-0/quotient-lp-bounds` (`origin/main`) into `$HOME/.cache/pr_stage/quotient-lp-door42/`.
   - Match the existing convention of `Foundation-0/quotient-lp-bounds` (see PR #32's directory structure!).
   - Branch: `feat/spherical-codes-dims-13-20-25-32`
   - Staged directory: `studies/spherical-codes-dims-13-20-25-32/`
4. **Hygiene & External Writing Gate (SOP-24 `apros` + Law 4):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and follow Raz's voice for `README.md`, report edits, and the PR title/body:
     - **ZERO internal IDs** anywhere in committed files, filenames, commit message, or PR body: scrub `Door 42`, `door42`, `Door 33`, `door33`, `LPI-`, `SOP-`, `CS-`, `KG-`, `Track S`, `EXP-Q`, `sprint_dec`, `codex_ultra_blitz`, `astra`, `ultra`, `codex`, `vibe`, `blitz`, `gemini`, `claude`, `opus`. (Rename `verify_door42_spherical_codes.py` -> `verify_spherical_codes.py` and `DOOR42_SPHERICAL_CODES_WAVE2_REPORT.md` -> `REPORT.md`, updating internal script/doc references & `SHA256SUMS` cleanly!)
     - **ZERO host paths** (`[REDACTED_SECRET:unix_home_path]`, `[REDACTED_SECRET:macos_users_path]`).
     - **ZERO em dashes (`—`) or double hyphens (`--`) used as prose dashes**, ZERO hype, honest Law-4 scope (constructive upper bounds on minimum maximum inner product clearing the archived 12-place public ceilings on `spherical-codes.org` on 2026-12-29 across dims 13–20 [80] and 25–32 [200]; exact rational oracle with zero floats; no submission made to `spherical-codes.org` yet).
   - Run `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on the PR body AND on `README.md` (and `REPORT.md`) — require **0/0** errors!
5. **Independent Verification on the Final Staged Tree (R4 3/3 Byte-Identical PASS):**
   - Run the renamed verifier in all 3 R4 modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on the staged tree (without `prior_art/` if excluded — ensure the verifier passes 100% cleanly on the exact committed tree!), verify byte-identical stdout, verify `18/18` adversarial mutations rejected, regenerate `SHA256SUMS`, and verify `sha256sum -c SHA256SUMS` exits `0`.
   - Hygiene grep across the entire staged tree confirming **0 hits** for internal IDs, model/CLI names, `/home/`, `.zip`, ELF binaries, and `__pycache__`.
6. **Push, Open PR & Cleanup:**
   - Commit cleanly, push to `origin`, open PR on `Foundation-0/quotient-lp-bounds` via `gh pr create`.
   - Verify live PR via `gh pr view`, then `rm -rf "$HOME/.cache/pr_stage/quotient-lp-door42"`.
7. **Receipt:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door42_spherical_codes_wave2/QUOTIENT_LP_DOOR42_PR_RECEIPT.md` with PR URL, branch, commit SHA, staged file count & total size, R4 3/3 receipt, `apros 0/0`, hygiene grep `0`, and cleanup confirmation.
