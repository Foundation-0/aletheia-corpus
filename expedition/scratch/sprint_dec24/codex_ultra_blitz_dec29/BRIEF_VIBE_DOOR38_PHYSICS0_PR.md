# Task: Ship Door 38 Processed Symplectic Integration & Reversible Coarse-Graining Study PR to `Foundation-0/physics0`

You are a meticulous PR packaging and verification worker. Ship the verified study from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door38_symplectic_continuum/` as a clean, self-contained PR to `Foundation-0/physics0`.

## Mandatory Constraints (Zero Exceptions)
1. **Stage ONLY inside `$HOME/.cache/pr_stage/physics0-door38/`** — NEVER clone or stage in `/tmp`! Clean up (`rm -rf "$HOME/.cache/pr_stage/physics0-door38"`) AFTER the PR is open and verified live.
2. **Inspect source files first:** Check `DOOR38_SYMPLECTIC_CONTINUUM_REPORT.md`, `SHA256SUMS`, `audit_published.py`, and source `.c`/`.h`/`.py`/`.csv`/`.svg` files in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door38_symplectic_continuum/`.
   - **Exclude** `astra_ultra_door38.log`, `DOOR38_ARTIFACTS.zip` (do NOT commit a duplicate zip archive into git when the raw source/CSV/SVG files are committed cleanly!), compiled `.o`/ELF binaries, and `__pycache__`.
   - Keep all C/Python sources, exact BCH certificate scripts/data, compact CSVs, SVG figures, and the report (`REPORT.md` / `README.md`). Check total size is small (well under 5 MB!).
3. **Target repo, branch & path:**
   - Clone `Foundation-0/physics0` (`origin/main`) into `$HOME/.cache/pr_stage/physics0-door38/`.
   - Inspect existing layout in `Foundation-0/physics0` so our staged directory fits cleanly (e.g., `studies/processed-symplectic-reversible-coarse-graining/`).
   - Branch: `feat/processed-symplectic-reversible-coarse-graining`.
4. **Hygiene & External Writing Gate (SOP-24 `apros` + Law 4):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and follow Raz's voice for `README.md`, any edited report prose, and the PR title/body:
     - **ZERO internal IDs** anywhere in committed files, filenames, commit message, or PR body: scrub `Door 38`, `door38`, `LPI-`, `SOP-`, `CS-`, `KG-`, `Track S`, `EXP-Q`, `sprint_dec`, `codex_ultra_blitz`, `astra`, `ultra`, `codex`, `vibe`, `blitz`, `gemini`, `claude`, `opus`. (Rename `bench_door38.c` / `DOOR38_SYMPLECTIC_CONTINUUM_REPORT.md` cleanly and update internal includes/scripts & `SHA256SUMS`!)
     - **ZERO host paths** (`[REDACTED_SECRET:unix_home_path]`, `[REDACTED_SECRET:macos_users_path]`).
     - **ZERO em dashes (`—`) or double hyphens (`--`) used as prose dashes**, ZERO hype, honest Law-4 scope (`N0` prior-art algorithmic ingredients + local C/Python implementations, exact free-algebra order 4/6/8 certificates, adversarial mutations, and comparative Pareto measurements; honestly keeping the one-gradient kernel as a specialized option where it wins — e.g. `54.8x` lower energy error & `51.5x` less precession vs Yoshida-4 on 10,000-orbit $e=0.99$ Kepler, `334x` sampled $H$ / `175x` phase vs Strang on matched 3,072-FFT NLS, and FPUT phase-volume preservation vs RK4 — while honestly noting where BM11/PRK10 win).
     - Note the connection to the reversible equilibrium / coarse-graining discussion on `Foundation-0/continuum` (`#101`, `#102`, `#104`) in the PR body!
   - Run `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on the PR body AND on `README.md` (and `REPORT.md` if separate) — require **0/0** errors!
5. **Re-Verify on the Final Staged Tree:**
   - Run the study's verification / R4 checks (3 modes: `-I -B`, `-I -O -B`, `-I -B -W error`) and compile check (`gcc`/`cc`) inside the staged directory, remove any compiled binaries/caches after verification, regenerate `SHA256SUMS`, and verify `sha256sum -c SHA256SUMS` passes `0` failures.
   - Hygiene grep across the entire staged tree confirming **0 hits** for internal IDs, model/CLI names, `/home/`, compiled binaries, and `__pycache__`.
6. **Push, Open PR & Cleanup:**
   - Commit cleanly, push to `origin`, open PR on `Foundation-0/physics0` via `gh pr create`.
   - Verify live PR via `gh pr view`, then `rm -rf "$HOME/.cache/pr_stage/physics0-door38"`.
7. **Receipt:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door38_symplectic_continuum/PHYSICS0_DOOR38_PR_RECEIPT.md` with PR URL, branch, commit SHA, file count, R4/compile/audit receipts, `apros 0/0`, hygiene grep `0`, and cleanup confirmation.
