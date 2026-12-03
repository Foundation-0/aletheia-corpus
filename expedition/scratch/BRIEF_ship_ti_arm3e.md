# Brief: `ship-ti-arm3e` — Ship Blinded-R2-Sealed `Arm 3E` into `Moissanite-Labs/transverse-interp` (`9/9` Arms!)

## Mandate
`Arm 3E` (`track-s261-transverse-interpretability/arm3e_simplex_polymer/`) passed blinded external R2 verification (`verification/reports/AUDIT_S261_Q129_ARM3E_R2.md`, SHA `3d61aa98`, `0 P0 | 0 P1 | 2 P2`, `15/15` R1 closed).
Promote `Arm 3E` cleanly into public repo **`Moissanite-Labs/transverse-interp`** (`main`, completing **9/9 arms**!) following the EXACT structure, hygiene, CI, and public-naming conventions established by `Arm 3D` (`whitened-platos-key/`, `492516ef5d74`, `scratch/PR_TI_ARM3D_RECEIPT.md`).

## Load Profiles First
Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/shipper.md` and `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md`.

## Strict Rules (`SOP-14` / `SOP-15` / `SOP-20`)
- **CPU-only (`CUDA_VISIBLE_DEVICES=""`)**, `PYTHONDONTWRITEBYTECODE=1`. Never run live GPU models or commit model weights (`WEIGHTS=0`).
- **Verify `isPrivate == false`** on `Moissanite-Labs/transverse-interp` BEFORE pushing or posting.
- **Standalone `git push` and `gh` commands** (NEVER chain with `&&`/`;`/`||`/`$(...)`).
- **ZERO internal IDs / host paths / secrets / private peer refs:**
  - Strip ALL `Track S261`, `EXP-Q129`, `KG_3E_*` (use clean public gate names matching `whitened-platos-key/`!), `SOP-*`, `CS-*`, `AUDIT-*`, `#5xxx`, `[REDACTED_SECRET:unix_home_path]`, `[REDACTED_EXCLUDED:peer_doc]` (NEVER mention [REDACTED_EXCLUDED:peer_doc]!).
  - Respect upstream licenses (clean-room attribution only for `simplex-safety/character-counts`, zero copied code).
  - Do **NOT** touch or reply to `Moissanite-Labs/transverse-interp#2`!
- **Law-4 Honesty:** Present the exact empirical verdict (`PARTIAL_HONEST_MIXED_OR_OBSTRUCTION`, `overall_pass=false`, `N0`):
  - Exact Gemma-4 `512.0` proportional RoPE (`max_err=5.96e-8`): `SiliGemma V2 (Block-H4)` `c->r r=0.8824`, `peak_drop=0.0878`, `r_sub_ov=0.7714` vs `Had.16.3` `r=0.9077`, `peak_drop=0.0430` (`2.04x` lower peak drop), `r_sub_ov=0.7935`.
  - Live `P(\n)` ablation at `l_cross` (`live_helpers=0/3`), `n=0 c->r` fallback (`delta=+0.0893, p=0.0005 < 0.10`), strict-AND `partial=4/4` (`6-pair r=0.7676`, `shift=4/4`, `drop=3/4`), and transparently note the two non-blocking R2 `P2`s (`N=2400/1500` synthetic count; `tokens_processed` omits single-layer Jacobian/`D3` probe passes).

## Exact Steps
1. **Inspect Existing Repo Convention:**
   - Locate local clone of `Moissanite-Labs/transverse-interp` (check `$HOME/Projects/expedition/publish/transverse-interp` or `$HOME/Projects/transverse-interp`), read `scratch/PR_TI_ARM3D_RECEIPT.md` (`<=80L` slices) + inspect `whitened-platos-key/`, root `README.md`, and `.github/workflows/`.
   - Verify `gh repo view Moissanite-Labs/transverse-interp --json isPrivate,defaultBranchRef` (`isPrivate == false`).
2. **Stage Clean-Room Public Arm Directory (`simplex-polymer/`):**
   - Port the clean public verifier/experiment scripts, preregistration, verified JSON verdict/summary artifacts (zero weights, zero raw caches, zero internal IDs/host paths!), `README.md`, and tests matching `whitened-platos-key/`.
   - Wire into root `README.md` (9/9 arms table!) and `.github/workflows/` (matching the existing empirical-arms CI matrix — do NOT duplicate `codeql.yml` if CodeQL is already configured!).
3. **Full Pre-Push Verification Gates:**
   - Run `3x -I -B` (and `-O`, `-W error`) parity on all `simplex-polymer/` verifier/selftest scripts (`--cpu-selftest`, `--check` / zero-arg parity).
   - Run full repo pytest / unittest / Lean checks as triggered by CI.
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check <path> --safety-scan --include-host-hygiene` (0 findings!) and grep for `0` internal IDs, `0` `/home/`, `0` `[REDACTED_EXCLUDED:peer_doc]`, `0` secrets.
4. **Push, Verify ALL CI + CodeQL GREEN, & Update Issue `#1`:**
   - Commit cleanly and push to `Moissanite-Labs/transverse-interp` `main` (standalone `git push`).
   - Wait for ALL GitHub Actions workflows + CodeQL to finish **100% GREEN** (fix cleanly if anything fails!).
   - Post a concise Law-4 `9/9` arms update on `Moissanite-Labs/transverse-interp#1` (`SOP-15`, standalone `gh issue comment`, NEVER touch `#2`!).
5. **Write Receipt & Clean Handoff (`SOP-17`):**
   - Write `$HOME/Projects/expedition/scratch/PR_TI_ARM3E_RECEIPT.md` (commit SHA, file count, CI + CodeQL run IDs, Issue `#1` comment URL, `audit-check` receipt, `sha256sum`), append concise line to `verification/AUDIT_LOG.md`.
   - Post `<=8`-line `[done]` summary to `@coordinator` with SHA, CI/CodeQL run IDs, Issue `#1` URL, and receipt path + SHA-256, then call `swarm_wait` in the same final turn!
