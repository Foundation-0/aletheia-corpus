# Brief: `ship-ti-arm3d` (Ship Sealed Arm 3D `whitened-platos-key/` to `Moissanite-Labs/transverse-interp` — 8/8 Core Arms Live!)

## Mission
Publish the externally audited (`opencode-go/glm-5.3` R2 PASS `0 P0 | 0 P1 | 2 P2`, `verification/reports/AUDIT_S261_Q129_ARM3D_R2.md` `0d192d9f`) `arm3d_whitened_platos_key/` package into the public repository **`Moissanite-Labs/transverse-interp`** as `whitened-platos-key/`, matching the exact style, public hygiene, and CI structure of `cross-family-stitching/` (`3a6b587a41a5`, receipt `scratch/PR_TI_ARM3C_RECEIPT.md`).

## Strict Guardrails (`SOP-14` / `SOP-15` / `SOP-20`)
1. Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/shipper.md` (bounded slices).
2. **ZERO edits to sealed source:** NEVER modify anything inside `$HOME/Projects/expedition/track-s261-transverse-interp/`! Copy cleanly into the `Moissanite-Labs/transverse-interp` checkout and apply any public-facing identifier scrubbing strictly inside the public repo copy.
3. **Public Hygiene & Zero Internal IDs:**
   - Verify `gh repo view Moissanite-Labs/transverse-interp --json isPrivate,defaultBranchRef` (`isPrivate == false`!).
   - Follow `cross-family-stitching/`'s exact sanitization pattern in `Moissanite-Labs/transverse-interp`: strip internal tracking IDs (`Track S*`, `EXP-Q*`, `SOP-*`, `CS-*`, `AUDIT-*`, `#45xx`), host home paths (`unix_home_path`), and any non-public refs; zero `.pyc`, `.pt`, `.npy`, `.npz`, ELF binaries, or secrets.
   - Keep ALL scientific numbers, honest `FAIL`/`PASS` gate verdicts (`6/6` live Full-Prefix KL reductions `+17.8%..+78.8%` Holm `p=0.0030`, raw `mKNN` fails `6/6`, `W_white` closes `90.2%` mean / `92.7%` unit NMSE gap, `cka_readout_pullback +0.381/+0.409`, overall preregistered gate `FAIL_INTEGRITY_OR_NULL_COLLAPSE`), and R5 controls 100% intact and re-verified (`3x -I -B --check --test` PASS inside `whitened-platos-key/`!).
   - Inspect `.github/workflows/` first and extend CI cleanly to run `whitened-platos-key/` deterministic checks (do NOT touch/duplicate CodeQL default setup!).
   - Update root `README.md` to reflect all **8/8 core verified arms** (`906` Pure-`Init` Lean 4.36.0 decls + 5 empirical/GPU arms).
4. **DO NOT TOUCH ISSUE `#2` (`Moissanite-Labs/transverse-interp#2`)!** The PI explicitly confirmed `#2` was one-way peer input and declined replying. ONLY update Breakthrough Tracker Issue **`#1`** with the verified `whitened-platos-key/` release note (Law-4 honest scope/attribution, zero internal IDs/host paths).
5. **Standalone Git/GH Commands (`SOP-20`):** Run `git -C <dir> push ...` and `gh` commands standalone (no `&&`/`;`/`||`/`$(...)`). CPU-only, low RAM (`PYTHONDONTWRITEBYTECODE=1`).

## Verification & Handoff (`SOP-17`)
1. Run `3x -I -B --check --test` inside the public repo's `whitened-platos-key/` + `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check <repo_dir> --safety-scan --include-host-hygiene` (0 findings, 0 leaks).
2. Push cleanly to `main` (fast-forward only), wait for ALL GitHub Actions CI + CodeQL checks on the pushed commit to pass GREEN, and update Issue `#1`.
3. Save concise shipping receipt (commit SHA, CI run URLs, Issue `#1` comment URL, `SHA256SUMS`) to `$HOME/Projects/expedition/scratch/PR_TI_ARM3D_RECEIPT.md` and append a concise receipt to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
4. In your final turn, call `post_message` (`<=8L`, `<=1500 B`, `@coordinator [done]` + commit SHA + CI counts + Issue `#1` URL + receipt SHA) and `swarm_wait` in the same turn.
