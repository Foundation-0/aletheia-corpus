# Audit & Ship Verified PR to Foundation-0/physics0: Exact SOS Lower Bound for Doped 2D Hubbard Model (`U=8, n=7/8`)

## Source Package (`opus07_hubbard_doped_patch_sdp/`)
The frontier pure-physics worker produced an exact rational + pure-`Init` Lean 4.37.1 sum-of-squares certificate proving:
`e(U=8, n=7/8) >= -5521/6250 = -0.88336` per site on the infinite 2D square-lattice Hubbard model (+0.1891284625 over the prior certified bound `-1.0724884625` in `Foundation-0/physics0#28`, and +0.083176 over the floating-point 3x3 cluster SOS bound `-0.966536`, while honestly reporting it remains 0.01636 below Han's floating-point K=7 bootstrap `-0.867` and 0.03385 below the 8-site twisted-torus ceiling `-0.84950807`).

## CRITICAL K-06 HOST & LEAN HYGIENE RULES
1. **NEVER run `leanchecker --help` or `leanchecker --version`!** (Lean 4.37.1 has a catastrophic 15+ GiB memory-leak bug on unknown flags.)
2. **ZERO GPU + Lean overlap!** A GPU training job is currently using the RTX 4060. Before running ANY `lake build` or `leanchecker --fresh` command, wait until BOTH:
   - GPU is idle (`nvidia-smi --query-gpu=memory.used --format=csv,noheader,nounits` < 200 MiB) AND `MemAvailable >= 12 GiB`, AND
   - Acquire `flock -w 3600 "$HOME/.cache/aletheia-pools/lean.lock"`.
   (You may inspect files, draft `README.md`, rename/clean scripts, run lightweight Python `verify_opus07_exact.py`, stage the git clone, and run `verify_apros_gate.py` immediately while waiting for the GPU to finish!)

## Exact Steps
1. **Inspect & Audit Artifacts:**
   - Read `OPUS07_HUBBARD_DOPED_REPORT.md`, `lean_receipt.txt`, `R4.txt`, `claim.json`, `HubbardDopedLowerBound.lean` (check imports = `Init` only, 0 `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`implemented_by`/`partial`), and `verify_opus07_exact.py` (check 0 floats in verification path, 0 bare `assert`s).
   - Check every file you plan to include in the public study directory for internal IDs (`OPUS-7`, `OPUS07`, `Door 80`, `Strike 3`, `LPI-*`, `SOP-*`, `Track S*`) or `/home/<user>` paths! Rename `verify_opus07_exact.py` -> `verify_hubbard_doped_sos.py` (and update `run_r4.py` / `README.md` / `SHA256SUMS` cleanly) so zero internal IDs leak into public filenames or prose! Cite prior bounds cleanly as `Foundation-0/physics0#28` and `Foundation-0/physics0#30`, plus Han (arXiv:2006.06002) and LeBlanc et al. (arXiv:1505.02290).
   - Keep floating-point `search/` files ONLY if clearly labeled untrusted discovery helpers (zero internal IDs/host paths) OR omit `search/` if unneeded — keep every verification-path file (`verify_hubbard_doped_sos.py`, `run_r4.py`, `cert_main.json.gz`, `cert_lean_instance.json.gz`, `claim.json`, `HubbardDopedLowerBound.lean`, `lakefile.toml`, `lean-toolchain`, `ed_8.txt`, `ed_10.txt`, `sanity.txt`, `README.md`, `SHA256SUMS`) 100% self-contained!
2. **Stage PR in `$HOME/.cache/pr_stage/physics0_hubbard_doped_sos` (NEVER `/tmp`!):**
   - Clone `Foundation-0/physics0` (`main`), create branch `feat/hubbard-doped-u8-n7-8-sos`, and create `studies/hubbard-doped-u8-n7-8-sos/`.
   - Read `$HOME/.agents/skills/apros/SKILL.md`. Write a crisp, honest, Raz-voice `README.md` (strictly keeping all honest comparisons & caveats — do NOT exaggerate novelty, explicitly note it sits 0.01636 below Han's floating-point K=7 bootstrap and 0.03385 below the 8-site twisted-torus ceiling, while improving our certified bound by +0.1891284625!).
   - Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes --strict` on `README.md` and staged PR body (`0/0` PASS; zero em dashes, zero `@`-mentions, zero internal IDs, zero `/home/<user>` paths, zero model/vendor/CLI names; end PR body with `Posted via an automated research workflow on behalf of ahrazzle.`).
   - Run 3x R4 parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on `verify_hubbard_doped_sos.py` inside the staged study dir, generate `SHA256SUMS` covering all non-`SHA256SUMS` files, verify `sha256sum -c SHA256SUMS`.
3. **Wait for GPU Idle + Locked Lean Fresh-Check:**
   - Once GPU is idle (`< 200 MiB`) and `MemAvailable >= 12 GiB`, under `flock -w 3600 "$HOME/.cache/aletheia-pools/lean.lock"`, run `lake build` (RC=0) and `$HOME/.local/bin/leanchecker --fresh HubbardDopedLowerBound` (RC=0) and `#print axioms` (standard only).
4. **Push, Open PR & Fresh-Clone Re-Verify:**
   - Push branch `feat/hubbard-doped-u8-n7-8-sos` and open PR on `Foundation-0/physics0`.
   - Fresh-clone verify the pushed commit in `$HOME/.cache/pr_stage/physics0_hubbard_doped_sos_verify` (`sha256sum -c SHA256SUMS`, 3x R4 parity, locked `lake build` + `leanchecker --fresh HubbardDopedLowerBound` RC=0).
   - Fetch live PR body via `gh pr view <NUM> -R Foundation-0/physics0 --json body --jq .body` and confirm `verify_apros_gate.py --dupes --strict` PASS `0/0`.
   - Delete both staging dirs cleanly!
5. **Receipt:**
   - Write a concise receipt (<= 60 lines) to:
     `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus07_hubbard_doped_patch_sdp/PHYSICS0_OPUS07_PR_RECEIPT.md`
     with live PR URL, commit SHA, exact certified bound (`-5521/6250`), Lean theorem count & `leanchecker --fresh` RC, 3x R4 SHA-256, `SHA256SUMS`, and `apros` `0/0` PASS.
