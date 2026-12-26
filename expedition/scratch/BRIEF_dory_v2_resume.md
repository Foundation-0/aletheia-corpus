# Brief: Build, Verify & Dry-Run Seal `ahrazzle/Dory-2.0-4B-CrystalSpec-v2` (Local RTX 3080, $0, Strict H4 Zero-Claude)

## Objective
`zeta24-replay.service` has exited cleanly and the host (`31 GiB` RAM, RTX 3080 `8 GiB` VRAM) is idle.
Complete the end-to-end local RTX 3080 build, verification, model card, and `--dry-run` staging seal for `ahrazzle/Dory-2.0-4B-CrystalSpec-v2` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/dory2_crystalspec_v2/`.

## Exact Execution Steps
1. Verify `r4.log` contains `R4 CPU 3/3 PASS` (re-run `./r4.sh` ONLY if you edit any Python script).
2. Run build & ablation:
   `./run_v2.sh build_and_ablate_dory_v2.py 2>&1 | tee build.log`
3. Run full independent verification (perplexity/NLL, `GEN_12`, `8K` passkey, contracting $\lambda_L$, KV fidelity, `100 Hz` live NVML, `EXIT_VRAM_MIB < 50`):
   `./run_v2.sh verify_v2.py 2>&1 | tee verify.log`
4. Run full staging seal + `apros --dupes` + `SHA256SUMS` + `publish_hf_artifact.sh --dry-run`:
   `./seal_v2.sh`
5. Verify ALL hard promotion gates honestly (Laws 3 & 4 — NEVER lower gates or cherry-pick):
   - Strict dominance over BOTH BF16 (`8.23 GB`) AND Stage-1B Prototype (`2.84 GiB`) on footprint + quality/speed tradeoff (report exact numbers for all 3).
   - `GEN_12 >= 12/12`, `8K` passkey `100%`, contracting $\lambda_L < 0$, `KV >= Q8`, `EXIT_VRAM_MIB < 50`.
   - Live `100 Hz` NVML fields (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`) with explicit `UNCONTROLLED_LAPTOP_NOT_CLAIMED` disclaimer.
   - `verify_apros_gate.py --dupes` `0/0`, `0` internal IDs (`Track S*`/`EXP-Q*`/`KG-*`/`SOP-*`/`CS-*`/`AUDIT-*`/`LPI-*`/`#45xx`), `0` `/home/` or username paths, OpenMDW-1.1 license inherited cleanly, `SHA256SUMS` verified, `DRY_RUN_COMPLETE=PASS` in `dry_run.log`.
   - If any script hits a genuine bug or runtime/OOM defect, fix it cleanly, re-run `./r4.sh` (must stay `R4 CPU 3/3 PASS`, zero bare `assert`s), and re-run the affected GPU stage.
6. **DO NOT run live HF upload** (`publish_hf_artifact.sh` without `--dry-run`): stop at `DRY_RUN_COMPLETE=PASS`.
7. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/dory2_crystalspec_v2/BUILD_FINDINGS.md` (`<=40L`) containing:
   - Exact Verdict (`READY_FOR_LIVE_PUBLISH` or `BLOCKED` with minimal root cause)
   - Exact side-by-side table (BF16 vs Stage-1B Prototype vs CrystalSpec v2: size, tok/s, PPL/NLL, GEN_12, 8K passkey, $\lambda_L$, NVML power/energy, `EXIT_VRAM_MIB`)
   - Exact SHA-256 of `$HOME/hf-releases/dory2-4b-crystalspec-v2/SHA256SUMS`, `dry_run.log`, and `BUILD_FINDINGS.md`.
   - Confirm `nvidia-smi` VRAM `< 50 MiB` at exit.
