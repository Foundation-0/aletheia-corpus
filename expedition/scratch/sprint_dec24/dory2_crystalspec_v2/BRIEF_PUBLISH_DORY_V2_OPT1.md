# Publish Dory 2.0-4B CrystalSpec v2 Option 1 (`V2_PARETO_W8_GAUGE`) Live to Hugging Face (`SOP-13`)

**PI Explicit Approval:** Raz selected **Option 1 (`V2_PARETO_W8_GAUGE`)** for live public Hugging Face upload (`ahrazzle/Dory-2.0-4B-CrystalSpec-v2`) on 2026-12-26.
**Strict Rules:** ZERO Claude (`H4=0`). Use `run_v2.sh` (`host_resource_guard.py --require-gpu-idle --min-mem-gib 12`) for ALL GPU commands. Keep `WEIGHTS=0` inside `$HOME/Projects/expedition/` (stage ONLY under `$HOME/hf-releases/Dory-2.0-4B-CrystalSpec-v2/`).

## Primary T0 Inputs
- Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/aletheia-hf-publish/SKILL.md` AND `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` completely FIRST.
- Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/dory2_crystalspec_v2/{WINNER_BUILD_FINDINGS.md,DESIGN_SPEC_V2.md,build_and_ablate_dory_v2.py,verify_v2.py,card.py,run_v2.sh,seal_v2.sh}` and `[REDACTED_SECRET:unix_home_path]/hf-releases/dory2-4b-crystalspec-v2/`.

## Exact Steps
1. **Export & Stage `V2_PARETO_W8_GAUGE` (`3,266,815,232 B = 3.042 GiB`):**
   - Stage cleanly into `$HOME/hf-releases/Dory-2.0-4B-CrystalSpec-v2/` (copying scaffold `modeling_dory2.py`, `configuration_dory2.py`, `config.json`, `generation_config.json`, `tokenizer*`, `chat_template.jinja`, `LICENSE`, `LICENSE-APACHE-2.0.txt`, `NOTICE_UPSTREAM_LICENSE.txt` as needed — ZERO symlinks, ZERO `__pycache__`/`*.pyc`).
   - Run the exact `V2_PARETO_W8_GAUGE` export recipe (405 adapted tensors, fold `0.25`, `ReLU²` `0.15`, ridge `0.60`, unclipped W8, 90% W4 down-projection floor, 16 down_proj + all 29 attention O + `L39.v_proj` W8) via `run_v2.sh` (`$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`) so the final weights live ONLY in `$HOME/hf-releases/Dory-2.0-4B-CrystalSpec-v2/`.
2. **Full Independent Verification (`verify_v2.py` + `100 Hz` NVML + `R4`):**
   - Run full verification on `$HOME/hf-releases/Dory-2.0-4B-CrystalSpec-v2/` via `run_v2.sh`: confirm `k4_geomean ~ 7.5510`, `WT2 ~ 10.298`, `C4 ~ 19.142`, `Math ~ 2.184`, `WT2-1024 ~ 8.189`, `Pooled KL ~ 0.0558`, `Top-1 ~ 88.50%`, `GEN_12 = 12/12`, `8K passkey hit/hit`, `0/64` self-spec mismatch, live `100 Hz` NVML (`energy_power_status: "UNCONTROLLED_LAPTOP_NOT_CLAIMED"`), `0 B` PyTorch teardown, and `EXIT_VRAM_MIB < 50` logged to `verify.log`!
   - Run `3x` R4 CPU checks (`-I -B`, `-I -O -B`, `-I -B -W error`) on the custom modeling/loader code (`surgical_r4.log` -> `R4 CPU 3/3 PASS`, `0` bare asserts).
3. **Mandatory `apros` Public Model Card (`README.md`) + `SHA256SUMS`:**
   - Generate `$HOME/hf-releases/Dory-2.0-4B-CrystalSpec-v2/README.md` with:
     - Valid YAML frontmatter (`base_model`, OpenMDW-1.1 upstream license inheritance matching Stage-1B prototype, `NOTICE_UPSTREAM_LICENSE.txt`, valid root `config.json`),
     - Plain, direct Raz-voice research prose (full honest Pareto comparison table vs BF16 & Stage-1B, explicitly noting +207 MiB vs Stage-1B and every win/loss honestly),
     - Full-repo `hf download ahrazzle/Dory-2.0-4B-CrystalSpec-v2 --local-dir ./Dory-2.0-4B-CrystalSpec-v2` quickstart,
     - Mandatory `### Energy Efficiency & Power Profile` labeled `Provisional Uncontrolled Laptop Telemetry (Not a Controlled Efficiency Claim)` with verbatim disclaimer: *"Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits)."*,
     - ZERO internal IDs (`LPI-*`, `SOP-*`, `EXP-*`, `KG-*`, `CS-*`, `Track S*`, `AUDIT-*`, `#8xxx`, worker/vendor names) and ZERO `/home/` host paths across ALL text/JSON/MD/py files!
   - Pass `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B $HOME/Projects/expedition/scripts/verify_apros_gate.py --dupes "$HOME/hf-releases/Dory-2.0-4B-CrystalSpec-v2/README.md"` with `0` errors and `0` warnings!
   - Generate complete `SHA256SUMS` covering every file in `$HOME/hf-releases/Dory-2.0-4B-CrystalSpec-v2/` (and sync any receipt manifest), verify `sha256sum -c SHA256SUMS` passes 100%.
4. **Fail-Closed Dry-Run -> LIVE Publish -> Post-Upload Hub Audit:**
   - Run `$HOME/.agents/skills/aletheia-hf-publish/scripts/publish_hf_artifact.sh --type model --repo ahrazzle/Dory-2.0-4B-CrystalSpec-v2 --dir "$HOME/hf-releases/Dory-2.0-4B-CrystalSpec-v2" --message "Upload verified Dory 2.0-4B CrystalSpec v2 (V2_PARETO_W8_GAUGE, 3.04 GiB, OpenMDW-1.1)" --dry-run` and require `DRY_RUN_COMPLETE=PASS`.
   - Then run the LIVE publish command (omit `--dry-run`) adding `--collection ahrazzle/siliquant-flagships-6b09fd348ec8b911eb469008 --note "Dory 2.0-4B CrystalSpec v2: V2_PARETO_W8_GAUGE (3.04 GiB, k4_geomean 7.551, KL 0.0558, Top-1 88.50%)"`.
   - Verify live via `hf models info ahrazzle/Dory-2.0-4B-CrystalSpec-v2 --format json` (`private: false`, `config` non-empty, `config.json` in `siblings`, `trackDownloads: true`), fetch live Hub `README.md` and re-run `verify_apros_gate.py --dupes` (`0/0` PASS!), confirm `nvidia-smi` `< 50 MiB` and `WEIGHTS=0` in `expedition/`.
5. **Receipt:** Write a concise `<=25L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/dory2_crystalspec_v2/PUBLISH_LIVE_RECEIPT.md` with live HF URL, Hub commit SHA, weight SHA-256, verified metrics, `EXIT_VRAM_MIB`, and `apros` live-check status.
