Complete the deferred local RTX 3080 verification for **Dory 2.0 4B (`CrystalSpec`) Stage-1B W4A16 Prototype** and publish it to public Hugging Face under namespace `ahrazzle/...`, strictly following **SOP-13**, skill `aletheia-hf-publish`, skill `hf-cli`, and skill `apros`. The PI has explicitly rebooted the machine (RTX 3080 is fresh and idle at 1 MiB) and explicitly authorized this public Hugging Face prototype upload tonight.

### Mandatory Pre-Read (Do FIRST)
1. `$HOME/.agents/skills/aletheia-hf-publish/SKILL.md` (and inspect `publish_hf_artifact.sh` or any audit scripts referenced there)
2. `$HOME/.agents/skills/hf-cli/SKILL.md`
3. `$HOME/.agents/skills/apros/SKILL.md` and `$HOME/.agents/skills/apros/references/clean-writing.md`
4. `$HOME/Projects/expedition/scratch/sprint_dec24/DORY2_STAGE1B_REPORT.md`
5. `$HOME/Projects/expedition/scratch/sprint_dec24/dory2_stage1b_run/STAGE1B_E2E_BENCH.json`
6. `$HOME/Projects/expedition/scratch/sprint_dec24/dory2_stage1b_run/SOP27_WHY_PEEL_DORY_STAGE1B.md`

### Step 1: Local RTX 3080 NVML Telemetry + Deferred Benchmarks (`$0.00` Cloud Spend!)
- **ZERO Modal/Nebius cloud spend** — use the local RTX 3080 GPU exclusively!
- Wrap EVERY GPU script with:
  `PYTORCH_ALLOC_CONF=expandable_segments:True python3 -I -B "$HOME/Projects/expedition/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 600 -- "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B <script>`
- Inspect and run (in sequence, checking `memory_allocated()==0` and `nvidia-smi < 50 MiB` between scripts!):
  1. `$HOME/Projects/expedition/scratch/sprint_dec24/dory2_stage1b_run/bench_stage1b_e2e.py` — ensure it cleanly records genuine local RTX 3080 NVML fields (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run` + mandatory energy variability disclaimer) AND verifies clean load + coherent generation from `$HOME/hf-releases/dory2-4b-crystalspec-stage1b/`! (If the script has a known teardown closure-ref check or needs a small non-invasive fix to flush its JSON cleanly, fix it cleanly and keep `STAGE1B_E2E_BENCH.json` updated!)
  2. `$HOME/Projects/expedition/scratch/sprint_dec24/dory2_stage1b_run/run_stage1b_lyapunov.py` — run if fast (`<= 3 min`), saving its JSON output.
  3. `$HOME/Projects/expedition/scratch/sprint_dec24/dory2_stage1b_run/run_stage1b_longctx.py` — run if fast (`<= 3 min`), saving its JSON output (noting exact token count, e.g. 128 vs 1024 if configurable without exceeding 8 GiB VRAM).
- Copy the verified fresh NVML/E2E JSON summary into `$HOME/hf-releases/dory2-4b-crystalspec-stage1b/NVML_TELEMETRY.json` (and update `STAGE1B_METRICS.json` if appropriate).

### Step 2: Staging Hygiene, Upstream License & `apros`-Gated Model Card (`SOP-13`)
- Fix permissions: `chmod 0644 "$HOME/hf-releases/dory2-4b-crystalspec-stage1b/model.safetensors"`.
- Verify exact upstream NVIDIA Dory 2.0 4B base model license (check local HF cache or `hf` CLI metadata) and include the exact upstream `LICENSE` / `NOTICE` file + accurate YAML frontmatter (`license:`, `base_model:`, `tags:`, `library_name:`).
- Confirm `WEIGHTS=0` in `$HOME/Projects/expedition/`.
- Check existing `ahrazzle` HF repos via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` / `hf` CLI to match naming style (target slug e.g. `ahrazzle/Dory-2.0-4B-CrystalSpec-W4A16-Prototype`, clearly labeled as a **Prototype**).
- Write `$HOME/hf-releases/dory2-4b-crystalspec-stage1b/README.md` following `apros`:
  - Include exact measured metrics: `2.8403 GiB` W4A16 vs `8.23 GB` BF16 base, WT2 `10.3515` (`0.9808x`), C4 `19.0282` (`0.9851x`), Math `2.2070` (`0.9696x`), RTX 3080 E2E throughput & peak VRAM, fresh measured RTX 3080 NVML power & energy (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run` + verbatim variability disclaimer), Lyapunov/long-context findings if measured, and reproducible loading snippet.
  - Honest scope & limitations: clearly mark as a prototype, honestly report the MTP-4 sidecar's strong in-domain math acceptance vs OOD drop on C4/WT2, the sparse `relu^2` tie-margin caveat, and any long-context eval limits.
  - **STRICT PRIVACY & HYGIENE (`SOP-13`):** ZERO internal IDs (`Track S*`, `EXP-Q*`, `KG-*`, `LPI-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `#45xx`, internal `Stage-1A`/`Stage-1B` sprint jargon), ZERO `/home/<user>` paths, ZERO agent/model/CLI names, ZERO secrets, ZERO em dashes.
  - Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes "$HOME/hf-releases/dory2-4b-crystalspec-stage1b/README.md"` and require **`exit 0` (`0` err, `0` warn)**!

### Step 3: Checksum Resync, Audit & Live HF Publish
- Regenerate `$HOME/hf-releases/dory2-4b-crystalspec-stage1b/SHA256SUMS` over all release files (excluding `SHA256SUMS` itself) and verify `sha256sum -c SHA256SUMS` passes 100%.
- Run the `aletheia-hf-publish` audit + upload workflow (`publish_hf_artifact.sh` or `hf` CLI via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`, NEVER `/usr/bin/python3`).
- Verify the live public HF repo URL, remote file listing, `model.safetensors`, and `SHA256SUMS`.

### Step 4: Receipt (`<=35L`)
- Write `$HOME/Projects/expedition/scratch/sprint_dec24/DORY_STAGE1B_HF_PUBLISH_RECEIPT.md` (`<=35L`) with: live public HF repo URL, commit SHA, file count & total size, fresh RTX 3080 NVML readings (`W`, `J/tok`, `tok/J`, `Wh`), Lyapunov/longctx highlights, `SHA256SUMS` status, `verify_apros_gate.py --dupes` exit status, upstream license verified, and confirmation that local GPU VRAM is back to `0 MiB / idle` on exit.
