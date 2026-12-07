# Worker Brief: `s193-gemma4-e4b-gpu` — Track S193 (`EXP-Q90`: `Gemma-4-E4B-it` `8B` Flagship Scaling + `SOP-22` `U-1` `Sloane Had.16.3 + Zero-Perm ActGram-EF` Composition)

## Mission & Strict Resource Constraints (`K-06` + Kaizen #39!)
- **SOLE GPU WORKER ON RTX 3080 (`8 GiB` VRAM, `31 GiB` RAM).**
- **HARD `NO-CLAUDE` RULE:** NEVER invoke Claude anywhere.
- **HOST RAM SAFETY (CRITICAL FOR `8B` MODEL ON `31 GiB` RAM):**
  - **NEVER** load the entire `~16 GiB` BF16 `google/gemma-4-E4B-it` model into CPU RAM at once with `AutoModelForCausalLM.from_pretrained(...)`!
  - Instead, download `google/gemma-4-E4B-it` cleanly using `hf download google/gemma-4-E4B-it` (verify license `Apache-2.0` / inherited Gemma-4 license & config architecture first), then **stream layer-by-layer directly from `safetensors.safe_open`** (keeping peak CPU RSS `< 6 GiB` and peak GPU VRAM `< 6.5 GiB`, freeing each BF16 layer immediately after packing/quantizing + `gc.collect()` + `torch.cuda.empty_cache()`!).
  - Wrap EVERY GPU or multi-GB Python command with:
    `time env PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 900 -- "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B <script> <args>`
    (Notice: builtin `time` BEFORE `host_resource_guard.py`, NEVER after `--`!).
- **KAIZEN #39 1-PASS LIVE-GPU & `< 350K` CONTEXT DISCIPLINE (`profiles/probe.md`):**
  - Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md` (lines 1–80) and inspect `$HOME/Projects/siligemma/` (`rg -n`, `<= 120L` slices) to reuse our certified `SiliGemma 2.0` (`BOS=2`, `262K` CPU-PLE, `Sloane Had.16.3`, `LoopCD-Hidden`, `Hamming(72,64)` SECDED, `<=48`-reg `sm_86` CUDA Graph engine) without reinventing the wheel!
  - BEFORE running `--run-live-gpu` ONCE, pass ALL 4 fast local preflight gates:
    1. **Tokenizer BOS Check:** Confirm `ids[0] == 2` (`bos_token_id == 2`, `silitok` contract).
    2. **Full-Scope AST + Mock Verdict/Report Dry-Run:** Zero bare `assert` on trust paths, zero `AST_DUP_DEF`, zero `unix_home_path` leaks (`$HOME`/relative paths only), mock JSON/report round-trip clean.
    3. **`--torch-selftest` (Synthetic Tiny Proxy of ALL Real `Gemma4-E4B` Layer Classes):** Verify hybrid sliding/full attention + PLE + KV-sharing layer classes, strict `state_dict` key parity, max-shape VRAM peak estimate, 1-chunk NLL, `Had.16.3 + ActGram-EF` math (zero-perm Cholesky/LDL error diffusion after `Had.16.3` rotation, verifying `ActGram-EF` preserves exact `O(1)` metadata!), AND **isolated helper-frame teardown `torch.cuda.memory_allocated() == 0`**!
    4. **NVML Summary Fix:** Call `nvml.summary()` strictly **AFTER** exiting the NVML context manager (NEVER pre-`__exit__`!) so `nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`, and `peak_temp_c` are 100% physically valid, and include the exact uncontrollable-variables disclaimer.
  - **Flush `STAGE1_VERDICT.json` & `STAGE1_REPORT.md` BEFORE final helper-scoped teardown**, and confirm post-exit `nvidia-smi < 50 MiB` (`WEIGHTS=0` in `expedition/`, store any packed `.slgb` binary strictly in `$HOME/hf-releases/siligemma-4-e4b-stage1/` or `$HOME/.cache/siligemma-e4b/`!).

## Scientific Design & Preregistered Kill Gates (`$HOME/Projects/expedition/track-s193-gemma4-e4b/`)
Create `PREREG_W22_S193_GEMMA4_E4B.json` BEFORE live GPU execution with strictly disjoint equal-length `cal` vs `held_out_eval` splits (`WT2` + `GSM8K`, uniform token-weighted NLL):
1. **`KG-E4B-1` (Streaming Fit & Static VRAM Ceiling on `8 GiB` RTX 3080):**
   - Full `google/gemma-4-E4B-it` (`~8B` total params) packed cleanly via our `SiliGemma V2` stratified lattice format (`.slgb`, `262K` CPU-PLE kept off-GPU via async DMA, `0 B`-KV upper-layer sharing respected!) into **`<= 5.8 GiB` static VRAM** with `0 B` dynamic allocation during decode, passing CRC-32 + `Hamming(72,64)` SECDED + device IRIS integrity checks!
2. **`KG-E4B-2` (`SOP-22` `U-1` Compositional Hypothesis — `Sloane Had.16.3 + Zero-Perm ActGram-EF` vs `Had.16.3`-Only & `Contig BH4`):**
   - Measure **layer-wise Output SQNR (dB)** AND **end-to-end live uniform token-weighted `WT2` + `GSM8K` NLL/PPL** (strictly disjoint `cal` vs `held_out_eval`, `BOS=2`) across 3 matched arms at equal BPW (`~4.0–4.5 bpw`):
     - **Arm A:** Contiguous `BH4` (baseline)
     - **Arm B:** `Sloane Had.16.3` only (`SiliGemma V2` default)
     - **Arm C (`U-1` Unlock):** **`Sloane Had.16.3` followed by Zero-Permutation `ActGram-EF`** (`H_act = X^T X` from `cal` split only!)
   - Kill Gate: Arm C beats BOTH Arm A and Arm B by `>= +0.25 dB` mean Output SQNR AND strictly reduces held-out `WT2` NLL without degrading `GSM8K` (honestly report `PROMOTE_U1` vs `KEEP_HAD163_ONLY` vs `KILL_FALSIFIED` — never force a positive!).
3. **`KG-E4B-3` (Bare-Metal `sm_86` Throughput, Adaptive `LoopCD-Hidden`, & Live NVML Energy):**
   - Benchmark real `Gemma-4-E4B` decode on RTX 3080 (`B=1` `K=1` CUDA Graph, `B=1` Adaptive `LoopCD-Hidden` if recurrence improves held-out `GSM8K` without hurting `WT2`, and `B=16`) with live `100 Hz` NVML (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`, `peak_temp_c`).
   - Target: **`B=1 K=1 >= 75 tok/s`** on `8B` `Gemma-4-E4B` inside `8 GiB` VRAM (honest silicon measurement!).
4. **Verification & Hygiene (`3x -I` + `audit-check`):**
   - `test_s193_cpu.py` (`3x -I` parity PASS) + `--check` (`3x -I` bit-identical PASS).
   - `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s193-gemma4-e4b" --scripts --safety-scan --include-host-hygiene --strict-ancestors` -> **`PASS (0 leaks, WEIGHTS=0, ELF=0, PYCACHE=0)`**.
   - Append concise verdict row to `verification/AUDIT_LOG.md` & update `EXP-Q90` in `cartography/EXPERIMENTATION_QUEUE.md`.

## Mandatory Completion Handoff (`SOP-17`)
- Keep worker context `< 350K` tokens.
- Post `<= 12`-line `[done]` receipt to `@coordinator` via `post_message` (verdict path + SHA-256, `KG-E4B-1..3` measured metrics, `Arm A/B/C` table, NVML power/energy, `nvidia-smi < 50 MiB`, `3x -I` + `audit-check` PASS) AND call `swarm_wait` in the **same final turn**!
