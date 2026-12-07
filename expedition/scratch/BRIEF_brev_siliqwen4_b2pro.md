# Mission: Live 1-Pass Brev sm_120a Build -> Local RTX 3080 8GB NVML Bench -> Live HF Publish (`ahrazzle/SiliQwen-4-35B-A3B-8GB-B2-Pro`)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md` AND read `$HOME/.agents/skills/aletheia-hf-publish/SKILL.md` (plus `references/RESEARCH_MODEL_CARD_TEMPLATE.md` and `scripts/publish_hf_artifact.sh`) FIRST.

## Hard Guardrails (ZERO Exceptions)
1. **ZERO Claude (`H4`):** Do not call Claude for anything here.
2. **Spend & Teardown Discipline (`brev=0` GUARANTEED):**
   - Check `brev ls` FIRST (confirm `0` running). Check `cartography/COMPUTE_CREDITS.md` (`~$89.72` Brev remaining).
   - Hard spend cap: **`< $10.00`** (target `1× g7e.4xlarge` `95 GiB sm_120a`, `60–90 min = $4.80–$7.20`, or closest available `>=80 GiB` GPU on Brev if `g7e.4xlarge` unavailable; if no single GPU `<$10` total is available, STOP and report before spending!).
   - **MANDATORY TEARDOWN:** As soon as artifacts & JSON telemetry are downloaded locally (OR on any fatal error/timeout), IMMEDIATELY delete the Brev instance (`brev delete ... --yes` / verify `brev ls` shows `0` running instances!). NEVER leave a Brev instance alive!
3. **WEIGHTS=0 inside `expedition/`:** Store ALL downloaded model/PLE weights ONLY in `$HOME/hf-releases/SiliQwen-4-35B-A3B-8GB-B2-Pro/` (never inside `$HOME/Projects/expedition/` or git working trees).
4. **Local GPU Safety (`K-06`):** Run the local RTX 3080 8 GiB benchmark strictly wrapped via:
   `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --min-mem-gib 8 --require-gpu-idle --timeout-seconds 300 -- ...`
   (Check `nvidia-smi` free and `MemAvailable` first; if `MemAvailable < 8 GiB`, check cleanly and wait/report rather than OOMing the host!)
5. **Fail-Closed Quality Gate + Publish-First (`SOP-11b` / `SOP-13`):**
   - Publish to HF ONLY if the built `B2 Pro` model passes real held-out PPL/KL sanity gates, produces coherent non-degenerate text on live prompts, AND fits & runs cleanly on the local `RTX 3080 8 GiB` (`peak VRAM <= 7.8 GiB`)!
   - If real silicon passes -> publish IMMEDIATELY under PI's standing publish-first order (`[PRE-AUDIT / LIVE-PREVIEW]`, `0` secrets, `0` host paths, `0` internal IDs, Apache-2.0 `LICENSE`/`NOTICE`, `SHA256SUMS`, real NVML telemetry `nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run` + disclaimer).
   - If real silicon fails a quality/OOM kill-gate -> tear down Brev (`brev=0`), save exact diagnostic telemetry, DO NOT upload broken weights, and report exact diagnosis immediately!

## Execution Plan
1. **Pre-Flight Local Check:** Inspect `$HOME/Projects/siliqwen` (`feat/siliqwen4-bankai-8gb @ ff2cd23755af`), especially `scripts/run_brev_siliqwen4_build.sh`, `diagnose_real_qwen4_ple.py`, and the `.slqw v4` packer/loader. Verify every flag/path is concrete (no placeholders, `K=1` LoRA default, `SLQW4PLE` + `Q5` QSA enabled, real `Qwen/Qwen4-35B-A3B@849378c8` revision pinned). If any small bug in the build script would burn cloud time, fix and verify `--dry-run` locally FIRST!
2. **Launch Brev `1× sm_120a` & Run Step 1 (`~60s` Real `layers.1.ple` Diagnosis):**
   - Run `diagnose_real_qwen4_ple.py` on the real `38.15 GiB` `layers.1.ple` BF16 weights of `Qwen/Qwen4-35B-A3B@849378c8` using our `248,320`-token `Bayt al-Hikma` / `TokenPage` clusters!
   - Save `real_qwen4_ple_diagnosis.json` (actual Reg-A vs Reg-B intra-cluster variance, real SQNR for `G0..G4`, real optimal `SLQW4PLE` bitwidth & RAM footprint!).
3. **Run Step 2 (Full `SiliQwen-4-35B-A3B-8GB-B2-Pro` Build + Real Quality Gates on Brev):**
   - Quantize/pack `B2 Pro` (`PostTrain-KN` + `D4/E8` + `SLQW4PLE` + `Q5` QSA + `K=1` LoRA recovery), measure real held-out WikiText-2 PPL & KL divergence vs BF16 (and 10m baseline control if time/budget permits within `<$10`), verify coherent generation outputs, and record exact build wall-time & cost!
4. **Download & Teardown (`brev=0` VERIFIED):**
   - Pull the compact `.slqw v4` artifact + tokenizer/config files + `real_qwen4_ple_diagnosis.json` + `brev_build_telemetry.json` into `$HOME/hf-releases/SiliQwen-4-35B-A3B-8GB-B2-Pro/`.
   - **IMMEDIATELY delete Brev instance and verify `brev ls` shows `0` active instances!**
5. **Local `RTX 3080 8 GiB` Live Inference & NVML Benchmark (`host_resource_guard.py`):**
   - Load `$HOME/hf-releases/SiliQwen-4-35B-A3B-8GB-B2-Pro/` on the local `RTX 3080 8 GiB + 31 GiB RAM`, run real generation prompts, record peak VRAM (`<= 7.8 GiB`), host RSS, prefill/decode `tok/s`, and real NVML telemetry (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`).
6. **Publish Live to Hugging Face (`SOP-13` / `SOP-11b`):**
   - Stage complete model repo in `$HOME/hf-releases/SiliQwen-4-35B-A3B-8GB-B2-Pro/` with clean Model Card (`README.md`), `LICENSE` (Apache-2.0), `NOTICE`, `SHA256SUMS`, telemetry JSONs, `audit-check` + `publish_hf_artifact.sh` PASS (`0` internal IDs/host paths/secrets), and upload to **`ahrazzle/SiliQwen-4-35B-A3B-8GB-B2-Pro`** (`--repo-type model`).
   - Also push `data/real_qwen4_ple_diagnosis.json` + updated real-weight summary table to **`ahrazzle/qwen4-linguistic-tokenpage-ple`** (`--repo-type dataset`) so the live dataset reflects REAL `layers.1.ple` weight numbers too!
   - Update `cartography/COMPUTE_CREDITS.md` with actual Brev spend & remaining balance.

## Output
Write complete receipt to `$HOME/Projects/expedition/scratch/BREV_SILIQWEN4_B2PRO_LIVE_RECEIPT.md` (Brev cost, `brev=0` confirmation, real `layers.1.ple` SQNR, real PPL/KL, local RTX 3080 VRAM/`tok/s`/NVML metrics, live HF URLs & commit revs, `SHA256SUMS`). Post `<=8L / <=1,500 B` `[done]` to `@coordinator`, then `swarm_wait`.
