# Stage `Nanbeige4.3-3B-SphereMap-v2-CUDA-Metal-IH4` for Blinded Audit & Public HF Release (SOP-13)

## Rules & Strict Safety
- **DO NOT UPLOAD YET** — this step stages, verifies, and gates `$HOME/hf-releases/nanbeige4.3-3b-spheremap-v2/tier2_cuda_metal_ih4/` so an independent read-only blinded auditor can audit the exact final directory before upload!
- **NEVER modify `model.safetensors`**! Verify its SHA-256 BEFORE and AFTER equals `a1dcaa194296acf7e15a30cc1287ba21ede2c13d6ff33fa7eb51ab14f120217f`.
- **ZERO weight files** added or changed inside `$HOME/Projects/expedition/`.
- Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/aletheia-hf-publish/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` BEFORE drafting `README.md`!

## Step 1: Sync Verified Fused Runtime & R4 Receipt into Staging Directory
Target staging directory: `[REDACTED_SECRET:unix_home_path]/hf-releases/nanbeige4.3-3b-spheremap-v2/tier2_cuda_metal_ih4/`
1. Inspect existing `SHA256SUMS`, `quant_manifest.json`, `NOTICE_UPSTREAM_LICENSE.txt`, and `LICENSE` in the staging directory.
2. Copy the verified activation-side `H_64` + register-fused Triton `IH-4` runtime `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/nanbeige43_v2_release/nanbeige_spheremap.py` into `[REDACTED_SECRET:unix_home_path]/hf-releases/nanbeige4.3-3b-spheremap-v2/tier2_cuda_metal_ih4/nanbeige_spheremap.py` (confirm zero `/home/` paths, zero bare `assert`s, zero vendor/workflow IDs inside `nanbeige_spheremap.py`).
3. Copy `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/nanbeige43_v2_release/metrics/nanbeige43_v2_chat_eval_r4_receipt.json` into `eval_r4_fused_receipt.json` (scrubbing any `[REDACTED_SECRET:unix_home_path]` host path strings inside JSON metadata if present — check with `rg '/home/'`!). Also check existing `eval_nvml_receipt.json` and `quant_manifest.json` for any `/home/` host path leaks!
4. Run `python3 -I -B` (using `$HOME/.venvs/aletheia-gpu/bin/python3` with `CUDA_VISIBLE_DEVICES=""`) CPU integrity checks on `nanbeige_spheremap.py` and confirm `test_nanbeige43_v2_release_cpu.py` still passes 3-mode R4 (`-I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s).

## Step 2: Write Crisp, Honest, `apros 0/0` Hugging Face Model Card (`README.md`)
Write `[REDACTED_SECRET:unix_home_path]/hf-releases/nanbeige4.3-3b-spheremap-v2/tier2_cuda_metal_ih4/README.md`:
- Valid YAML frontmatter (`base_model: Nanbeige/Nanbeige4.3-3B`, `license: apache-2.0`, `library_name: transformers`, `tags: [quantization, spheremap, 4-bit, tfp6, ih4, triton, cuda, nanbeige]`).
- Follow `Spark-X2.6-4B-SphereMap-v2-CUDA-Metal-IH4` model card conventions (inspect `[REDACTED_SECRET:unix_home_path]/hf-releases/spark-x2.6-4b-spheremap-v2/tier2_cuda_metal_ih4/README.md` if present for YAML/layout reference!).
- Report ALL exact verified RTX 3080 Laptop GPU (8 GiB VRAM) numbers transparently from `FINDINGS_CHAT_EVAL_R4.md` & `FINDINGS.md`:
  - Base model: `Nanbeige/Nanbeige4.3-3B` (`Apache-2.0`, 22-layer × 2 dual-loop architecture), quantized size `2.539 GiB` (`model.safetensors`, SHA-256 `a1dcaa19...`), `22.64 dB` mean W4 SQNR (min `22.34 dB`, all 154 W4 matrices uniformly rotated including `down_proj`, vs Tier 1 unrotated `L21.down_proj` collapse to `19.30 dB` which we honestly chose NOT to ship).
  - End-to-end 128-token autoregressive decode (warmed up, batch=1, activation-side `H_64` + register-fused Triton `IH-4` GEMV): **`14.42 tok/s`** vs `6.29 tok/s` BF16 streaming (**`2.29×` faster**), **`5.17 J/tok`** (`0.193 tok/J`, `74.56 W`, `0.184 Wh`) vs `8.27 J/tok` BF16 (**`-37.4%` board energy per token**, uncontrolled laptop NVML disclaimer included!), peak board VRAM **`3,329 MiB`** vs `7,365 MiB` BF16 (**`-54.8%` VRAM**).
  - Full 5-prompt direct chat (`13.41 tok/s`, `5.71 J/tok`, `1.143 Wh`) vs BF16 (`6.45 tok/s`, `8.23 J/tok`, `1.629 Wh`); **Chat PPL `119.68`** vs `136.84` BF16 (`-12.54%`, M=8) / `120.38` vs `139.36` (M=1), `79.24%` Top-1 agreement, `KL 0.2777` nats, `Logit RMSE 1.196`, `NaN=0`, `Inf=0`, `0` triple repeats.
  - Direct chat (`enable_thinking=False`, 384 cap): **`4/5` PASS** matching BF16 `4/5` (both pass P1 arithmetic, P2 algebra, P3 Python `is_prime` across `100,101` sieve checks, P4 logic; both share the same P5 conceptual error). Thinking mode (`512` cap): **`2/2` PASS** matching BF16 `2/2`.
  - Numerical kernel parity: FP32 exact `620/620` (`max_abs_err 8.58e-6`, `min_cos 0.99999999999992`), BF16 `min_cos 0.99999315` across `9,546,240` outputs (honestly noting near-zero cancellation exceeds 1 local BF16 ULP because the fused kernel avoids intermediate BF16 weight rounding).
  - Clean minimal usage snippet showing how to load with `nanbeige_spheremap.py` + official chat template (`enable_thinking=False` and default thinking mode).
  - **STRICT HYGIENE:** ZERO internal workflow IDs (`Track S*`, `EXP-Q*`, `KG-*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `#45xx`), ZERO `/home/` host paths, ZERO em-dashes, ZERO vendor/LLM names!
  - Gate `README.md` with:
    `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py [REDACTED_SECRET:unix_home_path]/hf-releases/nanbeige4.3-3b-spheremap-v2/tier2_cuda_metal_ih4/README.md --dupes --strict`
    until **`0 failure(s), 0 warning(s)`**!

## Step 3: Seal `SHA256SUMS` & Verify Everything
- Regenerate `[REDACTED_SECRET:unix_home_path]/hf-releases/nanbeige4.3-3b-spheremap-v2/tier2_cuda_metal_ih4/SHA256SUMS` covering EVERY file in `tier2_cuda_metal_ih4/` (sorted cleanly, excluding `SHA256SUMS` itself).
- Verify `sha256sum -c SHA256SUMS` passes 100%, confirm `model.safetensors` SHA-256 is STILL `a1dcaa194296acf7e15a30cc1287ba21ede2c13d6ff33fa7eb51ab14f120217f`, and confirm ZERO `/home/` strings across all non-binary files (`rg '/home/'` on `.md .py .json .txt SHA256SUMS`).
- Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/nanbeige43_v2_release/STAGING_RECEIPT.md` (`<=25` lines) listing file count, `SHA256SUMS` count, `model.safetensors` SHA-256, `apros` `0/0` result, and `READY_FOR_BLINDED_AUDIT`.
