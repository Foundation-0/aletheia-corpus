# Task: Publish `ahrazzle/open-dcoder-0.5B-pact-q4-mlabs` to Hugging Face Hub & Add to Diffusion Models Collection

## Objective
Complete the `apros`-gated model card (`README.md`), regenerate & verify `SHA256SUMS`, pass the `aletheia-hf-publish` pre-publish audit, upload `[REDACTED_SECRET:unix_home_path]/hf-releases/diffusion/open-dcoder-0.5B-pact-q4-mlabs/` publicly to **`ahrazzle/open-dcoder-0.5B-pact-q4-mlabs`**, and add it to the public **`Diffusion Models` collection (`ahrazzle/diffusion-models-6b28ca47b00bd45ef8a7a49f`)**.

## Mandatory Skills & Primary Artifacts to Read First
1. `[REDACTED_SECRET:unix_home_path]/.agents/skills/aletheia-hf-publish/SKILL.md` (follow SOP-13 & `publish_hf_artifact.sh` rules strictly)
2. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
3. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/clean-writing.md`
4. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md`
5. `[REDACTED_SECRET:unix_home_path]/hf-releases/diffusion/open-dcoder-0.5B-pact-q4-mlabs/BENCHMARK_RECEIPT.json`
6. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_WAVE2A_AVX512_STAGE.md`
7. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_HF_WAVE2A_OPEN_DCODER.md`
8. Inspect the directory listing and quickstart CLI flags of `[REDACTED_SECRET:unix_home_path]/hf-releases/diffusion/open-dcoder-0.5B-pact-q4-mlabs/` so every command in the README is 100% exact and verified.

## Hard Constraints (Non-Negotiable)
1. **ZERO em dashes (`—`), en dashes used as prose dashes, or `--` prose dashes** anywhere in `README.md` or the collection note!
2. **ZERO `sili-` prefixes** anywhere.
3. **ZERO internal IDs** anywhere: no `LPI-*`, `Wave 1*`/`Wave 2*`, `W21`, `KG-*`, `SOP-*`, `Track S*`, `CS-*`, `EXP-Q*`, `AUDIT-*`, `#45xx`, or internal scratch paths.
4. **ZERO host paths** (`[REDACTED_SECRET:unix_home_path]`, `[REDACTED_SECRET:unix_home_path]`) or secrets.
5. **Mandatory `apros` + `clean-writing` gate:** Run
   `PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes [REDACTED_SECRET:unix_home_path]/hf-releases/diffusion/open-dcoder-0.5B-pact-q4-mlabs/README.md`
   and iterate until **`rc=0`, `0 failure(s)`, `0 warning(s)`**!
6. **British spelling & Raz voice:** Keep it grounded, direct, technical, honest about limitations, and focused on real user value. No hype, no filler transitions, no stock intros.
7. **YAML Frontmatter accuracy:**
   - `license: apache-2.0`
   - `base_model: fredzzp/open-dcoder-0.5B`
   - `base_model_relation: quantized`
   - `pipeline_tag: text-generation`
   - Do NOT claim plug-and-play `transformers` `AutoModelForCausalLM.from_pretrained` if this repo uses our custom packed format + C++20/PyTorch runner (`run_open_dcoder.py`); explain clearly how the packed checkpoint + C++20 AVX-512 / portable OpenMP runtime works and give exact runnable build/run commands!
   - Clean tags: `diffusion-llm`, `masked-diffusion`, `code-generation`, `quantization`, `int4`, `avx512`, `cpu-inference`, `pact`, `mlabs`.
8. **Honest Numbers & Scope (verify every single number against `BENCHMARK_RECEIPT.json`):**
   - Upstream base: `fredzzp/open-dcoder-0.5B` at pinned commit `d0d86d5b99960c05258bb1f8265dd91564dbac67` (Apache-2.0, `NOTICE_UPSTREAM_LICENSE.txt` bundled).
   - Size: `414,046,648 B` (~414 MB) packed binary vs `1.26 GB` upstream BF16 `model.safetensors` (`3.044x` smaller on disk; explicitly note tied vs deduplicated embedding storage accurately per `BENCHMARK_RECEIPT.json`).
   - Mixed-precision quantization (`PCWSC-VB`: 11 sensitive Value-Brake layers kept in INT8 + Hessian-regularized PC-WSC ridge 0.15 GPTQ W4 G32 on remaining linear layers):
     - KL vs FP32 at 20%/50%/80% mask ratios: `0.000248 / 0.001171 / 0.006192` nats.
     - Byte-matched random-protected INT4 control (`RandProt-Q4`): `0.003969 / 0.122668 / 0.032106` nats (`104.78x` lower KL at 50% masking, `5.18x` lower at 80%).
     - Negative ablation finding worth reporting honestly: applying Hadamard-128 rotation (`H128`) hurt KL by `1.87x` to `2.90x` at identical byte budget once the outlier Value-Brake layers were protected in INT8, because 128-channel mixing smears energy across four 32-element quantization groups.
   - Parallel decoding (`PACT`, citing `arXiv:2611.04152v1`) + M-tiled AVX-512 C++20 GEMM kernel:
     - Single-pass packed CPU forward: `240.33 ms` vs `320.13 ms` matched native FP32 (`1.332x` faster) and `770.94 ms` matched native BF16 (`3.208x` faster), peak RSS `1.44 GB` vs `3.77 GB` FP32 (`62.65%` reduction), `2.73e-11` KL vs expanded dequantized weights (`64/64` top-1 token match, `10/10` bit-identical generated sequences).
     - End-to-end 10-task executable Python suite (Intel Core i9-11900H, 4 threads, CPU-only): `2.497x` real wall speedup (`103.96s` / `276` NFE vs FP32 64-step stock `259.61s` / `640` NFE), `3/10` executable `pass@1` vs `1/10` stock FP32 and `1/10` byte-matched `RandProt-Q4`, distinct-2 diversity `0.8413` (`0.9983x` stock), `1.54%` pad.
   - Explicit limitations: 10-task Python evaluation is a small functional benchmark rather than full HumanEval+; CPU latency measured on Intel Core i9-11900H AVX-512 (4 threads) with no GPU power/NVML telemetry since inference runs on CPU; portable C++20 OpenMP fallback passed x86_64 correctness tests (`104/104` matrix tests, `64/64` probe matches) and has not yet been benchmarked on ARM / Apple Silicon hardware.
9. **Clean Stage & `SHA256SUMS`:**
   - Ensure NO `__pycache__`, `.pyc`, `.tmp`, or stray files exist in `[REDACTED_SECRET:unix_home_path]/hf-releases/diffusion/open-dcoder-0.5B-pact-q4-mlabs/`.
   - Regenerate `SHA256SUMS` covering all files in the directory (excluding `SHA256SUMS` itself) and verify `sha256sum -c SHA256SUMS` passes 100%.
   - Do NOT copy any weight files into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`.
10. **Publish & Collection Add:**
    - Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` or the `hf` CLI (NEVER `/usr/bin/python3`).
    - Run `aletheia-hf-publish` audit/dry-run first, confirm clean PASS, then upload publicly to `ahrazzle/open-dcoder-0.5B-pact-q4-mlabs`.
    - Add `ahrazzle/open-dcoder-0.5B-pact-q4-mlabs` to HF collection `ahrazzle/diffusion-models-6b28ca47b00bd45ef8a7a49f` with a concise note (`<= 150` chars, zero em dashes, zero internal IDs).
    - Verify live public repo URL, file count, README fetch, `NOTICE_UPSTREAM_LICENSE.txt`, and collection item list (should now have 2 items).

## Deliverable
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_HF_OPEN_DCODER_PUBLISHED.md` containing:
1. Live HF model URL + commit SHA + live collection URL + item count.
2. Exact `verify_apros_gate.py --dupes` output (`0 failures, 0 warnings`) + hygiene grep results (`0` em dashes, `0` internal IDs, `0` `sili-`, `0` host paths).
3. `sha256sum -c SHA256SUMS` result + file count + total upload bytes.
4. Summary of `aletheia-hf-publish` pre-publish audit & live verification checks.
