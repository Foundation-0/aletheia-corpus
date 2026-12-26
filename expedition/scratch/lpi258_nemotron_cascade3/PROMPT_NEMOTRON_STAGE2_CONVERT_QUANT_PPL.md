# LPI-258 Stage 2 (HF -> BF16 GGUF -> Imarix -> Architecture-Aware Hybrid Quantization -> Head-to-Head WikiText-2 PPL): `nvidia/Nemotron-Labs-Cascade-3-30B-A3B`

## Strict Rules (`SOP-13`, `K-06`, `H4`, `WEIGHTS=0`)
- **STRICT `WEIGHTS=0` IN `expedition/`:** ALL `.safetensors`, `.gguf`, `.imatrix`, and staged release files MUST live EXCLUSIVELY under `[REDACTED_SECRET:unix_home_path]/hf-releases/`. NEVER place weights or GGUFs inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`.
- **NO PUBLIC HF UPLOAD (`SOP-13`):** Stage cleanly in `[REDACTED_SECRET:unix_home_path]/hf-releases/staging/Nemotron-Labs-Cascade-3-30B-A3B-GGUF-mlabs/` and STOP before any `hf upload`! PI sign-off + `apros` model card review comes next.
- **CPU-ONLY WITH `host_resource_guard.py` (`K-06`):** `GPU0` is in `GPU_NEEDS_RESET`, so run 100% on CPU (`-ngl 0`) and wrap EVERY heavy binary (`convert_hf_to_gguf.py`, `llama-imatrix`, `llama-quantize`, `llama-perplexity`, `llama-cli`) via:
  `python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --min-mem-gib 10 --timeout-seconds 1800 -- <cmd>` (do NOT pass `--require-gpu-idle`).
- **NO BARE `assert`s** in any Python helper; **ZERO EM DASHES (`\u2014`)** in ALL markdown files!
- **ZERO `sili-` prefixes** anywhere in filenames or reports! Use `-mlabs` suffix cleanly!

## Verified Inputs Already Staged on Disk
- HF checkpoint (`13/13` shards, `63,156,689,416` bytes, `OpenMDW-1.1`): `[REDACTED_SECRET:unix_home_path]/hf-releases/cache/nemotron-cascade-3-30b-a3b`
- `llama.cpp b13578` binaries: `[REDACTED_SECRET:unix_home_path]/hf-releases/tools/llama.cpp/bin/llama-b13578/{llama-quantize,llama-imatrix,llama-perplexity,llama-cli}`
- Converter & `gguf-py`: `[REDACTED_SECRET:unix_home_path]/hf-releases/tools/llama.cpp/src/convert_hf_to_gguf.py` + `PYTHONPATH=[REDACTED_SECRET:unix_home_path]/hf-releases/tools/llama.cpp/src/gguf-py` with `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -B`
- Calibration text: `[REDACTED_SECRET:unix_home_path]/hf-releases/cache/calib_wikitext2_mixed.txt` (`127,643 B`)
- Held-out WikiText-2 test text: `[REDACTED_SECRET:unix_home_path]/hf-releases/cache/wikitext2_test.txt` (`1,292,013 B`)

## Exact Pipeline Steps
1. **Step 1 - Convert HF to BF16 GGUF & Audit Live GGUF Tensor Names:**
   - Convert `[REDACTED_SECRET:unix_home_path]/hf-releases/cache/nemotron-cascade-3-30b-a3b` -> `[REDACTED_SECRET:unix_home_path]/hf-releases/cache/nemotron-cascade-3-30b-a3b-bf16.gguf` (`--outtype bf16`).
   - Run a `<2s` Python `gguf.GGUFReader` inspection over the live BF16 GGUF header to verify the EXACT count & byte share of routed expert tensors (`blk\.[0-9]+\.ffn_(up|down)_exps\.weight`) vs spine tensors (`token_embd`, `output`, `attn_*`, `ssm_*`, `ffn_gate_inp`, `ffn_*_shexp`, `moe_latent_*`, norms). Confirm ZERO missed experts and ZERO accidental spine regex hits!
2. **Step 2 - Compute Calibration Imatrix (`llama-imatrix`):**
   - Run `llama-imatrix -m [REDACTED_SECRET:unix_home_path]/hf-releases/cache/nemotron-cascade-3-30b-a3b-bf16.gguf -f [REDACTED_SECRET:unix_home_path]/hf-releases/cache/calib_wikitext2_mixed.txt -o [REDACTED_SECRET:unix_home_path]/hf-releases/cache/nemotron-cascade-3-30b-a3b.imatrix -c 512 --chunks 24 -ngl 0 -t 12` (time 4 chunks first if needed; adjust `--chunks` between `16` and `32` so imatrix completes comfortably under 10 minutes with solid coverage!).
3. **Step 3 - Quantize 2 Architecture-Aware Consumer Builds + 1 Matched-Size Uniform Baseline:**
   Stage into `[REDACTED_SECRET:unix_home_path]/hf-releases/staging/Nemotron-Labs-Cascade-3-30B-A3B-GGUF-mlabs/`:
   - **Build A (8 GiB Consumer GPU Target, strictly `< 7.7 GiB` for KV-cache headroom):**
     `Nemotron-Labs-Cascade-3-30B-A3B-R3080-8GB-mlabs.gguf` - base spine `Q6_K` (or `Q8_0` if total stays `< 7.7 GiB`!) + `--tensor-type 'blk\.[0-9]+\.ffn_(up|down)_exps\.weight=IQ1_M'` (using `--imatrix`). Verify exact size in GiB!
   - **Build B (10 GiB RTX 3080 Target, strictly `< 9.4 GiB` for KV-cache headroom):**
     `Nemotron-Labs-Cascade-3-30B-A3B-R3080-10GB-mlabs.gguf` - base spine `Q8_0` + `--tensor-type 'blk\.[0-9]+\.ffn_(up|down)_exps\.weight=IQ2_XXS'` (or `IQ2_XS` if total stays `< 9.4 GiB`!) using `--imatrix`. Verify exact size in GiB!
   - **Control Baseline (Matched-Size Uniform Quant, ZERO Spine Protection):**
     `Nemotron-Labs-Cascade-3-30B-A3B-uniform-baseline.gguf` (placed in `[REDACTED_SECRET:unix_home_path]/hf-releases/cache/`, NOT in public staging!) - uniform `IQ2_XXS` (or `IQ1_M` matching Build A/B size closely!) using the SAME `--imatrix` and NO `--tensor-type` spine override!
4. **Step 4 - Smoke Generation + Honest Head-to-Head WikiText-2 Perplexity (`llama-perplexity`):**
   - Run `llama-cli -ngl 0 -t 12 -n 48 --temp 0 -p "Explain why hybrid Mamba-2 and attention layers work well in sparse MoE language models:"` on Build A and Build B to verify coherent, non-degenerate English output (capture exact snippets!).
   - Run `llama-perplexity -ngl 0 -t 12 -c 512 --chunks 16 -f [REDACTED_SECRET:unix_home_path]/hf-releases/cache/wikitext2_test.txt` with IDENTICAL flags on Build A, Build B, AND the Uniform Baseline!
   - Record exact file sizes (bytes + GiB), effective bpw, WikiText-2 PPL +- stderr, `Delta PPL` vs uniform baseline, CPU eval `tok/s`, and `sha256sum` for every `.gguf`!
   - Delete `[REDACTED_SECRET:unix_home_path]/hf-releases/cache/nemotron-cascade-3-30b-a3b-bf16.gguf` ONLY AFTER all 3 quants + PPL benchmarks succeed cleanly (to reclaim ~59 GiB disk), keeping the `.imatrix` and staged quants intact.
5. **Step 5 - Write Verified Benchmark Report & Receipt (`0` Em Dashes!):**
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi258_nemotron_cascade3/REPORT_NEMOTRON_CASCADE3_R3080_GGUF_BENCHMARK.md` (full tensor audit, exact commands, file sizes, head-to-head WikiText-2 PPL table vs matched uniform baseline, coherent generation snippets, `SHA256SUMS`, honest verdict `PASS_READY_FOR_SOP13_CARD` or `NEEDS_TUNING`).
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi258_nemotron_cascade3/RECEIPT_NEMOTRON_STAGE2_BENCHMARK.md` (`<=25L`, `0` em dashes: sizes, PPL table, `Delta PPL`, generation check, SHA-256s, verdict).
