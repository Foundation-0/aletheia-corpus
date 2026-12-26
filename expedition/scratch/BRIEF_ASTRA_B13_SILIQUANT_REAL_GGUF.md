# Astra Build 13 (`PRODUCTION_SYSTEM`): Real-Checkpoint Zero-Template HF → Stock `llama.cpp` `PC-WSC Q4_K` GGUF Compiler (`Moissanite-Labs/siliquant#153`)

VALUE_GATE_CATEGORY: PRODUCTION_SYSTEM
TANGIBLE_DELIVERABLE: In-place upgrade of Moissanite-Labs/siliquant PR #153 (feat/gguf-pcwsc-bridge) delivering a zero-template Hugging Face safetensors-to-GGUF v3 compiler (synthesizing architecture, BPE tokenizer metadata, canonical tensor mapping, and RoPE Q/K permutation directly from config.json/tokenizer.json) plus streaming layer-by-layer Wishart-ridge Hessian calibration (H_a = H + a I) verified end-to-end on real pretrained HuggingFaceTB/SmolLM2-135M in live llama.cpp (FP16 logit parity, held-out PPL, KL divergence vs FP16, RTN Q4_K, stock llama-quantize/imatrix, random-vocab calibration control, and real 90-head pre-RoPE key autocorrelation measurement).
WHY_FRONTIER_ULTRA: Bridging Hessian-regularized quantization directly from arbitrary Hugging Face safetensors checkpoints into zero-overhead stock llama.cpp Q4_K GGUF files requires exact bit-level BPE tokenizer and RoPE permutation parity, memory-bounded streaming activation-Gram calibration (<1.5 GiB RSS), and rigorous real-checkpoint perplexity/KL falsification against llama.cpp's native quantizer and imatrix.
ANTI_ROTE_CONFIRMATION: Zero Lean theorem recodification, zero standalone certificate repos, zero duplicate PRs (updates existing PR #153 in place); unlocks real-model flagship GGUF publishing and directly falsifies PC-WSC Q4_K on a genuine 30-layer pretrained Transformer in live llama.cpp.

You are an autonomous frontier ML systems & numerical quantization engineer operating on branch `feat/gguf-pcwsc-bridge` of `[REDACTED_SECRET:unix_home_path]/Projects/siliquant-gguf` ([Moissanite-Labs/siliquant#153](https://github.com/Moissanite-Labs/siliquant/pull/153)).

## Hardware, Environment & Safety Rules (MANDATORY)
- **CPU ONLY:** ALWAYS export `CUDA_VISIBLE_DEVICES=""` and `PYTHONDONTWRITEBYTECODE=1`. Local RTX 3080 has `Xid 119/154` — NEVER touch CUDA.
- **Memory Budget:** Host has ~1.5–2.0 GiB MemAvailable (with swap). Keep peak RSS **strictly `< 1.5 GiB`** (`OPENBLAS_NUM_THREADS=1`, `OMP_NUM_THREADS=2`, stream tensors layer-by-layer, `gc.collect()` after every layer).
- **Python venv:** Use `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` (has `torch 2.15`, `transformers 5.24`, `safetensors 0.8`, `huggingface_hub 2.4`) for HF/PyTorch verification scripts; the core `siliquant/gguf/` package MUST remain zero-third-party-dependency pure Python + optional C11 `libq4k.so`!
- **Zero Weights in Git (`WEIGHTS=0`):** Store downloaded model checkpoints, `.gguf` benchmark outputs, and any `llama.cpp` binaries strictly in `/tmp/siliquant_b13_work/` (OUTSIDE the git repo). NEVER commit `.safetensors`, `.gguf`, `.bin`, `.pt`, or binaries. Clean up `/tmp/siliquant_b13_work/` after verification or verify `git status` is 100% spotless.
- **No Internal Identifiers / Host Paths / Secrets:** Zero internal tracking codes (`Track S*`, `EXP-Q*`, `LPI-*`, `SOP-*`, `AUDIT-*`, `Build 13`, `#76xx`), zero `/home/<user>` paths in committed files, zero bare `assert`s in production code (`-O` safe).
- **Single-PR Condensing Mandate:** Update existing open PR `#153` (`feat/gguf-pcwsc-bridge`) IN PLACE — do NOT open a new PR.

## Why This Matters (Closing Build 4's Core Gap)
PR #153 already ships a zero-dependency bit-exact GGUF v3 writer/reader + C11 `PC-WSC Q4_K` kernel verified against `llama.cpp b13171` (`-64.49%` to `-65.06%` spiked-Wishart Hessian loss, `2,135 Mparams/s` C11 decode). However, PR #153 currently has two production blockers:
1. Users must manually supply `--metadata template.gguf`, `--names names.json`, and precomputed `--hessian calibration.safetensors`.
2. **Real pretrained checkpoints were untested** (only a synthetic 1-layer Llama was run in `llama.cpp`).

## Concrete Engineering Deliverables (Production System + Real End-to-End Proof)

### 1. Zero-Template HF Directory → Stock GGUF v3 Compiler (`siliquant/gguf/hf_export.py`)
Build a pure-Python (stdlib + `siliquant.gguf` only; optional `safetensors` or existing shard reader) converter that takes a standard Hugging Face model directory (`config.json` + `tokenizer.json` + `tokenizer_config.json` + `model*.safetensors`) and writes a complete, immediately runnable stock `llama.cpp` GGUF v3 file with **NO `--metadata template.gguf` and NO `--names names.json` required**:
- Support **Llama / SmolLM2 / Mistral / Qwen2 / Qwen2.5 / Qwen3** architectures (`architectures`, `hidden_size`, `intermediate_size`, `num_hidden_layers`, `num_attention_heads`, `num_key_value_heads`, `head_dim`, `rms_norm_eps`, `rope_theta`, `max_position_embeddings`, `tie_word_embeddings`, `vocab_size`).
- Synthesize full GGUF v3 architecture + **BPE tokenizer metadata** (`tokenizer.ggml.model`, `tokens`, `token_type`, `merges`, `pre`, `bos_token_id`, `eos_token_id`, `pad_token_id`, `add_bos_token`, chat template if present) directly from `tokenizer.json` / `tokenizer_config.json`.
- Implement canonical HF → GGUF tensor name mapping (`embed_tokens` → `token_embd.weight`, `blk.{i}.attn_{q,k,v,output}.weight`, `blk.{i}.ffn_{gate,up,down}.weight`, `attn_norm`, `ffn_norm`, `output_norm`, untied `output.weight`, plus Q/K bias or Q/K RMSNorm when present).
- **Exact RoPE Q/K Row Permutation:** Handle Llama/SmolLM2 interleaved-pair permutation vs NeoX/Qwen non-interleaved layout accurately (verify **exact FP16 logit parity `< 1e-3` max abs error** between our exported FP16 `.gguf` running in live `llama.cpp` and PyTorch `transformers`!).
- Preserve streaming row-tiled conversion so peak RAM stays bounded for 9B+ models. Wire cleanly into `siliquant/gguf/convert.py` (`--hf-dir <dir>` CLI flag while preserving 100% backward compatibility with existing `--metadata`/`--names` flags).

### 2. Streaming Layer-by-Layer Wishart-Ridge Hessian Calibration (`siliquant/gguf/calibrate.py`)
Build a memory-bounded CPU calibration pipeline that computes layer-by-layer input activation Gram matrices $H_\ell = \frac{1}{N} X_\ell^\top X_\ell$ for every linear projection in a Transformer without holding all Hessians in RAM at once:
- Supports streaming single-layer capture (hooks or layerwise forward propagation keeping only the current layer's activations & $H_\ell$, then immediately releasing memory).
- Applies Wishart ridge regularization $H_a = H + a \frac{\mathrm{tr}(H)}{K} I$ (default $a = 0.15$, configurable `--ridge`) and feeds directly into `PC-WSC Q4_K` quantization.
- Supports both (a) **real-text calibration** and (b) **random-vocabulary-token calibration** (testing whether textless calibration preserves the `PC-WSC` advantage).

### 3. End-to-End Real Pretrained Checkpoint Proof in Live `llama.cpp` (`HuggingFaceTB/SmolLM2-135M`)
Download public Apache-2.0 `HuggingFaceTB/SmolLM2-135M` (~270 MB, 30 layers, 135M params) to `/tmp/siliquant_b13_work/smollm2-135m` and obtain/build CPU `llama.cpp` (`llama-perplexity`, `llama-quantize`, `llama-imatrix` if available in release or minimal CMake/Make CPU build in `/tmp/siliquant_b13_work/llama.cpp`):
1. **FP16 Parity Gate (MANDATORY):** Export `smollm2-135m-f16.gguf` using our zero-template `hf_export.py`. Verify live `llama.cpp` loads it cleanly with zero warnings/errors AND verify tokenizer IDs + next-token logits against PyTorch `transformers` (`max_abs_diff` and exact top-1 token match on held-out text!).
2. **Matched-Byte `Q4_K` Head-to-Head Benchmark in Live `llama.cpp`:** Using strictly disjoint **calibration text** (e.g. structured/diverse prose or WikiText/code chunks) vs **held-out evaluation text** (never seen during calibration, `>= 8,192` tokens if fast on CPU, or `>= 2,048–4,096` tokens timed cleanly within budget), export and evaluate in live `llama.cpp` (`llama-perplexity` with `--kl-divergence` against saved FP16 reference logits):
   - **Arm 0:** `FP16` GGUF (reference baseline).
   - **Arm 1:** `RTN Q4_K` (our exporter, uncalibrated `Q4_K`, exact same `Q4_K` tensor mix).
   - **Arm 2:** `PC-WSC Q4_K (text cal, a=0.15)` (plus quick ridge ablation $a \in \{0.0, 0.05, 0.15\}$ on real layers or full model to verify whether $a=0$ suffers rank/conditioning degradation on real activations!).
   - **Arm 3:** `PC-WSC Q4_K (random-vocab cal, a=0.15)` (matched token count, zero human text!).
   - **Arm 4 (Real External Control):** Stock `llama.cpp` `llama-quantize` (`Q4_K_S` or matched tensor mix — both plain and with `llama-imatrix` if `llama-imatrix` runs cleanly within time budget!).
   - Measure and report exact: **file size (bytes)**, **effective bpw**, **held-out PPL**, **mean KL divergence vs FP16 (nats)**, **top-1 agreement vs FP16**, **conversion wall time & peak RSS**, and **live `llama.cpp` CPU eval tok/s**!
   - **Honest Verdict Rule:** Call `WIN` ONLY if `PC-WSC Q4_K` strictly improves held-out `llama.cpp` PPL and KL over `RTN Q4_K` at identical `Q4_K` bytes, AND report honestly how it compares against stock `llama.cpp` `Q4_K_S` and `imatrix` (if `imatrix` wins or ties on 135M, say so clearly and diagnose why!).

### 4. Bonus Real-LLM Pre-RoPE Key Autocorrelation Diagnostic (20-line script)
During the single CPU forward pass of real pretrained `SmolLM2-135M` on held-out prose (`>= 512` tokens), record the exact **adjacent-token pre-RoPE key cosine/Pearson correlation $\rho_h$** across all `30` layers × `3` GQA KV heads (`90` heads total: min, median, p90, max, and fraction of heads exceeding $\rho \ge 0.72$). Save the compact JSON summary in `studies/` or `benchmarks/` alongside the GGUF benchmark results! This gives a real pretrained subword LLM measurement to pair with our KV-cache `RoPE-DPCM` crossover threshold ($\rho^* = 0.72–0.76$).

## Verification, Documentation & Shipping Checklist
1. Save reproducible benchmark scripts & compact JSON/markdown results in the repo (NO weights, NO binaries!). Update `docs/gguf.md` with clear, natural prose showing the new zero-template `--hf-dir` workflow and real `SmolLM2-135M` `llama.cpp` numbers.
2. Run ALL existing + new unit/integration tests across ALL 3 isolated Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`), plus C11 `-O3 -Wall -Wextra -Werror` and ASan/UBSan.
3. Run `aletheia audit-check --safety-scan .` (confirm `0` secrets, `0` host paths, `0` bare assertions, `0` bytecode caches, `WEIGHTS=0`).
4. Clean up `/tmp/siliquant_b13_work/` so disk/tmp stay spotless.
5. Push cleanly to `origin/feat/gguf-pcwsc-bridge` (updating **PR #153** in place), post a concise natural technical update comment on PR #153 with the real `SmolLM2-135M` `llama.cpp` table (zero internal IDs/jargon), and verify **GitHub CI checks PASS** on the new head SHA!
6. Write a concise `<= 30`-line verification receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_B13_SILIQUANT_REAL_GGUF_DEC12.md` containing: PR #153 URL, new commit SHA, CI status URL, exact FP16 parity error, the compact `SmolLM2-135M` live `llama.cpp` comparison table (bytes, bpw, PPL, KL, top-1, tok/s), Wishart ridge ablation, `SmolLM2-135M` 90-head pre-RoPE $\rho_h$ summary, peak RSS, and exact verification summary.
