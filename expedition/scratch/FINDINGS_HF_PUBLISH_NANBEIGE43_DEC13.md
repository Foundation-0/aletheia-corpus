# HF Release Receipt — `ahrazzle/Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-4bit` (`2026-12-13`)

- **Public Hugging Face URL:** https://huggingface.co/ahrazzle/Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-4bit (commit `71b4ecaa68c575f3c743703535d219310cadf8ef`, `private=False`, HTTP 200, `config=True`, `trackDownloads=True`, added to `ahrazzle/best-in-class-standard-stack-6b060e6988afd65942cd7768`)
- **Upstream Base & License:** `Nanbeige/Nanbeige4.3-3B` (`apache-2.0` inherited cleanly; bundled `LICENSE` + `NOTICE_UPSTREAM_LICENSE.txt`; verified attributions to `arXiv:2610.11226` DRQ & `arXiv:2612.14712` DMO)
- **Format & Genuine Packed Footprint (`dualloop-sym-int4-v1`):**
  - `model.safetensors`: **`3,665,532,632` B (`3.6655 GB` decimal / `3.4138 GiB`)** vs `8.34 GB` BF16 (**`2.275x`** compression; `0.32 GiB` smaller than upstream QAT mixed INT4/INT8 `3.73 GiB`), SHA-256 `1e374e3d1b4cdb92e6fd26dfab5f95429472880426b9624a3c133fdfb809003e`
  - `154/154` decoder linears packed (`uint8` offset-binary nibbles + `float16` `g=128` scales = `4.125 bpw`, `1.6236 GB`; `max_pack_dequant_abs_err=0.001953`); untied BF16 `embed_tokens`+`lm_head`+norms (`2.0419 GB`)
  - Resident CUDA VRAM on L4: **`3.442 GiB`** (`3.686 GiB` peak decode) vs **`7.832 GiB`** BF16 (**`2.275x`** VRAM reduction)
- **Cold Round-Trip Verification (Fresh Isolated Subprocess on NVIDIA L4, `PyTorch 2.6.0+cu124`, `transformers 4.51.1`; CPU unit test also verified on `transformers 5.24.0`):**
  - Cold load: `4.14 s` via standard `AutoModelForCausalLM.from_pretrained(..., torch_dtype=torch.bfloat16, trust_remote_code=True)`; `load_and_infer.py` standalone smoke test `PASS` (`rc=0`, `2^12 - 1000 -> 3096`)
  - Held-out WikiText-2 val (`32x512`, `16,352` pred toks, disjoint SHA `d05ef39ba38c...`): **`31.8153` PPL** vs **`31.7334` BF16** (`+0.0819` / `+0.258%`; RTN `35.2420`, Pass-1-only `33.0871`), **KLD `0.193105`**, **Top-1 match `81.81%`**
  - 16-prompt exact suite (`enable_thinking=False`): **`9/16` (`56.25%`)** identical to BF16 (`9/16`) on both Triton (`9/16`) and PyTorch (`9/16`); `l0_q_proj` `M=1` rel diff `0.00365`
  - Decode throughput (`3x128=384` toks, L4): **Triton W4A16 GEMV `13.64 tok/s`** (`11.66x` over PyTorch `1.17 tok/s`, `83.0%` of BF16 `16.44 tok/s`)
  - DRQ build: `154/154` matrices improved (`-2.74%` mean cal MSE, `-14.93%` mean Rayleigh $\lambda_{\max}$, `2,219,504` row updates)
- **Real `10 Hz` NVML Telemetry (NVIDIA L4 `driver 620.73.04`, `unknown_bits=0x0`, board-level GPU scope, non-consistency disclaimer in `README.md` & `evaluation_receipt.json`):**
  - Packed 4-bit Triton decode (`384` tok): `nvml_avg_power_w=62.02 W` (peak `71.36 W`), `energy_j_per_tok=4.541 J/tok`, `energy_tok_per_j=0.2202 tok/J`, `energy_wh_run=0.4844 Wh`, `71.2/72.0 C`, `throttle_mask=0x4`
  - BF16 decode (`384` tok): `71.76 W` avg, `4.361 J/tok`, `0.2293 tok/J`, `0.4651 Wh`, `48.0/51.0 C`; full quant+pack build: `50.74 W` avg, `6.5178 Wh` (`462.4 s`)
- **Cloud Spend (`l4x1` `$0.80/hr`):** Job `v1` `39s` (`$0.009`) + `v2` `544s` (`$0.121`) + `v3` (`6b1e960ecc12545d6566a3fc`) `1,025s` (`$0.228`) = **`$0.36` total** (`< $2.00` budget)
- **SOP-13 / SOP-24 Audit Gates:** Official `publish_hf_artifact.sh` dry-run `PASS` (`GATE_ROOT_CONFIG`, `GATE_LICENSE`, `GATE_README_FETCH`, `GATE_NO_PYCACHE`, `GATE_LEAK_SCAN`, `GATE_INTERNAL_IDS`, `GATE_SHA256SUMS`); `15/15` remote Hub files verified bit-exact against `SHA256SUMS`; `0` internal IDs/host paths/secrets/vendor names; `apros` model card verified; `WEIGHTS=0` in `expedition/`.
