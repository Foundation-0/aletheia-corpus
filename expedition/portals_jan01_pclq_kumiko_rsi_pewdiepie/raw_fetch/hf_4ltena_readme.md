---
license: apache-2.0
base_model: meta-models/Muse-Glimmer-1.5-30B
pipeline_tag: text-generation
tags:
  - quantization
  - pclq
  - lattice-quantization
  - polar-codes
  - muse-glimmer
  - kumiko-runtime
  - multi-bitrate
  - 4bit
---

# Muse-Glimmer-1.5-30B — PCLQ (4.00 bpw, N=16,384)

Polar-Coded Lattice Quantization (**PCLQ**, $N = 16{,}384$, 0-ANS / 0-Mul dual-stream canonical prefix) checkpoints of [`meta-models/Muse-Glimmer-1.5-30B`](https://huggingface.co/meta-models/Muse-Glimmer-1.5-30B), distributed by bitrate via Git revisions (branches) in this repository. The default `main` branch hosts **`4.00 bpw` ($L = 16$)**.

- **Preprint (PCLQ v1.0):** [Altena-Works/research — `pclq/`](https://github.com/Altena-Works/research/tree/main/pclq) ([EN PDF](https://github.com/Altena-Works/research/blob/main/pclq/preprint/PCLQ_Polar_Coded_Lattice_Quantization_en.pdf) · [JA PDF](https://github.com/Altena-Works/research/blob/main/pclq/preprint/PCLQ_Polar_Coded_Lattice_Quantization_ja.pdf) · [Lean 4 Proofs](https://github.com/Altena-Works/research/blob/main/pclq/lean/DualPsZeroAnsInvariants.lean))
- **Inference Runtime (`krt` v5):** [Altena-Works/kumiko-runtime](https://github.com/Altena-Works/kumiko-runtime)
- **Base Model:** [meta-models/Muse-Glimmer-1.5-30B](https://huggingface.co/meta-models/Muse-Glimmer-1.5-30B) (Apache-2.0)

## Available Bitrates (Revisions)

All canonical PCLQ $N = 16{,}384$ operating points match the `DP160001` lookup tables bundled in [`Altena-Works/kumiko-runtime/tables/`](https://github.com/Altena-Works/kumiko-runtime/tree/main/tables). Each bitrate is published on its own branch (`--revision`); decoder sizes cover all 52 quantized layers (`25,163,726,848` parameters, zero padding).

| Revision | Bitrate | Stream Codec ($p_s = 0 / 1$) | Canonical LUT (`DP160001`) | Decoder Size (52L) | Status |
| :--- | :---: | :--- | :--- | :---: | :---: |
| `1.50bpw` | `1.50 bpw` | `RLE24+12` | `pclq_n16k_1p50b.bin` (`222.6 KiB`) | `~4.4 GB` | Planned |
| `2.00bpw` | `2.00 bpw` | `RLE12+G4` | `pclq_n16k_2p00b.bin` (`366.6 KiB`) | `5.874 GB` | **Available** |
| `3.00bpw` | `3.00 bpw` | `G3+G3` | `pclq_n16k_3p00b.bin` (`559.6 KiB`) | `~8.8 GB` | Planned |
| **`main` (`4.00bpw`)** | **`4.00 bpw`** (`4.00514` actual) | `G2+G2` | `pclq_n16k_4p00b.bin` (`375.6 KiB`) | **`11.733 GB`** | **Available** |
| `5.00bpw` | `5.00 bpw` | `G2+G2 (b0)` | `pclq_n16k_5p00b.bin` (`879.6 KiB`) | `14.662 GB` | **Available** |
| `6.00bpw` | `6.00 bpw` | `G2+G2 (b1)` | `pclq_n16k_6p00b.bin` (`879.6 KiB`) | `17.592 GB` | **Available** |
| `8.00bpw` | `8.00 bpw` | `G2+G2 (b3)` | `pclq_n16k_8p00b.bin` (`879.6 KiB`) | `~23.4 GB` | Planned |

### Downloading a Specific Revision

```bash
# Default branch (main = 4.00 bpw, L=16)
hf download 4ltena/Muse-Glimmer-1.5-30B-PCLQ --local-dir ./Muse-Glimmer-1.5-30B-PCLQ-4p0b

# 2.00 bpw revision (pure-uniform 2.005 bpw, L=16)
hf download 4ltena/Muse-Glimmer-1.5-30B-PCLQ --revision 2.00bpw --local-dir ./Muse-Glimmer-1.5-30B-PCLQ-2p0b

# 5.00 bpw revision (pure-uniform 5.005 bpw, L=16)
hf download 4ltena/Muse-Glimmer-1.5-30B-PCLQ --revision 5.00bpw --local-dir ./Muse-Glimmer-1.5-30B-PCLQ-5p0b

# 6.00 bpw revision (pure-uniform 6.005 bpw, L=16)
hf download 4ltena/Muse-Glimmer-1.5-30B-PCLQ --revision 6.00bpw --local-dir ./Muse-Glimmer-1.5-30B-PCLQ-6p0b
```

## Model Summary (`main` — 4.00 bpw, $L = 16$)

| Property | Value |
| :--- | :--- |
| Base Model | `meta-models/Muse-Glimmer-1.5-30B` (Apache-2.0) |
| Format | `pclq_n16k_prefix_v1` (`PCLQ (Polar-Coded Lattice Quantization, N=16384 0-ANS Dual-Stream ps-Split Canonical Prefix)`) |
| Target / Actual Bitrate | `4.00 bpw` / **`4.00514 bpw`** (pure uniform across all 52 layers) |
| List Size ($L$) / Block Length ($N$) | `L = 16`, `N = 16384` |
| Quantized Decoder Size | **`11.733 GB`** (`25,163,726,848` params across 52 layers) |
| Bit-Exact Pack/Unpack Verification | `max_bit_diff = 0.0`, `overflows = 0` |
| PTQ Quantization Time (1× RTX 5070 Ti 16 GB) | **`0.614 h`** (`42.31 s/layer`, peak VRAM `9.98 GB`) |

## Full-Vocabulary Evaluation (`main` — `eval_96`, $V = 202{,}048$, 49,056 target tokens)

| Variant | LM Head | Forward KLD (95% CI) | dNLL | Top-1 Agree | Fresh3 KLD | OOD3 KLD |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| **Pure PTQ (`L=16`)** | BF16 | **`0.017491`** `[0.011573, 0.023408]` | `+0.005273` | `96.01%` | `0.013089` | `0.021893` |
| **Pure PTQ (`L=16`)** | INT8 | `0.017537` `[0.011619, 0.023454]` | `+0.005342` | `95.98%` | `0.013139` | `0.021934` |
| **+ Option-A Overlay (`polish_overlay.pt`, 18.47 MB, `pkt` frozen)** | BF16 | **`0.017603`** `[0.011726, 0.023481]` | `+0.002181` | **`96.02%`** | `0.013112` | `0.022094` |
| + Option-A Overlay (`polish_overlay.pt`) | INT8 | `0.017654` `[0.011773, 0.023535]` | `+0.002182` | `95.95%` | `0.013165` | `0.022142` |

<sub><code>eval_96</code> evaluates 96 held-out sequences across 6 domains (16 sequences/domain): <code>Fresh3</code> = Japanese instruction (<code>dolly_ja</code>), long-context (<code>lb2</code>), science QA (<code>sciq</code>); <code>OOD3</code> = code, Japanese, and math.</sub>

## Single-GPU Inference Performance (`krt` v4, 4.00 bpw)

Measured with [`Altena-Works/kumiko-runtime`](https://github.com/Altena-Works/kumiko-runtime) (`krt` v4, default zero-loss `MODE_D_NP4P1`) on a single **RTX 5070 Ti (`sm_120`, 16 GB VRAM)** using `FP8` Paged KV (`max_seq = 24,576`) and `Q4_0` LM-Head (`14.19 GB` allocated / `14.41 GB` reserved):

| Workload | `krt` v4 (`MODE_D_NP4P1`) | Notes |
| :--- | :---: | :--- |
| **Pure `M=1` Decode `@ctx=128`** | **`16.11 tok/s`** (`62.08 ms/tok`) | CUDA Graph, 0.000000 dB archive parity |
| **Pure `M=1` Decode `@ctx=12,288`** | **`15.17 tok/s`** (`65.90 ms/tok`) | `+3.82 ms/tok` KV attention overhead at 12K |
| **Speculative Decode (`--speculative auto`)** | **`61.40 tok/s`** | Code refactor (192 tok, 100% exact greedy, `3.83×` vs `M=1`) |
| **Prefill Tail `M=20`** | **`112.08 tok/s`** (`178.44 ms`) | `R3 (M64)` tail bypass |
| **Prefill `M=512` / `M=1,024` / `M=2,048`** | **`1,646` / `1,898` / `1,739 tok/s`** | 4-stage XOR-swizzled `ldmatrix` IGEMM |
| **Prefill `M=12,288`** | **`1,321 tok/s`** (`9.30 s`) | `prefill_chunk = 1024`, Full $O(T)$ `FP8` Paged KV |

## Repository Contents (`main` — 4.00 bpw)

- `layers/L00.pt` – `layers/L51.pt`: Bit-exact PCLQ $N=16{,}384$ quantized decoder layers (`11.733 GB` total).
- `pclq_n16k_4p00b.bin`: Canonical PCLQ $N=16{,}384$ 4.00 bpw lookup table (`DP160001`, 375.6 KiB) for self-contained decoding.
- `final_norm.pt`, `pclq_manifest.json`: Final RMSNorm weights and full quantization/evaluation manifest.
- `polish_overlay.pt`: Optional `18.47 MB` Option-A continuous scale/norm overlay (`pkt` bitstreams untouched).
- `config.json`, `tokenizer.json`, `tokenizer_config.json`, `chat_template.jinja`, `generation_config.json`, `processor_config.json`.
- `LICENSE`, `USAGE_POLICY.md`: Upstream Apache-2.0 license and usage policy from `meta-models/Muse-Glimmer-1.5-30B`.

## Inference with Kumiko Runtime (`krt` v5)

```bash
git clone https://github.com/Altena-Works/kumiko-runtime.git
cd kumiko-runtime && pip install -e .
# Build native libraries: scripts/build_windows.bat (Windows) or bash scripts/build_linux.sh (Linux)
krt-serve \
  --model-dir /path/to/Muse-Glimmer-1.5-30B-PCLQ-4p0b \
  --base-dir  /path/to/Muse-Glimmer-1.5-30B \
  --kv-dtype fp8 \
  --lm-head-dtype q4 \
  --weight-mode auto \
  --speculative auto
```

> **Why `--base-dir` is required:** To avoid duplicating unmodified unquantized weights across every bitrate revision, this repository stores only the 52 PCLQ-quantized decoder layers (`layers/L00.pt`–`L51.pt`), `final_norm.pt`, lookup table, and tokenizer/config files. At startup, `krt-serve` loads `embed_tokens` and `lm_head` from the upstream `meta-models/Muse-Glimmer-1.5-30B` directory specified by `--base-dir` (quantizing `lm_head` on-the-fly to `Q4_0` at `0.68 GiB` and placing `embed_tokens` in pinned host RAM on 16 GB GPUs).

## Paper & Citation

- **Preprint (v1.0):** *Polar-Coded Lattice Quantization (PCLQ): Sub-0.15 dB Shannon-Limit Weight Compression Without Entropy State Machines in Under One GPU-Hour* — [`Altena-Works/research/tree/main/pclq`](https://github.com/Altena-Works/research/tree/main/pclq) ([EN PDF](https://github.com/Altena-Works/research/blob/main/pclq/preprint/PCLQ_Polar_Coded_Lattice_Quantization_en.pdf), [JA PDF](https://github.com/Altena-Works/research/blob/main/pclq/preprint/PCLQ_Polar_Coded_Lattice_Quantization_ja.pdf), 7 Lean 4.36.0 theorems).
- **Runtime:** Kumiko Runtime (`krt` v5) — [`Altena-Works/kumiko-runtime`](https://github.com/Altena-Works/kumiko-runtime) (27 Lean 4.36.0 theorems).

```bibtex
@misc{altenaworks2026pclq,
  title        = {Polar-Coded Lattice Quantization (PCLQ): Sub-0.15 dB Shannon-Limit Weight Compression Without Entropy State Machines in Under One GPU-Hour},
  author       = {{Altena Works}},
  year         = {2026},
  month        = dec,
  howpublished = {\url{https://github.com/Altena-Works/research/tree/main/pclq}}
}
```

## License

Derived from `meta-models/Muse-Glimmer-1.5-30B` under the **Apache 2.0** license. See `LICENSE` and `USAGE_POLICY.md`.
