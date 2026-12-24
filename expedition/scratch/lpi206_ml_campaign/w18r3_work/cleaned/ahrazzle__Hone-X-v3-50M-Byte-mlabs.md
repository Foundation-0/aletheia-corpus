---
license: apache-2.0
language:
- en
library_name: safetensors
pipeline_tag: text-generation
tags:
- byte-level
- zero-attention
- constant-state
- integer-forward
- quantization
- compact-architecture
- research
---

# Hone-X v3 50M (Zero-Attention Byte-Level, 56-Byte Constant State, 2.06 bpw Packed)

## In plain words

Hone-X v3 50M is a small language model that reads raw text bytes and predicts the next byte, with no attention layers at all and a fixed 56-byte working state per stream no matter how long the input is. It is a from-scratch architecture trained on an integer forward grid, and its packed inference binary is 12.31 MiB (2.0635 bits per weight), built from four-level hidden projections, ternary refinement matrices and int8 readout weights. It is for research on constant-state, integer-forward language models and streaming inference, not for chat or instruction following. It runs on NVIDIA H200 through the bundled pure-Python runtime, either the packed streaming binary or the exact FP32 master checkpoint, and eager CUDA is the reliable path since torch.compile currently fails on its routing code. The honest trade-off: at matched storage it beats a 2-bit attention baseline by 0.1592 bits per byte (1.8439 vs 2.0032 BPB) and uses 18.6% less training energy, but when 2x to 15x more memory is available, a normal attention model at INT4 (1.7193 BPB) or BF16 (1.7129 BPB) is more accurate.

| Quick read | Result |
| :--- | :--- |
| Parameters | 50,050,560 |
| Inference storage | 12.31 MiB packed (2.0635 bits per weight) |
| Per-stream state | 56 bytes (28 int16 addresses), constant with context |
| Quality, WikiText-103 | 1.8439 bits per byte |
| Quality vs matched storage | 2.0032 bits per byte for 2-bit attention (+0.1592 worse) |
| Quality with more memory | 1.7193 bits per byte at INT4, 1.7129 at BF16 |
| Training speed on H200 | 397,184 bytes/s |
| Training energy | 10.758 Wh (18.6% less than the attention baseline) |
| Licence | Apache 2.0 |

### What is new here, in simple terms

- **Zero-attention constant state:** instead of keeping a growing key-value cache that stores every past token, the model keeps a fixed 56-byte summary and updates it as each byte arrives. It is like reading a book through a fixed-size notebook rather than keeping every page open.
- **Integer forward grid:** all computation runs on integer arithmetic rather than floating point, which makes the result exact and repeatable and suits the packed low-bit weights.
- **Four-level hidden projections with ternary refinement:** each hidden layer is stored at several levels of detail, with a coarse ternary (three-value) correction on top of the base level, so most of the accuracy comes from a few bits.
- **int8 readout weights:** the final output layer is stored as 8-bit integers, the cheapest part of the pipeline that still needs full resolution.
- **Packed streaming binary:** the whole model, 12.31 MiB, is one file that the runtime loads and streams byte by byte, so inference memory does not grow with the input.

`Hone-X-v3-50M-Byte-mlabs` is a `50,050,560`-parameter from-scratch raw-byte language model trained natively on an integer forward grid with zero attention layers and a strictly constant **`56`-byte per-stream inference state** (`28` `int16` slot addresses, independent of context length).

Its complete packed inference binary (`hone-x-v3-50m.bin`) occupies **`12,910,096` bytes (`12.31 MiB`, `2.0635` bits per weight)** using four-level hidden projections, ternary refinement matrices, and `int8` readout weights, alongside the exact `FP32` master checkpoint (`model.safetensors`, bound to `config.json` via `config_sha256` metadata) and standalone pure-Python streaming runtime (`honex/`).

## Paired 50M Benchmark on NVIDIA H200

Both `Hone-X v3 50M` (`50,050,560` parameters) and a matched-parameter `RoPE` causal attention baseline (`50,052,864` parameters, `d=768`, `depth=10`, `heads=12`) were trained from scratch on identical disjoint raw UTF-8 byte streams from WikiText-103 (`33,554,432` training bytes, `1,144,248` validation bytes; SHA-256 verified disjoint splits) for `2,000` steps (`context=1024`, `batch=8`, `accum=2`, `16,384` bytes/step = `32,768,000` bytes seen, `seed=17`, `bf16` autocast, hardware NVML energy metering) on NVIDIA H200 SXM (`BENCHMARK_RECEIPT.json`):

| Model (`50M` Matched Parameters, `1,143,808` Held-Out Valid Bytes) | Inference Storage | Per-Stream State | H200 Training Speed | H200 Training Energy | Held-Out Valid BPB ($\downarrow$) |
|---|---:|---:|---:|---:|---:|
| **Hone-X v3 50M (`hone-x-v3-50m.bin`, native integer-forward)** | **`12.31 MiB`** (`2.0635 bpw`) | **`56 bytes` (`O(1)`)** | **`397,184 B/s`** | **`10.758 Wh`** (`844.9 B/J`) | **`1.8439 BPB`** |
| RoPE 50M INT2 (storage-matched 4-level per-row PTQ) | `12.5 MiB` | `O(L)` KV cache | `389,088 B/s` | `13.213 Wh` (`686.2 B/J`) | `2.0032 BPB` (`+0.1592` worse) |
| RoPE 50M INT4 (`2.03x` larger storage) | `25.0 MiB` | `O(L)` KV cache | `389,088 B/s` | `13.213 Wh` | `1.7193 BPB` |
| RoPE 50M FP32 / BF16 (`15.5x` / `7.75x` larger storage) | `191 MiB` / `100.1 MiB` | `O(L)` KV cache | `389,088 B/s` | `13.213 Wh` | `1.7129 BPB` |

Two complementary findings govern deployment:

1. **Matched `~12.3 MiB` (`~2.06 bpw`) storage win + energy savings:** At matched `~12.3–12.5 MiB` deployment size, native integer-forward `Hone-X v3 50M` beats storage-matched 2-bit `RoPE 50M` by **`-0.1592 BPB`** (`1.8439` vs `2.0032`), eliminates the `O(L)` KV cache completely (`56` bytes per stream at any context length), and consumes **`18.6%` less H200 training energy** (`10.758 Wh` vs `13.213 Wh`, `+23.1%` bytes/Joule).
2. **Honest dense-storage gap:** When `2x–15x` larger storage and an `O(L)` KV cache are available, `RoPE 50M` in `INT4` (`1.7193 BPB`, `25 MiB`) or `BF16` (`1.7129 BPB`, `100 MiB`) achieves lower WikiText-103 perplexity than `12.31 MiB` `Hone-X v3 50M`.

## Telemetry (Provisional Datacenter NVML)

`energy_power_status`: `UNCONTROLLED_DATACENTER_PROVISIONAL_TELEMETRY`

Hardware energy counters were read directly via NVML (`nvmlDeviceGetTotalEnergyConsumption` by CUDA GPU UUID) at synchronized step boundaries during training on NVIDIA H200 SXM (`hone_50m_train.jsonl`, `rope_50m_train.jsonl`):

| Run (`32,768,000` Bytes Seen, Eager BF16 CUDA) | Final Interval Throughput | Final Interval Avg Power | Final Interval Energy / Byte | Cumulative Training Energy |
|---|---:|---:|---:|---:|
| **Hone-X v3 50M** | `397,184 B/s` | `470.086 W` | `0.001184 J/byte` (`844.9 B/J`) | `10.757996 Wh` |
| **RoPE 50M** | `389,088 B/s` | `566.982 W` | `0.001457 J/byte` (`686.2 B/J`) | `13.213104 Wh` |

> Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits).

## Quickstart

Download the complete repository and run either the packed `12.31 MiB` streaming binary (`hone-x-v3-50m.bin`) or the exact FP32 master checkpoint (`model.safetensors`):

```python
import sys
import torch
from huggingface_hub import snapshot_download

repo_dir = snapshot_download("ahrazzle/Hone-X-v3-50M-Byte-mlabs")
sys.path.insert(0, repo_dir)
from honex.export import load_pretrained
from honex.stream import Stream

model, cfg = load_pretrained(repo_dir, device="cuda")
decoder = Stream(model)
state = decoder.initial_state(batch=1)  # 56 bytes (28 x int16) independent of length
with torch.inference_mode():
    for b in torch.tensor(list(b"The history of modern physics began with"), device="cuda").split(1):
        logits, state = decoder(b, state)
    next_byte = logits.argmax(-1).item()
print("Next byte:", bytes([next_byte]))
```

Or generate directly from the `12.31 MiB` packed checkpoint via CLI:

```bash
printf 'The history of modern physics began with' | \
  PYTHONPATH=. python3 -m honex.generate hone-x-v3-50m.bin --device cuda --tokens 160 --temperature 0.7 --seed 17
```

## Scope, Hardware Compatibility & Limitations

- **Token budget:** Trained for `32.77M` raw UTF-8 bytes (~`8M` BPE-equivalent tokens) on WikiText-103 as a controlled `50M`-parameter architecture scaling milestone; not intended for instruction following or chat.
- **`torch.compile` compatibility note:** On PyTorch `2.11` and `2.15`, `torch._inductor` raises a SymPy `Max` comparability error when compiling `honex.routing.addresses` (`clamp_min(-1)`). Eager CUDA execution (`--bf16 --nvml`, no `--compile`) runs cleanly at `~397k` bytes/s on H200.
- **Source repository:** Architecture and C11 AVX-512F/VNNI kernels are developed in [`Moissanite-Labs/hone`](https://github.com/Moissanite-Labs/hone).

## Verification Artifacts

- `model.safetensors` & `config.json`: exact FP32 master state bound by `config_sha256`
- `hone-x-v3-50m.bin`: `12,910,096`-byte (`12.31 MiB`, `2.0635 bpw`) packed streaming checkpoint
- `BENCHMARK_RECEIPT.json`, `hone_50m_train.jsonl`, `rope_50m_train.jsonl`: full paired training logs, storage-matched PTQ eval, and NVML telemetry
- `SHA256SUMS`: SHA-256 digests covering every file in the release

## License

Apache License 2.0 (`LICENSE`). Original architecture and weights trained from scratch on public WikiText-103 text.
