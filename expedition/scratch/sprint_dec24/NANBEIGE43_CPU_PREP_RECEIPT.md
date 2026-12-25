# Nanbeige4.3-3B Wave-2 CPU prep

- **CPU prep PASS.** Syntax checks, the synthetic test and benchmark `--dry-run` passed under `-I -B`, `-I -O -B` and `-I -B -W error`. Each script's stdout matched byte-for-byte across modes, with zero errors, warnings or bare assertions.
- **Resources.** Empty CUDA visibility throughout. Zero GPU calls, Lean builds, downloads, cloud credits or checkpoint bytes written to expedition.
- **Official target cache** `1839e48bbb22c1991b1b7ff53122a26d981fc82d` contains config, README and index. Missing `model-00001-of-00002.safetensors` (**4,998,795,368 B**) and `model-00002-of-00002.safetensors` (**3,340,829,360 B**), **8,339,624,728 B** total. The pinned config and model Python files are in the [metadata snapshot](wave2_prep/nanbeige_metadata/Nanbeige4.3-3B/metadata.json).
- **Tokenizer and drafter.** Official target cache lacks tokenizer JSON/config, added tokens and special-token map. A byte-matching release copy of tokenizer JSON plus pinned config rendered the exact 8,160-token prompt on CPU. Official Dflash2 cache contains config only. Its `model.safetensors` (**1,744,899,256 B**) and both official GGUFs are absent. The local SiliNanbeige derivative has **3,730,423,112 B** of weights. `~/models` is absent.
- **Transformers 5.24.0.** Source-hash scoped loader supplies the two removed mask operations and adapts RoPE/return-dict config, v5 tied-weight map, `cache` input/output, GenerationMixin forwarding, legacy tuple conversion and FlashAttention dispatch flag/keyword. Stock StaticCache and the per-module v4 setup are rejected. Dynamic and preallocated append caches preserve 44 logical slots across 22 shared layers. Eager and SDPA paths are available. External FlashAttention execution is unverified. [Shim](wave2_prep/nanbeige43_compat_shim.py)
- **Environment.** Torch 2.15.0 (CUDA 13.2 build), Triton 3.9.0, safetensors 0.8.0 and Accelerate 1.11.0. bitsandbytes, torchao, GPTQ, AWQ, Quanto and FlashAttention are absent. W4A16 uses PyTorch nibble unpack and FP16 GEMM with one transient dense projection. NVML uses the system library.
- **Synthetic DualLoop.** 128 hidden, 2 shared layers × 2 passes, 8Q/2KV. Max cached/full logit error **4.1723251e-7** across three cache paths. Exact module/parameter sharing. Pass drift ratio **0.06930076**. Exact nibble and on-grid round trips, max random-weight reconstruction error **0.03399007** within group bounds. CPU fixture also checks streaming, generation, legacy tuple cache, Q1.15 and power integration. [Test](wave2_prep/test_nanbeige43_shim_cpu.py)
- **Memory estimate.** About **9–10 GiB host peak RSS** even if all **7.77 GiB** of BF16 mappings stay resident, including one **0.95 GiB** FP16 vocab conversion and process overhead. GPU weights **3,665,491,968 B** plus 8K FP16 KV **1,476,395,008 B** give **4.789 GiB** before workspace. **5.5 GiB** GPU peak is a measured gate. [Harness](wave2_prep/run_nanbeige43_rtx3080.py)
- **GPU run pending.** Defaults to 8,160 prefill tokens plus 32 cached decode steps. Reports throughput, PyTorch and NVML peaks, board energy, normalized-pass drift and Q1.15 scalar sticking sensitivity, recall and teardown. Checks zero PyTorch allocation/reservation and less than 50 MiB over the NVML board baseline after worker exit. [NVML API](https://docs.nvidia.com/deploy/nvml-api/latest/api/group__nvmlDeviceQueries.html)

Once Exclusive GPU Slot 1 is released, stage the pinned missing files in the home HF cache and run.

```bash
cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/wave2_prep
CUDA_VISIBLE_DEVICES=0 "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B run_nanbeige43_rtx3080.py --run-gpu --download
```

The GPU invocation writes `NANBEIGE43_RTX3080_VERDICT.json` and `NANBEIGE43_RTX3080_RECEIPT.md` in `wave2_prep`.
