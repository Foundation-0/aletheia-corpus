# EXP-Q121 Stage A1 Report — Track S253 (Qwen3.5-9B flagship scale-up)

**Verdict: `DEFERRED_RAM_GUARD`** (fail-closed, ZERO OOM risk). Single non-Claude
agent `qwen4-max`, 0 subagents, 0 Claude. `host_resource_guard.py` never bypassed;
no GPU/PyTorch model load was attempted because the RAM precondition was not met.

## Model & architecture (live-verified before download)

`Qwen/Qwen3.5-9B` @ **`c202236235762e1c871ad0ccb60c8ee5ba337b9a`** (matches expected).
`model_type=qwen3_5`, `Qwen3_5ForConditionalGeneration`. Hybrid text backbone: 32
layers = 24 Gated-DeltaNet linear-attention + 8 full-attention (`full_attention_interval=4`),
SwiGLU MLP (4096→12288), vocab 248320, untied embeddings. Vision tower (27-layer ViT,
1152d) and 1-layer MTP module **excluded** from the text-only flagship and accounted
for explicitly. `transformers 5.24.0` natively supports `qwen3_5` (verified BEFORE
download); `torch 2.15.0+cu132`. No `fla`/`causal_conv1d`/`flash_attn` → torch fallback
for DeltaNet at live time.

## Phase 1 — COMPLETE

- **Streaming quantizer** `quant_stream_qwen35_9b.py` (sha256 `6d13bd574d61f409…`):
  stdlib-only exact oracle (Block-Hadamard H_64, symmetric midrise RTN, LSB-first
  bit packing, S251 `(P,S)` fold theorem, Fraction byte accounting, zero-overlap
  split purge, paired bootstrap CI, byte-matched mixed-bit allocator, ctypes NVML
  100 Hz monitor) + lazy torch/GPU path (`safe_open` one layer at a time, packed
  uint8 + FP16 G=64 scales, PackedLinear just-in-time dequant for pure-VRAM residency).
- **Tests** `test_quant_stream_qwen35_9b.py` (sha256 `3331c5d647ed7768…`):
  **117 checks PASS** under each of `-I -B`, `-I -O -B`, `-I -B -W error`;
  **0 failures, 0 bare asserts**. Torch CPU parity selftest **15/15 PASS**
  (Hadamard/BH/quant-codes/packed-bytes EXACT parity; dequant fp32-vs-fp64 < 1e-5;
  `(P,S)` FP32 SwiGLU invariance 4.768e-7 < 1e-5).
- **Download** COMPLETE into `$HF_HOME/hub` only (`hf download` exit 0). Tensor data
  19,306,216,416 B; shard files 19,306,310,880 B (= data + 94,464 B of 4 safetensors
  headers). **WEIGHTS=0 inside `expedition/`.**

## Exact byte accounting (pre-flight; live manifest will confirm)

Quantizable text params = **6,912,212,992**. Protected BF16/FP32 (embed + lm_head +
norms + conv1d + A_log/dt_bias + in_proj_a/b) = 4,083,183,616 B = **3.8028 GiB**.
Scale overhead 16/64 = 0.25 bpw.

| Arm | nominal | effective | packed GiB | static GiB | fits KG-1 ≤7.2 |
|---|---|---|---|---|---|
| A_ref4 | 4.0 | 4.25 | 3.4199 | **7.2227** | **NO** |
| A0 | 3.0 | 3.25 | 2.6152 | 6.418 | YES |
| A1 (A0+(P,S)) | 3.0 | 3.25 | 2.6152 | 6.418 | YES (+0.000 bpw) |
| A2 (mixed 4/3/2) | 3.0 | 3.25 | 2.6152 | 6.418 | YES (n4==n2 parity) |

**Finding (A_ref4):** with embed+lm_head protected in BF16 (3.8028 GiB), the 4.0 bpw
anchor needs **7.2227 GiB static — above the 7.2 GiB KG-1 arena**, and far above the
task's 5.5 GiB anchor target. The 5.5 GiB figure is only achievable if embed/lm_head
are FP8/quantized, which contradicts the protection rule. Flagged for PI decision;
**not silently changed**. A0/A1/A2 fit with ~0.78 GiB working headroom.

## Phase 2 — DEFERRED (RAM guard)

`MemAvailable` polled every 20 s: min **9.647**, max **10.528**, final **9.831 GiB** —
never reached the 12.2 GiB precondition. The user `ffmpeg` video job finished during
Phase 1, but the `agy` agent harness holds ~11 GiB RSS persistently (user-owned; not
killed). GPU idle (2 MiB). Per K-06 the run **fails closed**: no dry-smoke, no 4-arm
benchmark, no NVML/PPL/tok·s⁻¹/generation measurements, no checkpoint staged.

- **KG-1** (VRAM ≤7.2 GiB + 0 B teardown): NOT EVALUATED LIVE (pre-flight: A0 fits, A_ref4 exceeds).
- **KG-2** (RAM ≥12 GiB): **FAIL** (9.831 GiB) → drives `DEFERRED_RAM_GUARD`.
- **KG-3** (coherent gens + strong PPL): NOT EVALUATED LIVE.
- **KG-4** (honest paired-NLL deltas A1/A2 vs A0): NOT EVALUATED LIVE.

Live metrics (PPL, tok/s, NVML J/tok, generations, paired-NLL CI) are **NOT MEASURED**
and are not claimed. Staging dir `~/hf-releases/SiliQwen-3.5-9B-stageA/` reserved (empty).

## Next step

When `MemAvailable >= 12.2 GiB`, resolve the A_ref4 KG-1 byte-math finding with the PI,
then run guarded:
`python3 -I-B $HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 1500 -- $HOME/.venvs/aletheia-gpu/bin/python3 -I -B quant_stream_qwen35_9b.py --dry-smoke`
then `--run-live-gpu` (HF_HUB_OFFLINE=1). Energy disclaimer: UNCONTROLLED_LAPTOP_NOT_CLAIMED.
