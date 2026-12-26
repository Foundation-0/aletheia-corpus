# Surgical Frontier-6 (`PRODUCTION_SYSTEM`): Upgrade `Moissanite-Labs/siliquant#151` `SQ4_E8Y` Triton SM90 Kernels & CUDA Event Benchmark

VALUE_GATE_CATEGORY: PRODUCTION_SYSTEM
TANGIBLE_DELIVERABLE: In-place upgrade of Moissanite-Labs/siliquant#151 (feat/sq4-e8y-fused-linear) with bandwidth-saturating split-K decode and tl.dot Tensor-Core prefill Triton kernels for live Hugging Face SQ4_E8Y checkpoints plus CUDA-Event benchmark and relative-ULP tolerance fix.
WHY_FRONTIER_ULTRA: Designing register-efficient algebraic E8Y dequantization fused into Hopper SM90 split-K decode and tl.dot Tensor-Core prefill tiles without breaking packed bit compatibility requires deep GPU microarchitecture, Triton IR, and numerical-stability reasoning.
ANTI_ROTE_CONFIRMATION: Zero textbook certificates, zero rote Lean re-codification, zero duplicate PRs; directly resolves measured live H200 bottlenecks on two published flagship Hugging Face checkpoints.

## LPI-39 Value & Scope Declaration
- **Category:** `PRODUCTION_SYSTEM`
- **Target Repo & Branch (IN-PLACE CONDENSED PR):** `[REDACTED_SECRET:unix_home_path]/Projects/siliquant` on existing open PR branch `feat/sq4-e8y-fused-linear` ([Moissanite-Labs/siliquant#151](https://github.com/Moissanite-Labs/siliquant/pull/151)). Do NOT open a second PR; push clean commits directly to `feat/sq4-e8y-fused-linear`.
- **Tangible Production Impact:** Two live public Hugging Face flagships (`ahrazzle/SiliQwen-3.5-9B-E8Y-PCWSC-4.5bpw` and `ahrazzle/SiliGemma-4-E4B-E8Y-PCWSC-C2-4.5bpw`) already ship the `siliquant#151` `SQ4_E8Y` fused runtime. Live NVIDIA H200 SXM profiling just proved immediate `2.22x` VRAM reduction and `12.7x` faster cold load, while exposing exact, measurable GPU kernel bottlenecks that prevent `SQ4_E8Y` from beating cuBLAS BF16 on Hopper H200.

## Exact Live H200 Findings to Fix & Upgrade
1. **Fix `bench_sq4_e8y.py` Timing & Numerical Tolerance:**
   - Live H200 profiling hit a `2.44 ms` per-call host `torch.cuda.synchronize()` floor in `bench_sq4_e8y.py`. Replace host-sync wall timing with **CUDA Events** (`torch.cuda.Event(enable_timing=True)`), proper warmup, median/p90 latency, effective packed bandwidth (`GB/s`), and effective `TFLOP/s` alongside cuBLAS BF16 and Python-unpack baselines.
   - Live H200 parity checks passed `< 1e-5` on all `b <= 8` shapes (`5.96e-7..8.82e-6`), while `4/28` large-K shapes (`K=10240/12288, b=32/128`) measured `1.335e-5..1.717e-5` (`~1.3e-7` relative error = 1 FP32 ULP under FP fusion), tripping `bench_sq4_e8y.py`'s strict `1e-5` absolute exit threshold (`rc=1`). Replace the brittle absolute-only exit gate with a principled `atol + rtol * |ref|` check (preserving strict `< 1e-5` on unit/small shapes and reporting both max-abs and max-rel error).
2. **Upgrade the Triton `SQ4_E8Y` GPU Kernels for True Hopper SM90 + Ampere/Ada Throughput:**
   - Current H200 CUDA Event measurements:
     - `B=1` fused: `0.1041–0.1248 ms` (`90.75–227.51 GB/s` packed, `125–360x` faster than Python unpack) vs cuBLAS BF16 `0.0109–0.0313 ms` (`2,863–3,496 GB/s`).
     - `B=32` fused: `0.6645–2.1532 ms` vs cuBLAS BF16 `0.0107–0.0308 ms`.
   - Engineer genuinely fast Triton kernels for BOTH regimes while keeping **exact packed-layout compatibility** with the live `SQ4_E8Y` format (zero breaking changes to packed `.safetensors` files!):
     - **Regime A — Bandwidth-Saturating Split-K Decode (`B = 1..8`):** Vectorized 128-bit coalesced packed weight loads, algebraic/register-friendly `E8Y` dequant (eliminating inner-loop warp divergence & redundant LUT/bank conflicts), tuned `SPLIT_K` reduction, and autotuned SM80/SM86/SM89/SM90 configs designed to saturate HBM bandwidth (`3.55x` less weight traffic than BF16 -> target beating or closely rivaling cuBLAS BF16 decode latency!).
     - **Regime B — Fused Tensor-Core `tl.dot` Tiled Prefill (`B >= 16`):** Dequantize `SQ4_E8Y` weight tiles into BF16/FP16 directly inside the K-loop and execute `tl.dot(a_tile, w_tile, acc)` on Tensor Cores (Hopper WGMMA / Ampere-Ada MMA) with software pipelining (`num_stages`), eliminating scalar FMA bottlenecks.
   - Verify generated PTX/SASS/Triton compilation cleanly across target architectures (`sm_80`, `sm_86`, `sm_89`, `sm_90`), and benchmark on the local RTX GPU (keeping VRAM `< 1.5 GiB` and RAM `< 2 GiB`, synthetic single-layer shapes like `4096x4096`, `10240x4096`, `12288x4096`, `B in {1, 4, 8, 16, 32, 128}`). Do NOT load multi-GB full LLM checkpoints on this host (`MemAvailable` is tight).
3. **Preserve C11 AVX-512F/AVX2 Parity & Green CI:**
   - Keep `0`-ULP / tight numerical parity against the exact `SQ4_E8Y` reference oracle on both CPU C11 and GPU Triton paths.
   - Run the full test suite (`pytest` + C11 build/ASan/UBSan tests + Triton parity/benchmark tests) via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (zero `__pycache__` committed, `WEIGHTS=0`, zero `/home/<user>` host paths, zero secrets, natural `apros` prose in commits/docs).
   - Commit cleanly and push directly to `origin feat/sq4-e8y-fused-linear` (`Moissanite-Labs/siliquant#151`).

## Deliverable
- Clean commits pushed to `Moissanite-Labs/siliquant#151` (`feat/sq4-e8y-fused-linear`) with all local tests passing.
- Concise receipt written to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_SILIQUANT_SM90_UPGRADE_DEC12.md` (`<=30` lines): exact commit SHA, kernel architecture (decode split-K + `tl.dot` prefill), local RTX CUDA Event latency/bandwidth before vs after vs cuBLAS BF16, `sm_90` compile/register/PTX check, and parity max-abs/max-rel numbers.
