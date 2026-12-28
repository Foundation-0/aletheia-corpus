You are executing **RTX 3080 Laptop GPU (`SM 86`, 8 GB VRAM) Strike #2**: solving the exact `SOP-25` expectation mismatches uncovered by Strike #1 AND executing two high-impact real-silicon GPU breakthroughs!

### Working Directory & Output
- Create and place all deliverables under:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike2_sm86_fast_lut4_and_triad/`
- Write a crisp executive receipt (`<=55` lines) to:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike2_sm86_fast_lut4_and_triad/GPU_STRIKE2_RECEIPT.md`
- Package clean public files under `deliverable/` with `README.md`, `BENCHMARK.md`, `reproduce.sh`, `SHA256SUMS` (100% verified), ZERO internal IDs (`GPU_STRIKE2`/`LOCAL47`/`LPI-`/`SOP-`/`CS-`/`sprint_dec`/`/home/`/`.html`), ZERO weights (`WEIGHTS=0`), and `0/0` strict `apros` (`verify_apros_gate.py --dupes --strict`)!

### Mandatory Hardware, RAM & NVML Guardrails (`K-06` & `SOP-13`)
- Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (PyTorch + CUDA 13.2 + NVML `pynvml` / `nvidia-smi`). Set `HF_HUB_OFFLINE=1`, `PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`, `OMP_NUM_THREADS=2`, `PYTHONDONTWRITEBYTECODE=1`.
- Wrap EVERY GPU execution inside:
  `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 900 -- <cmd>`
- Keep peak VRAM `<= 5.5 GiB` (abort cleanly if approaching `6.5 GiB`).
- Record real NVML power/energy telemetry (`nvml_avg_power_w`, `energy_j_per_tok` / `energy_mj_per_vec`, `energy_tok_per_j`, `energy_wh_run` + explicit laptop GPU board-power disclaimer excluding host CPU/RAM!).
- Confirm `torch.cuda.memory_allocated() == 0` before exit and `nvidia-smi` memory `< 50 MiB` after exit!

### Prior Context to Build Directly On (READ-ONLY — do NOT mutate!)
1. Strike #1 receipt: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike1_inference_arch_rtx3080/GPU_STRIKE1_RECEIPT.md`
   - Why Strike #1's packed LUT-4 lost to FP16: naive kernel hit only `82–84.5 GB/s` at `B=1` (`0.91x–0.97x` vs FP16) and did NOT reuse dequantized 4-bit weight tiles across batch elements (`B=4` dropped to `0.24x`, `B=16` dropped to `0.06x`!).
   - Also on 40 real cached Qwen/Dory weight tiles, `SphereMap v4 Mixed-4` cut relative weight error from `0.090441` (v3) -> `0.079198` (`-12.4%`) and `W80` beat RVQ on `36/39` tiles!
2. Compiled SM 86 kernel deliverable: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz2_dec27/local47_ultra_cuda_metal_spheremap_v4_kernels/deliverable/` (43 Lean proofs + XOR/coprime bank-conflict-free SM 86 CUDA kernels that previously ran compile-only!).
3. Triad gauge-obstruction Why-Peel: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec27_eve/FLASH_WHYPEEL_SLRN_CLIFFORD_TRIAD.md` (Section 2 & 3c — exact `TRIAD-GAUGE` experiment!).

---

### EXPERIMENT 1 — Live RTX 3080 SM 86 Execution of Bank-Conflict-Free Kernels + True Coalesced Weight-Reuse `SphereMap v4` LUT-4 / `W80` GEMV & Small-Batch GEMM (Goal: BEAT FP16 cuBLAS on Speed AND mJ/vector!)
1. **First, run live RTX 3080 SM 86 hardware parity & timing on the existing SM 86 CUDA kernels from `local47_ultra_cuda_metal_spheremap_v4_kernels/deliverable/`** (copied into a temp dir, NEVER mutating source!). Record exact FP32/FP64 error vs CPU reference, real RTX 3080 latency, achieved GB/s, and real NVML power/energy!
2. **Second, engineer and benchmark a high-throughput SM 86 CUDA C++ kernel (`sm86_spheremap_v4_fast.cu`, compiled via `nvcc -O3 -arch=sm_86 --use_fast_math` where safe / exact FP32 accum) specifically designed to CRUSH the Strike #1 bottleneck:**
   - **Coalesced `uint4` (128-bit) vectorized 4-bit packed weight loads** from global memory (4-bit indices packed into `uint32_t` / `uint4` so memory transactions hit full 128-byte cache lines!).
   - **Warp-parallel dot product + register-cached / shared-memory 16-entry LUT (`__ldg` or `__shared__` broadcast with zero bank conflicts!)** — dequantize each packed 4-bit weight ONCE in registers and multiply-accumulate against **ALL `B` batch vectors simultaneously** (`B = 1, 2, 4, 8, 16`)!
   - Support BOTH **LUT-4 (`SphereMap v4` 16-centroid)** AND **W80 / Signed-4 (`SphereMap v4` W80)** layouts, plus fused scale/norm application!
   - Benchmark across real LLM shapes: `4096×4096`, `4096×11008`, `11008×4096`, `4096×14336`, `14336×4096` at **`B = 1, 2, 4, 8, 16`** against PyTorch FP16 `torch.matmul` (cuBLAS) AND `torch.nn.functional.linear` (warmup 50 iters, timed 200+ CUDA-event iters, verified FP32 reference parity `< 1e-4` max rel error, L2 cache flush control option AND hot-cache comparison!).
   - Record exact **µs, speedup ratio vs FP16, effective GB/s, NVML avg W, and `mJ/vector`**!
   - **Honest Kill Gate:** Report honestly across EVERY `(shape, B)` cell where our kernel BEATS FP16 (`> 1.0x`, target `>= 1.8x–2.5x` at `B=1` and `> 1.0x` at `B=4`!) AND the exact crossover batch size `B*` where cuBLAS Tensor Cores overtake 4-bit memory-bound GEMV!
3. **Third (Real-Weight Layer Output Fidelity):** On real locally cached LLM weight matrices (`HF_HUB_OFFLINE=1` from `$HOME/.cache/huggingface`, never downloading!), measure not just Frobenius weight error (`||W - W_q||_F / ||W||_F`), but **actual activation-weighted output error `||X W^T - X W_q^T||_2 / ||X W^T||_2`** and **cosine similarity / top-1 logit agreement** comparing `SphereMap v4 Mixed-4`, `SphereMap v4 W80`, `SphereMap v4 LUT-4`, `SphereMap v3`, `NF4`, and `RTN-INT4`!

---

### EXPERIMENT 2 — Live RTX 3080 `TRIAD-GAUGE` Falsification & Unification (Cross-Executor Cartridge Exchange + Orthogonal Procrustes vs Shared Canonical `W_0` + `ClockGate` Certified Zero-Flip Stopping!)
Execute the exact `TRIAD-GAUGE` experiment on RTX 3080 across `5` random seeds with real PyTorch CUDA training + NVML telemetry:
1. Build a clean compact recurrent + external associative cartridge (`M8b` / `W_mem` style) architecture on RTX 3080 solving multi-step compositional record routing / hidden-table lookup (`depth = 4, 8`, `K = 32, 64` records, held-out unseen record compositions!).
2. Train two independent executors **A** and **B** (`5` seeds each):
   - **Independent-Gauge Pair `(A_ind, B_ind)`:** initialized independently (or with explicit random orthogonal latent gauges $Q_A, Q_B \in O(d)$), frozen after training.
   - **Shared-Frame Control Pair `(A_W0, B_W0)`:** sharing a fixed canonical orthonormal readout/memory anchor frame $W_0 \in O(d)$ (SpinorFlow style).
3. Populate an external associative cartridge on executor **A** via online probe queries (`<= 32` informative probes), freeze A, and transplant that cartridge into executor **B** across **FOUR explicit arms**:
   - **Arm (i) Raw Swap (`A_ind -> B_ind`, no alignment):** Tests the `O(d)` gauge obstruction!
   - **Arm (ii) Procrustes-Aligned Swap (`A_ind -> B_ind` via exact SVD `Q* = argmax tr(Q^T A^T B)` fit on `N_anchor = 8, 16, 32` shared calibration probes — alignment cost strictly counted!):** Tests whether exact orthogonal Procrustes restores >= 95% joint correctness!
   - **Arm (iii) Shared Canonical `W_0` Swap (`A_W0 -> B_W0`, zero post-hoc alignment probes!):** Tests whether canonical anchor framing achieves zero-shot cross-executor cartridge transfer!
   - **Arm (iv) Unrelated-Shuffle Matched Null:** Random orthogonal rotation control verifying zero leakage!
4. **Certified Stopping Overlay (`ClockGate` vs Raw Hard-Absorption `HALT` vs Uncertified Residual `||Δs||`):**
   - Measure total recurrent steps saved (%) AND **exact answer flip count** across all held-out test queries on RTX 3080!
   - Verify whether margin-bound `ClockGate` achieves **`0` answer flips** at `>= 50%` step savings while uncertified stopping causes non-zero flips!
5. **Hard Kill Gates (Report PASS / FALSIFIED honestly!):**
   - Arm (i) Raw Swap `<= chance + 5pp` -> confirms `O(d)` gauge obstruction!
   - Arm (ii) Procrustes (`N_anchor` counted) & Arm (iii) Shared `W_0` `>= 95%` joint accuracy & `>= 90%` novel cross-cartridge composition -> confirms gauge-aligned cartridge transfer!
   - ClockGate `0` flips at `>= 50%` step savings -> confirms certified stopping transfer!

---

### Verification & Hygiene Before Exit
- Check all `.cu`/`.cpp`/`.hpp` files have ZERO `cpp/int-overflow` hazards (`std::size_t` / `int64_t` for all index multiplications!).
- Check zero bare `assert`s in tests; verify Python scripts pass `-I -B`, `-I -O -B`, and `-I -B -W error`.
- Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <md> --dupes --strict` on every public markdown file (`0/0` required!).
- Verify `sha256sum -c SHA256SUMS` 100% OK and `nvidia-smi` shows `< 50 MiB` VRAM on teardown!
- Write `GPU_STRIKE2_RECEIPT.md` (`<= 55` lines) summarizing every measured GPU number, speedup ratio, NVML energy, `TRIAD-GAUGE` arm accuracy, ClockGate flip count, honest kill-gate verdicts, and manifest SHA-256.
