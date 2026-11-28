# Brief: Track S186 (`EXP-Q86-V2` — `Silqing V2`: `P231 + P233` Breakthrough Fusion)

**Role:** Bare-Metal CUDA `sm_86` + `i9 AVX-512` V2 Architecture & Kernel Probe (`$HOME/.gemini/config/plugins/aletheia-research/profiles/probe.md`, Invariants 1–9).
**Model:** `gemini-4-hydrogen-xhigh` ONLY (HARD `NO-CLAUDE-ON-RL-OR-INFERENCE` rule).
**Workspace:** Create clean sibling directory `$HOME/Projects/expedition/track-s186-silqing-v2/` (keep `$HOME/Projects/expedition/track-s185-silqing-formb-native/` and `$HOME/Projects/expedition/track-s185b-silqing-formb-s2/` strictly immutable!).
**Weights Isolation:** Read `$HOME/hf-releases/staging-silqing-1.0/inkling2_formb.slqi` read-only (`0.0 s` reuse; NEVER overwrite `staging-silqing-1.0/` — if V2 adds any packed `.slqi` or sidecar updates, write strictly to `$HOME/hf-releases/staging-silqing-2.0/`! Keep `WEIGHTS=0`, `ELF=0`, `PYCACHE=0` inside `$HOME/Projects/expedition/`).

## 1. Verified `Silqing V1` Baseline (`Track S185b` to Strictly Beat)
- **`KG-SQB1` ALREADY PASS:** `B=1` `max_logit_err = 8.58e-6` (`1/1` top-1), `B=16` `5.74e-4` (`16/16` top-1), `P223c = 0.0`, `VRAM = 6.181 GiB`, `dyn_1k = 0`, `0` SECDED, `3/3` SEC/DED, `1/1` IRIS, `0`-ULP, `<= 48` regs, `0` spill/stack/`LDL`/`STL`.
- **Cache/Recall:** `hyst2_hit_rate = 94.79%`, `hyst2_chatter_cut = 95.20%`, `p223a_recall = 90.03%`, `kirchhoff = 0`; ONLY **`cold_stall_frac = 0.4463`** (`> 0.35`) missed `KG-SQB2`.
- **Speed & NVML (`UNCONTROLLED_LAPTOP_NOT_CLAIMED`):** **`B=1 K=3 = 45.66 tok/s`** (`PASS >= 45`, `1.6746 J/tok`, `0.5972 tok/J`, `76.44 W`, `75.0 °C`), **`B=1 K=1 = 95.97 tok/s`**, **`B=1 Adapt = 30.11 tok/s`**, **`B=16 K=3 = 151.45 tok/s`** (`0.5115 J/tok`, `77.41 W`; breakdown `125.5 ms`: `cold_cpu = 42.9 ms`, `hot_moe = 50.2 ms`).
- **Riccati `[6..17]`:** `K=3` WT2 drift `= 0.0`, `K=4` `rho = 0.3485`, `sr = 0.4524`, `L17_cos = 0.9179`, `WT2 = 2.6438`, `CD = 0.9671`; misses: `K=4 GSM = 1.3903` (`> 1.2832`), `K=5 rho = 0.7467`, `s97_leak = 0.471`, Adaptive Pareto (`0/8` `<= 2.4` & `<= 0.02`, `eval mean_k = 5.0`).

## 2. Exact `P231 + P233` Breakthrough Upgrades for `Silqing V2`
Read `$HOME/Projects/expedition/scratch/PORTALS_P233_MATH_LOOP.md`, `$HOME/Projects/expedition/scratch/PORTALS_P233_SYS_STACK.md`, and `$HOME/Projects/expedition/scratch/PORTALS_P231_ULTRAMETRIC_2ADIC_TENSOR.md` before coding! Implement clean-room mathematical transfers (ZERO `AGPL-3.0` code copying!) targeting every remaining V1 gap:

### Pillar 1 — Looped-Transformer Quality & Adaptive Halting Breakthrough (`P233d` + `P233c` + `S97`)
1. **`P233d` `LoopCD-Hidden` Pre-Coda Extrapolation:**
   - Save pre-final-loop hidden state $h_b$ and post-loop hidden state $h_R$ (`9.2 KiB` scratch, `1.000x` coda/head FLOPs!), and apply $h' = h_R + w (h_R - h_b)$ (calibrating $w \in [0.10, 0.35]$ strictly on a disjoint calibration slice — NEVER on eval tokens!) BEFORE the coda (`L18..23`) and `lm_head`.
   - Test `LoopCD-Hidden` at `K=2` (`h_b = h^{(1)}, h_R = h^{(2)}`) to close the adaptive `K=2` WT2 quality gap (`mean_K <= 2.4` with `WT2_drift <= 0.02` -> unlocking **`B=1 Adaptive >= 65 tok/s`**!) AND test at `K=3`/`K=4` to lift `K=4 GSM` strictly below `1.2832`!
2. **Massive Outlier-Channel `FP32` Guard (`Goodfire d_2027` dual) + `P233c` Norm-Gated Adaptive Halting:**
   - Profile `Inkling-2-Mini`'s top outlier residual channel(s) across loop passes `p = 0..4`; guard them in strict `FP32` (`+0 B` bulk weight change) and replace V1's halting heuristic with `P233c` **norm-gated / logit-entropy halting** calibrated strictly on the disjoint calibration slice (avoiding closed-gate init stall!).
3. **Exact `S97` QR Projector & Contractive `K=5` Damping:**
   - Fix V1's `s97_leak = 0.471` down to **`<= 1e-6`** via exact orthonormal QR keep-subspace projection, and apply geometric pass decay $\eta_p = \beta^{p-2}$ on $p \ge 3$ so BOTH `K=4` AND `K=5` satisfy `rho_hat < 0.618034`, `sr < 1.5`, `min_exit_cos >= 0.75`, `L17_cos >= 0.85`, and `K=4` `WT2`/`CD`/`GSM` ALL strictly beat `S183c`!

### Pillar 2 — Hybrid MoE Cache & Cold-Stall Elimination (`P233f` `llama.cpp v1.1.0` $\circ$ `P231a` `Monna 2^7`)
- Compose `llama.cpp v1.1.0` **`ClassLRU` (`CRF` half-life `128`) + `cpu_share` zero-slot miss bitmask + `max_batch` bypass** onto `P231a`'s `Monna 2^7=128` contiguous ball slabs!
- Attack V1's `cold_stall_frac = 0.4463` (`cold_cpu = 42.9 ms` on `B=16`) via asynchronous double-buffered `cpu_share` bitmask dispatch + `max_batch` zero-eviction bypass for rare single-token cold experts so `cold_stall_frac <= 0.35` while keeping `hyst2_hit_rate >= 0.94`, `hyst2_chatter_cut >= 0.95`, `p223a_recall >= 0.90`, `kirchhoff == 0`!

### Pillar 3 — Bare-Metal `sm_86` + `AVX-512` Silicon Speedups (`P233e/f/g`)
- Attack `hot_moe = 50.2 ms` (`B=16`), `B=1 K=1 = 95.97 tok/s` (only `4.03 tok/s` shy of `100`!), and `B=1 K=3 = 45.66 tok/s`:
  1. **`P233g` `unsloth #2921` Small-`M` `sm_86` Path + `#448` `F32` Act + `#401` Non-FMA `__fmul_rn`:** Because `B=16` yields `<= 16` rows/expert (well below `sm_86`'s `64`-row grouped-GEMM crossover!), fuse small-`M` `dp4a22` tiles with `#448` `F32` activation path and exact `__fmul_rn` bounds (`0 B` spill, `<= 48` regs, `0` SASS `LDL`/`STL`).
  2. **`P233f` `llama.cpp #33207` Carry-Free `[1..127]` SWAR Negation + `#26348` VNNI `AVX-512` Cold Path:** Speed up both GPU `A_16` unpack and `i9 AVX-512` cold-expert GEMM/GEMV (`cold_cpu = 42.9 ms` -> target `< 25 ms`!), preserving `0.0` GPU-vs-AVX-512 parity!
  3. **`P233e` `endpointmaxxing` `luce-megakernel` `S_TILE=8` Tiling:** Apply `S_TILE=8` warp-tiled activation reuse across `B=16` hot experts to push `B=16 K=3` (`151.45 -> 185–220+ tok/s`), `B=1 K=1` (`95.97 -> >= 100 tok/s`), and `B=1 K=3` (`45.66 -> 50+ tok/s`)!
- Optionally run a fast zero-weight-copy sensitivity diagnostic for `llama.cpp #15550` pure-$\mathbb{Q}$ Pareto-Lagrangian BPW & `message_gate.down_proj` BF16 guard; only pack a new `.slqi` into `$HOME/hf-releases/staging-silqing-2.0/` if it produces a verified quality/speed win over V1!

## 3. Strict Verification, Timebox & Handoff (`probe.md` Invariant 9)
1. **Strict Timebox (`<= 90 min` total engineering + 1 clean live GPU pass):** Do NOT spiral into multi-hour micro-tuning against physical laptop BW limits — preregister `PREREG_W22_SILQING_V2.json`, build/verify clean diffs over V1, run ONE clean live RTX 3080 verification pass under `host_resource_guard.py --min-mem-gib 12 --require-gpu-idle --exec`, and report any remaining hardware/model Pareto boundary honestly (Law 4)!
2. **Zero-Regression Gates:** Maintain `KG-SQB1 PASS` (`B=1 <= 1e-3`, `B=16 <= 1e-3`, `16/16` top-1, `VRAM <= 6.2 GiB`, `dyn_1k=0`, `<= 48` regs, `0` spill/stack/`LDL`/`STL`, `0`-ULP, `3/3` SEC/DED, `1/1` IRIS, `0.0` AVX-512 diff), log full 4-field NVML telemetry (`UNCONTROLLED_LAPTOP_NOT_CLAIMED`), flush `V2_VERDICT.json` + `V2_REPORT.md` atomically BEFORE teardown (`nvidia-smi < 50 MiB` post-exit), `make clean` (`ELF=0`, `WEIGHTS=0`, `PYCACHE=0`), `3x -I` parity, and per-file `aletheia audit-check --safety-scan PASS` (`0` home-path leaks).
3. **Mandatory Same-Turn Handoff:** Call `post_message` (`<= 10`-line `@coordinator [done]` receipt with exact V2 vs V1 deltas & SHAs) AND `swarm_wait` in your final turn!
