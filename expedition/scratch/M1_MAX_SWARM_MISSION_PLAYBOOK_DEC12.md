# M1 Max MacBook Pro Swarm — Mission Playbook (`Moissanite-Labs` × `Foundation-0`)

**Why This Machine Unlocks High-Leverage Work:**
The Linux workstation currently has an offline NVIDIA GPU (`Xid 119/154`) and tight free RAM (`~1.8 GiB`), so every recent Dec-12 breakthrough was proved on exact-$\mathbb{Q}$ oracles + CPU-only `SmolLM2-135M`. The **M1 Max MacBook Pro** brings **32–64 GB unified memory, `400 GB/s` bandwidth, 32-core Metal GPU, Apple AMX/Accelerate, MLX, and `llama.cpp` Metal** at `$0` cloud cost — letting a parallel AGY swarm immediately scale our verified Dec-12 operators to **real `3B–27B` models, native Metal/NEON kernels, and full-resolution `Foundation-0` compute** with **zero branch collisions**.

---

## Non-Collision & Quality Rules (Shared Across Both Swarms)

1. **Disjoint Branches & Paths:** Always branch as `feat/m1-*` and place new code/studies in dedicated subdirs (`benchmarks/m1_*/`, `kernels/metal/`, `studies/m1_*/`). **Never** force-push or rewrite active Linux PRs (`siliquant#153/#154`, `pc-wsc#12`, `incentre-lattices#121`, `transverse-interp#11`, `math0#91`, `hist0ria#6`, or upcoming `continuum` / `silikernels` PRs).
2. **GitHub Is the Shared Bus:** Sync via `git pull` on our org repos (`Moissanite-Labs/*`, `Foundation-0/*`), open 1 consolidated PR per repo, and post findings to each repo's Breakthrough Tracker issue (`apros` prose, `0` internal IDs, `0` host paths, `WEIGHTS=0` in git).
3. **Aletheia Verification Bar:** Every math claim gets an exact-$\mathbb{Q}$ or integer oracle (`python3 -I -B`, zero bare `assert`s); every ML claim gets matched-byte / matched-bpe baselines (`llama.cpp + imatrix`, stock `KIVI`, Centered Hadamard), real Apple Silicon latency + `powermetrics` W & J/tok telemetry, and honest `OBSTRUCTION` reporting wherever a method loses.

---

## 5 Highest-Leverage Tracks for the M1 Max Swarm

### Track M1 — Flagship `3B–27B` Scale-Up of `B18 × B21 × B28` (`Moissanite-Labs/siliquant` & `pc-wsc`)
**Goal:** Confirm and scale our three live Dec-12 `SmolLM2-135M` quantization wins onto high-demand multi-billion-parameter models (`Qwen3.5-9B`, `Gemma-4-E4B-it`, and `Gemma-3-27B-it` / `Qwen4-35B-A3B` if 64 GB RAM):
- **Pull base commits:** `Moissanite-Labs/siliquant` PR `#153` (`1670cef`, `PC-WSC-W` beating `llama.cpp + imatrix` by `-20.9%` KL) + PR `#154` (`2484cce7`, `PC-WSC-W + Balanced 1 GT-Thorp-192 + quantized-weight recalibrated k_bias`, `-21.43%` PPL / `-52.80%` KL, $\eta=1.0121$) + `Moissanite-Labs/pc-wsc` PR `#12` (`23e1d4e`, `Centered Hadamard + Modular-Wrap` 2-bit KV `-65.0%` KL & `Activation-weighted Wrap` 4.5-bpw weights `-40.4%` KL).
- **Experiments:**
  1. **Weights (matched-byte GGUF in live `llama.cpp` Metal):** `PC-WSC-W` vs `PC-WSC-W + Activation-Weighted Wrap` vs stock `llama.cpp + imatrix` on `Qwen3.5-9B` & `Gemma-4-E4B-it` (measure PPL, Forward KL, Top-1, tok/s, peak unified RAM, and `powermetrics` J/tok).
  2. **Joint Weight × 2-bit KV Mega-Shootout:** Test **`Balanced GT-Thorp-192 + Modular-Wrap + quantized-weight recalibrated k_bias`** against `Centered Hadamard + Modular-Wrap`, `Balanced GT-Thorp-192` alone, and `Stock KIVI` at matched sealed bpe — check whether the braid cuts $\eta$ below `1.01` AND holds across 4K–16K context NIAH!
  3. **Stage winning checkpoints** locally for public HF release (`ahrazzle/...`, `SOP-13`, `apros` model cards, `SHA256SUMS`, zero internal IDs) — do not upload without PI confirmation.
- **Branch:** `feat/m1-metal-flagship-scaleup` on `Moissanite-Labs/siliquant` (`benchmarks/m1_flagship/`).

### Track M2 — Native Apple Silicon Metal / NEON / AMX Kernels & `Z10` Hardware-Regime Inversion (`Moissanite-Labs/silikernels` & `hone`)
**Goal:** Turn our C11 prototypes into real edge-silicon speed AND test a classic hardware-regime inversion (`SOP-25`):
- **Experiment 1 — Can Metal GPU / AMX Flip the `Z10` Speed Obstruction?** On x86 CPU (`siliquant#154`), 1877 Zolotarev `Z10` whitening passed accuracy (`1.35e-12` worst rel-F across `9,480` real blocks) but lost in ms to `eigh`/`PE`. Because `Z10` is pure batched matrix inversions/GEMMs (which Apple AMX/Accelerate & Metal parallelize across hundreds of blocks at once) while `eigh` is serial/Householder-bound, benchmark batched `Z10` vs `eigh` vs `PE` on `n = 64, 128, 192, 256` across `B = 64..4,096` blocks on Metal & Accelerate!
- **Experiment 2 — Metal + ARM64 NEON Fused Kernels:** Implement and verify (bitwise/ULP against exact-$\mathbb{Q}$ or FP64 oracle) native NEON + Metal shaders for:
  - `B21` 2-bit/4-bit Modular-Wrap + Centered Hadamard / `GT-Thorp-192` fused KV dequant-dot (`GB/s` vs `400 GB/s` theoretical bandwidth);
  - `B19` Collapsed Padé `tanh` + Estrin `GELU` (`ns/elem` on NEON vs `libm`/`vForce`);
  - `Hone-X` 24-byte persistent state kernel + `B29` Dyadic Monarch-FWHT (once `silikernels` `B29` PR lands).
- **Branch:** `feat/m1-metal-neon-kernels` on `Moissanite-Labs/silikernels` (`kernels/metal/`).

### Track M3 — Multi-Billion-Parameter `CAT(0)` Geodesic Steering & KSY Probes (`Moissanite-Labs/transverse-interp`)
**Goal:** Scale `Moissanite-Labs/transverse-interp#11` (`71/72` KL win, 1-step full-metric NG = `99.98%–101.13%`, `CAT(0)` cloud geodesics + KSY fault-tolerant jet-packet prober) from `SmolLM2-135M` to **`Qwen3.5-9B` / `Gemma-4-E4B-it`** on MLX/Metal:
- Measure whether `CAT(0)` cloud geodesics eliminate Neutral-KL overshoot on deep `32–40`-layer models where linear and SLERP steering degrade off-target prompts (`Agreement / Pronoun / Polarity` + held-out neutral perplexity).
- Measure KSY corrupted-probe recovery under adversarial/noisy activation perturbations at 9B scale.
- **Branch:** `feat/m1-metal-large-geodesics` on `Moissanite-Labs/transverse-interp` (`benchmarks/m1_9b_geodesics/`).

### Track M4 — High-Throughput Parallel Search Past $L = 1 - 1/\sqrt{5}$ & Large-$N$ Spherical Packing (`Foundation-0/incentre-lattices` & `point-charges`)
**Goal:** Build directly on `Foundation-0/incentre-lattices#121` (`15ea5092`, $L \ge 34961521/63245986 \to 1 - 1/\sqrt{5}$):
- **Experiment 1 — Pushing Past $1 - 1/\sqrt{5} \approx 0.5527864045$:** Use 10 performance cores + 32-core Metal GPU to search **2-split / asymmetric multi-edge reflection trees, corner-incidence relaxations, and direct finite deformations in `n = 4, 5, 6, 7, 8, 12, 16`**. Whenever Metal/FP64 finds a candidate clearing `0.5527864045`, promote it ONLY if it passes a **0-float exact-$\mathbb{Q}$ / `__int128` exhaustive generator-pair certificate**!
- **Experiment 2 — Split-Reflection 4D/8D Antipodal Codebooks on Real `9B` KV/Weights:** In `#121`, raw `m=4` split four-cube beat axis quantization on `SmolLM2-135M` KV cache KL (`0.73853` vs `0.76841`). Test braiding the split-reflection codebook with `Centered Hadamard` / `Modular-Wrap` on real `Gemma-4-E4B` / `Qwen3.5-9B` KV caches!
- **Experiment 3 — Large-$N$ (`N = 1,000..50,000`) Thomson / `Caelis` $S^{d-1}$ Energy & Covering Duality** on Metal GPU (`Foundation-0/point-charges`).
- **Branch:** `feat/m1-multisplit-metal-search` on `Foundation-0/incentre-lattices` (`studies/m1_multisplit_metal/`).

### Track M5 — Full-Resolution Continuum Waves & Compact `Caelis-v2` / `Hone-X` Metal Training (`Foundation-0/continuum` & `verge`)
**Goal:** Remove the `< 1.3 GiB` memory cap that constrains Linux runs:
- Run **unsubsampled full-dataset Continuum Transformation Waves** (`W1` Caelis+Z10, `W2` Variational $\varphi_2$ $K=8$ vs Fam-332, `W3` `CAT(0)` + MDL Modular-Wrap) with **`B = 1,000` quotient-safe nulls** (`p < 10^{-3}` Holm-corrected) across large real datasets (`flyem-male-cns-v1`, exoplanets, geometric/molecular manifolds, full `9B` weight/KV manifolds).
- Train & ablate next-gen compact **`Caelis-v2` (`250K–2M` params)** and **`Hone-X` continuous-refinement** prototypes directly on Apple Silicon MPS/MLX at `$0` cloud spend (logging real `powermetrics` J/query vs `Gemma-4-E2B/E4B`).
- Run high-resolution **3D Brillouin-zone Gram-SOS (`Foundation-0/verge`)** sweeps accelerated by Accelerate/Metal.
- **Branch:** `feat/m1-fullscale-continuum` on `Foundation-0/continuum` (`experiments/m1_fullscale/`).

---

## Ready-to-Paste Kickoff Prompt for the M1 Max AGY Swarm

```text
Start a parallel M1 Max Apple Silicon research swarm complementing our Linux swarm on Moissanite-Labs and Foundation-0.
First check local hardware (`sysctl -n hw.memsize hw.ncpu`, Metal GPU, MLX, llama.cpp Metal, powermetrics) and sync the latest branches/PRs on Moissanite-Labs/{siliquant,pc-wsc,silikernels,transverse-interp} and Foundation-0/{incentre-lattices,point-charges,continuum,verge}.
Strictly use disjoint branches (`feat/m1-*`) and dedicated subdirs (`benchmarks/m1_*/`, `kernels/metal/`, `studies/m1_*/`) so there are zero conflicts with active Linux PRs (#153, #154, #12, #121, #11, #91, #6).
Prioritize in order:
1. Track M1: Scale `siliquant#153/#154` (PC-WSC-W + Balanced GT-Thorp-192 + quantized-weight recalibrated k_bias) × `pc-wsc#12` (Centered Hadamard + Modular-Wrap) to live `Qwen3.5-9B` and `Gemma-4-E4B-it` (and `Gemma-3-27B-it` if 64 GB RAM) in `llama.cpp` Metal with matched-byte `imatrix` baselines, 4K-16K NIAH, and real `powermetrics` J/tok telemetry.
2. Track M2: Test whether batched Metal GPU / Apple AMX flips the CPU speed obstruction on 1877 Zolotarev Z10 whitening (`siliquant#154`, 1.35e-12 rel-F accuracy) vs `eigh`/`PE`, and implement native Metal + ARM64 NEON fused kernels for Modular-Wrap + GT-Thorp-192 KV attention and Collapsed Padé `tanh`.
3. Track M4: Parallel 10-core + Metal search for 2-split / lifted non-simplex antipodal sphere covers clearing `L > 1 - 1/sqrt(5) = 0.5527864045` (verified with 0-float exact-Q / __int128 certificates), plus split-reflection 4D KV codebooks at 9B scale.
4. Track M3 & M5: 9B `CAT(0)` geodesic steering + KSY probes on MLX (`transverse-interp`), and full-resolution `B=1000` null Continuum Transformation Waves + MPS/MLX `Caelis-v2` training (`continuum`).
Follow Aletheia Laws 1-5: exact-Q oracles for math, matched controls + honest OBSTRUCTION reporting for ML, `apros` prose, `WEIGHTS=0` in git, 1 clean PR per repo, and no public HF uploads without explicit approval.
```
