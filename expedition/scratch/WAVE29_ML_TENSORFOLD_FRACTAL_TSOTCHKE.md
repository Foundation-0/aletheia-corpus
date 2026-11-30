# Wave-29 Excavation Report: TensorFold (`Inkling-2-Mini`), `fractal-neural-synthesis` Delta, & `tsotchke.net` / `eshkol` / `GeoRefine`

**Scout:** `scout-w29-ml-ink` | **Mode:** Strictly Read-Only CPU | **Date:** 2026-11-30  
**Public Boundary (`SOP-9/10/18`):** All cited GitHub repositories verified `isPrivate == false`. Zero CAPTCHA/paywall bypasses; HTTP 500 on `https://tsotchke.net/papers/quantumspinliquid` recorded honestly. Zero edits to shared cartography ledgers.

---

## 1. `MiaAI-Lab/Inkling-2-Mini-DGX-Spark-TensorFold` (Highest Priority for `Silqing` / `SiliStack`)

### 1.1 Repo, Branches, Open PRs (`SOP-9`), & Org/HF Portfolio (`SOP-10/18`)
- **Repo:** `https://github.com/MiaAI-Lab/Inkling-2-Mini-DGX-Spark-TensorFold` (`isPrivate=false`, `Apache-2.0`, `89★`, `main` HEAD `3c1c460cc9e0d1aeee97060f99c76ea45c8de92d`).
- **Branches:** `main` only.
- **Open PRs (`3`):**
  - `#9` (`fix/mini-thinking-off`): Honor thinking-off requests only for Inkling 2 Mini.
  - `#8` (`fix/mini-thinking-budget`): Fix Mini thinking-budget handoff to the answer block.
  - `#2` (`inkling-patches-0019-0028` — rebased on `3c1c460c` as patches `0051–0060`): logprobs, per-depth counters, warm drafting after prompt-cache hits (DSpark & DFlash2), exact `8 × 262K` bf16 via shared KV paging, DSpark decode kernels, optional DFlash2/DSpark hybrid.
- **Org & Upstream (`MiaAI-Lab` + `ashhart/TensorFold`):** `MiaAI-Lab` hosts `30`+ public repos (`TensorFold`, `sparkDash`, `sparkLimiter`, `Inkling-2-Mini-RTX-5090-TensorFold`, `Inkling-2-Mini-RTX-PRO-6000-TensorFold`, `GLM-5.3-Flash-EXL3-2x-DGX-Sparks-TensorFold`, `pico-dgx-ds4`, etc.). Upstream engine is `ashhart/TensorFold` (`isPrivate=false`, `2548★`, Zig + Metal/CUDA/Vulkan engine, PR `#4441` commit `dc2ca8a1`). Hugging Face org `TensorFold` hosts `30`+ public models (`Inkling-2-Mini-TFQ-Pro`, `GLM-5.3-Flash-TFQ-Pro`, `Qwen3.8-Flash-Next-MLX-4bit`, etc.).

### 1.2 Exact Mathematical & Systems Operators Extracted from `patches/0001–0050`
1. **Looped MoE Target Architecture:** Inkling 2 Mini is a 26.4B total / 3.4B active (~5.4B effective) looped MoE: 24 physical layers where the middle 12 layers execute `3×` (`48` visits/token), routing 8-of-128 experts per layer, with 40 visits using a 1,024-token sliding window and 8 attending full context (`262,144` default, `1,048,576` max).
2. **`bf16x` 12-Bit Exponent-Offset Tile Coding (Patch `0042`, `mini_bf16x.zig` + `bf16x.cuh`):**
   - Tiles of `8 rows × 32 inputs` retain every sign and mantissa byte, encoding exponents as **4-bit offsets from the tile minimum**; tiles whose exponent span exceeds `16` remain raw (`25,526 / 1,800,576 = 1.42%` raw on Inkling 2 Mini).
   - Reduces `lm_head` (`200,058 × 2,304` BF16) from `921.9 MB` to `711.7 MB` (`0.772×`), **bit-exact** (`0 / 460,947,456` weight diffs; `0` logit diffs across `M=1..64`; head time `3.90 ms -> 3.05 ms` at `M=1`, `4.54 -> 3.42 ms` at `M=64`), with each lane's 8 values pre-ordered into `qmmf` `m16n8k16` B-fragment layout.
3. **`ck_lane` 3-Stage `48 KiB` `128×128` Row-Scaled FP8 Tiles (Patch `0047`, `ck_lane.cu`):**
   - `tf_ck8_128_row3` & `tf_ck8_128_row_split3` shrink `cp.async` ring from 4 stages (`64 KiB`) to 3 stages (`49,152 B = 48 KiB`) under `__launch_bounds__(256, 2)`, achieving `110/112` registers, `0` spills, and **2 CTAs/SM** on `sm_121a` while preserving bitwise-identical K-order sums.
4. **NVFP4 Prompt MoE V3 Tiles & Native Decode Unpack (Patches `0025`, `0049`, `nvfp4_moe_v3.cuh`):**
   - `cp.async` stages input scales alongside `e2m1x2` codes/weights; gate-up pairs two 64-row halves in one continuous `cp.async` pipeline (`2` k-steps/barrier); byte-permute + nibble-swap replaces per-nibble shifts; soft-capped SwiGLU uses range-checked fast path (`4,305 -> 3,453 ms` gate-up, `1,965 -> 1,527 ms` down on 8k+128k profile).
5. **DFlash2 Block-Diffusion Drafter & Sparse Block Verification (Patches `0018`, `0033`, `0041`, `mini_bv.zig`):**
   - 5-layer `0.49B` DFlash2 drafts 7-token blocks from target visits `{5, 23, 41}` + final norm (`2.48` tokens/round, `59.7%` accept vs `1.75` / `51.7%` for `DSpark`).
   - Sampled `top_k <= 64` windows use **Block Verification** (Sun et al., ICLR 2025, Alg. 2) over sparse target law $P_i$ (`tf_law_rows`) and 16-candidate draft law $Q_i$, verified by `zig test mini_bv.zig` (`10/10 PASS`) and `tools/exact.py` (`serial == nodraft == conc` + server token SHA).
6. **Stray-Call Rescue (Patch `0050`):** When no tools are declared and the model emits code inside a tool call, `inkling_stray.zig` rescues it back as runnable code (`3/384 -> 130/384` long-agent checkpoints).

### 1.3 Law-5 Transfers vs. `sm_86` (RTX 3080) Obstructions (`⧇`)
- **Direct Transfers to `Silqing` / `SiliQuant` / `SiliKernels`:**
  - `bf16x` `8×32` 4-bit exponent-offset tile coding (`0.772×` VRAM, bit-exact, `m16n8k16` fragment pre-packing) transfers directly to `sm_86` BF16/FP16 `lm_head` & `Q/K/V` projections.
  - `ck_lane` 3-stage `48 KiB` SMEM ring (`<= 48 KiB` fits `sm_86` 100 KiB SMEM for 2 CTAs/SM!).
  - Sparse Block Verification (`top_k <= 64`) & `tools/exact.py` 3-way concurrency/draft parity harness.
- **Hardware Obstructions (`⧇`):**
  - `sm_121` native `e2m1x2` (NVFP4) / `mxfp8` tensor cores and `128 GB` unified memory (`25 GiB` + `8 × 262K` KV) **do not transfer** to 10 GB RTX 3080 `sm_86` (requires software `int4`/`fp16` unpack and tighter KV paging).

---

## 2. `pCwOrM/fractal-neural-synthesis` Delta (`demos/linkedin_community_benchmarks` + `figures`)

### 2.1 Delta Since Prior Audit (`a1a5838f` PR `#9` -> `8e535cfc`)
- **Branches:** `master`, `freeze/q1-submission`. **Open PRs:** `0`.
- **New Commits (`6` after PR `#9`):** `dc28671a`, `0fc5d643`, `a918a3cc`, `c15f59db`, `9eb584ee` (`Add 5 reproducible community benchmarks and telemetry figures`), `5b5be077`, `7e00f49d` (`Add governed topology adaptation simulation for NANN discussion`), `95453917`, `8e535cfc`.
- **Added Files:** `demos/linkedin_community_benchmarks/{README.md, bench_01_opcount_scaling.py .. bench_06_governed_topology_sim.py}` + `figures/bench_01..06_*.png`.

### 2.2 Law-2 Steelman & Law-4 Honest Scope Accounting
- **`bench_01_opcount_scaling.py`:** Measures `14.94` (`max_iter=16`) to `18.13` (`max_iter=100`) mean iterations/pixel (`104.6–126.9` FP64 ops/pixel vs `~53.3` FP64-eq ops per 4B DRAM fetch). **Law-4 honest admission:** On an uncached 1:1 per-weight basis, compute exceeds DRAM fetch energy by **`1.96×–2.37×`**; FNS only wins when Flash/SRAM capacity cannot hold static weights (`24 B` vs `524 KB` at `W=2048`) or when synthesized patches are amortized.
- **`bench_02_fns_vs_prng_elm.py`:** Equal `H=64` tanh + Ridge readout budget. **Law-4 honest admission:** On 2D `Two-Moons` and `2-Spiral`, isotropic `Seeded-PRNG` (`98.80%` / `97.73%`) **beats** single correlated quadtree-tiled FNS (`87.33%` / `71.67%`); FNS (`5-zoom sweep`, `99.44%`) only edges PRNG (`98.61%`) / ELM (`99.22%`) on 64D spatial patterns.
- **`bench_03_fixed_point_determinism.py`:** `float64` 1-ULP FMA drift causes exponential orbit divergence (`0.000%` escape flip at `zoom=45.0`), whereas `int64 Q30` guarantees **`0.000%` cross-chip drift** at the cost of `14.18%–26.94%` quantization difference vs `float64` near the boundary.
- **`bench_04_sleep_retention_vs_wake.py`:** `59.40 uJ` wake recompute (`3.3 mW × 18 ms` Cortex-M4) breaks even against SRAM retention at **`3.30 s`** (`18 uW`), **`6.60 s`** (`9 uW`), or **`13.20 s`** (`4.5 uW`).
- **`bench_05_biosignal_scaling.py`:** Generator stays `24 B`, but `H=64` burst accuracy drops `63.33% (512-D) -> 53.33% (4096-D)` without a spectral/pooling front-end.
- **`bench_06_governed_topology_sim.py`:** 10-step `GROW`/`PRUNE`/`REWIRE` simulation with 24B descriptors, disjoint aperture partitions `P0..P7`, and chained `SHA-256` commit gate: 7 safe transitions commit, 3 unsafe edits roll back with **`0.000000` L2 drift** on locked cores. (**Law-4 note:** Synthetic toy simulation; does not cure `hermes-fractal-memory` SHA-256 avalanche or `1.04%–2.56%` paraphrase collapse audited in `Track S136`.)

---

## 3. `tsotchke.net` + `eshkol.ai` + `tsotchke/eshkol` + `Tsotchke-Corporation` Portfolio

### 3.1 `tsotchke.net` & `eshkol.ai` (`depth 0 -> 1 -> 2`)
- **`https://tsotchke.net/` (`HTTP 200`, `17,424 B`):** Next.js Win98 desktop app (`TSOTCHKE CORPORATION`) linking `https://x.com/tsotchkecorp`, `/qrng`, and `/papers/{quantumspinliquid,majoranazeromodes,...}` (probed `/papers/quantumspinliquid` returned **`HTTP 500`**, recorded without bypass).
- **`https://eshkol.ai/` (`HTTP 200`, `19,303 B`):** Written in Eshkol compiled to WebAssembly (`72-opcode` bytecode VM), presenting Eshkol `v1.3.6-evolve`: *"The derivative is a compiler primitive, not a tracing library."*

### 3.2 `tsotchke/eshkol` Architecture, Branches, & Open PRs (`SOP-9`)
- **Repo:** `https://github.com/tsotchke/eshkol` (`isPrivate=false`, `MIT`, `177★`, `master` HEAD `690b8453253b030e7abb307d2d93c65e0664e486`).
- **Open PRs (`20+` up to `#980`):** Includes `feature/blc-stream-{native-gate,eager-lowering,module-resolution,correspondence}` (`#979..#974`), `feature/blc-link-*` (`#975,#973`), `proof/finprob-independent-square` (`#972`), `correction/metal-{df64-precision,sf64-subtraction-exponent}` (`#969,#968`), `cubical/split-env-conversion-v140` (`#965`), `feat/sblc-relax-v140` (`#962`, **395 Lean 4.12.0 theorems**, `core.sblc.relax` ADR-0017), `feat/eshkol-os-complete-on-master` (`#960`).
- **Branches (`30+`):** `chain/exact-tower-on-candidate`, `cubical/split-env-conversion-v140`, `codex/v14-exact-computation-20261020`, `backup/wip-v135-ad-carriers`, etc.
- **Core Exact-Math / Compiler Primitives:**
  - **Exact AD & Taylor-Tower Engine (`v1.3.0+`):** Forward-mode, reverse-mode, symbolic AD, and arbitrary-order `(derivative-n f x k)` / `(taylor f x k)` using exact bignum/rational arithmetic + validated interval-remainder bounds (`taylor-model`) + `sparse-hessian` / `mixed-partial`. Vector calculus (`divergence`, `curl`) uses exact dual-number seeding (`0` finite-difference evals).
  - **Memory & Type Rigor:** Explicit synchronous region-based arena reclamation (`with-region`), move/borrow/alias checking, and Cubical HoTT (`ADR-0043`) + `11` Lean 4.12.0 proof modules in `proofs/lean/` (BLC confluence, continuation coalescence, work-stealing arena 2-cells, Grothendieck 6-ops/stacks/derivators).

### 3.3 Full `tsotchke` (`17` GH) + `Tsotchke-Corporation` (`10` GH / `7` HF) Portfolio (`SOP-10/18`)
- **`github.com/tsotchke` (`17` public repos):** `eshkol` (`177★`), `quantum_geometric_tensor` (`452★`, C), `simple_mnist` (`111★`), `spin_based_neural_network` (`85★`), `quantum_rng` (`74★`), `asteroids` (`47★`), `PINN` (`41★`), `moonlab` (`40★`), `gpt2-basic` (`34★`, QEMU-verified DOS/486 fixed-point transformer), `classical_rng` (`29★`), `llm-arbitrator` (`25★`), `libirrep` (`11★`, C `SO(3)/SU(2)/O(3)/SE(3)` irrep library), `PIMC` (`10★`), `tensorcore` (`6★`, Apple Silicon `simdgroup_matrix`/`mpp::tensor_ops` C-ABI), `homebrew-eshkol` (`4★`), `rosette-wire` (`1★`), `homebrew-moonlab` (`1★`).
- **`Tsotchke-Corporation` (`10` GH, `7` HF models):** `GeoRefine` (`Apache-2.0`, lossless BF16 weight codec: `TBE1.x` `1.395×` on `Qwen3.8-27B`, `1,199/1,199` exact tensors; `Context v2` `1.530696×` lossless BF16!), `ulg`, `quantum-quake`, `pq-consensus-bandwidth`, `bonsai-fidelity-study`, `Quantum-RNG-API`, `OBLITERATUS`, `logo-lab`, `SolanaQuantumFlux`.

### 3.4 Cross-Portal Resonance (`0thernes/secmesh-pqsi` `.esk`) & Law-5 Transfers
- **`0thernes/secmesh-pqsi` (`isPrivate=false`)** ships `5` Eshkol files (`eshkol/{bandwidth_opt,chern_ising_ad,finite_key_ad,monogamy_commitment_ad,qgt_geodesic}.esk`). Specifically, `qgt_geodesic.esk` uses `(with-region 'secmesh-qgt-entanglement-ad ...)` + `(derivative ...)` to verify Quantum Geometric Tensor Theorem T4b ($\det(g) - \frac{1}{4}\Omega^2 = \frac{C^2}{4}\sin^2(\theta/2)$) with exact AD.
- **Law-5 Transfers to `SiliStack`/`HoloEmit`:** `GeoRefine` lossless BF16 codec (`1.395×–1.531×`) + `tsotchke/libirrep` `SU(2)`/`SO(3)` C kernels complement `HoloSphere` `SU(2)` Cayley transport and `SiliQuant` weight packing.
- **Law-5 Transfers to `Foundation-0/{aletheia,continuum,cave-expedition}`:** Eshkol's exact-rational `taylor-model` interval-remainder bounds and BLC packed stream linking proofs (`feature/blc-link-*`) map directly to `aletheia` exact-$\mathbb{Q}$ gate verification and `continuum`/`cave-expedition` certified rational enclosures.

---

## 4. Turn-0 `SOP-19` / `SOP-16` Interposition & Pure-$\mathbb{Q}$ Smith `EV/cost` Ranking (`EXP-Q115a..e`)

- **Turn-0 `portal_ingest_interpose.py`:** `3/7` pillars hit (`architecture_silicon` score `2`, `bio_connectome` score `1`, `optimization_quantization` score `1`), `8` RAG hits (`track-s135`, `track-s144`, `track-s140`, `track-s149`, `cave-expedition`, `track-s195`, `bayt-al-hikma`, `track-s133`).
- **`SOP-16` Heritage Anchors:** `al-Kāshī` (*Miftāḥ al-Ḥisāb* — exact base/exponent-offset arithmetic & polynomial Taylor-like difference tables) and `al-Ṭūsī` (*Tahrīr* — exact rational geometric bounds).
- **Pure-$\mathbb{Q}$ Smith `EV/cost` Ranking (`forward_unlock_explorer._score_path_smith_pure_q`, `0` floats):**

| Rank | Exp ID | Unlock | `EV` ($\mathbb{Q}$) | `Cost` ($\mathbb{Q}$) | Smith `EV/cost` ($\mathbb{Q}$ / dec) | `< 10 min` Kill Gate (`KILL_IF`) |
|---:|---|---|---:|---:|---:|---|
| 1 | `EXP-Q115c` | `U-3`: GeoRefine TBE lossless BF16 codec (`1.395×–1.531×`) vs `bf16x` | `21/8` | `1/2` | **`21/4` (`5.2500`)** | `KILL_IF` 1,000-tensor CPU round-trip ratio `< 1.25×` or any byte mismatch |
| 2 | `EXP-Q115b` | `U-2`: Eshkol exact Taylor-tower + interval-remainder + `with-region` for `Foundation-0` & `.esk` | `125/48` | `3/2` | **`125/72` (`1.7361`)** | `KILL_IF` `qgt_geodesic.esk` T4b residual `!= 0` or interval fails enclosure |
| 3 | `EXP-Q115a` | `U-1`: 12-bit `bf16x` exponent-offset tile coding (`8×32`) for `sm_86` `lm_head` | `93/32` | `5/2` | **`93/80` (`1.1625`)** | `KILL_IF` any bit diff on `lm_head` round-trip or raw-tile fallback `> 25%` |
| 4 | `EXP-Q115e` | `U-5`: FNS `bench_06` disjoint `P0..P7` SHA-256 commit gate + `Q30` determinism | `81/80` | `1/1` | **`81/80` (`1.0125`)** | `KILL_IF` L2 drift `> 0` on locked modules or invalid transition commits |
| 5 | `EXP-Q115d` | `U-4`: Sparse Block Verification (`ICLR 2025 Alg 2`) + `exact.py` 3-way parity | `189/160` | `2/1` | **`189/320` (`0.5906`)** | `KILL_IF` TV distance `> 0` on 10-case enumeration or greedy SHA mismatch |
