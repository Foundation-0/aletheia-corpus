# SiliStack Full-Stack Modular GitHub Architecture & Extraction Blueprint (`SOP-14` / `SOP-15`)

- **Scope & Constraints:** Strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`, `0` PyTorch model loads, `0` `/home/<user>` path leaks); active WIP (`$HOME/Projects/expedition/track-s187-siligemma-v2/`, `$HOME/Projects/siligemma/`) and immutable `.slqi`/`.slgb` staging artifacts were left strictly untouched.
- **Objective:** Identify every proprietary component of the `Moissanite-Labs` inference, quantization, training, kernel, telemetry, and verification stack, assign a non-overlapping public GitHub home (`isPrivate == false`), prevent duplication across already-live repositories, and define the Wave-1/Wave-2 extraction and pinning DAG so the full stack is **100% recreatable end-to-end from GitHub**.

---

## 1. End-to-End Stack Dependency DAG

```text
                       [ Raw Upstream HF Checkpoints ]
                                      |
                                      v
      +---------------------------------------------------------------+
      | Layer 1: Moissanite-Labs/silitok   (NEW — Wave 2)             |
      | BOS=2 / EOS / chat_template guards, CPU-PLE ping-pong, token  |
      | collation & deterministic token-weighted NLL invariants       |
      +-------------------------------+-------------------------------+
                                      |
                                      v
      +---------------------------------------------------------------+
      | Layer 2: Moissanite-Labs/siliquant (SYNC EXISTING)            |
      | A_16 [16,11,4] SECDED, G1..G4 gauges, QuadLPT-SharedNorm,     |
      | MXFP8 edge protection, Sloane Had.16.3, #15550 BPW, .slqi/.slgb|
      +--------------+--------------------------------+---------------+
                     |                                |
                     v                                v
+----------------------------------+   +-----------------------------------+
| Layer 3A: Moissanite-Labs/       |   | Layer 3B: Moissanite-Labs/        |
|           silikernels (SYNC)     |   |           holoemit (SYNC)         |
| <=48-reg 0-spill sm_86 dp4a22 /  |   | Pure-Init Lean 4.36.0 zero-spill  |
| IMMA K=64 / Split-K / tree_reduce|   | verified sm_86 PTX + AVX-512 C11  |
| / 256B Woodbury / AVX-512 B*=2   |   | codegen & SWAR127/SECDED proofs   |
+--------------------+-------------+   +----------------+------------------+
                     |                                  |
                     +----------------+-----------------+
                                      |
                                      v
      +---------------------------------------------------------------+
      | Layer 4: Transformer Dynamics & Manifold Cores                |
      |                                                               |
      | (4A) Moissanite-Labs/sililoop (NEW — Wave 2)                  |
      |      0 B-KV L25..33 / L12..18 / [6..17] looping, LoopCD-Hidden|
      |      Double-GS QR keep-projector, Riccati-Cayley damper,      |
      |      Goodfire FP32 outlier guard, norm-gated halting,         |
      |      HYST_2 + ClassLRU(CRF=128) + Monna 2^7 MoE cache         |
      |                                                               |
      | (4B) Moissanite-Labs/holosphere (SYNC EXISTING)               |
      |      Cayley-SU(2) / S^3 quaternion transport, Hillis-Steele   |
      |      holonomy scan, Hopf/Beltrami/Bingham/Monarch-2, Lean 4   |
      +-------------------------------+-------------------------------+
                                      |
                                      v
      +---------------------------------------------------------------+
      | Layer 5: Moissanite-Labs/silitrain (NEW — SHIPPED WAVE 1!)    |
      | 0 B backprop ES (Plastic_PhiD_QMC, LOO-ROLL, D4), prefix      |
      | hoisting, FT_PIWL, H1/H2/Loop-ES adapters, calm valves,       |
      | disjoint split enforcer, LoopCD/Riccati/halting calibration,  |
      | token-weighted WT2/GSM8K/Countdown eval + BOS guard           |
      +-------------------------------+-------------------------------+
                                      |
                                      v
      +---------------------------------------------------------------+
      | Layer 6: Moissanite-Labs/silisense (SYNC) + ml-os (SYNC)      |
      | Mode 1/2 airlock, RAPL/ultrasonic physics, NVML 4-field       |
      | telemetry (UNCONTROLLED_LAPTOP_NOT_CLAIMED), flock/PSI/GPU    |
      | host_resource_guard, micro-budget & 3x -I serving contracts   |
      +-------------------------------+-------------------------------+
                                      |
                                      v
      +---------------------------------------------------------------+
      | Layer 7: Flagship Model Runtimes (EXISTING — SYNC TO CONSUME) |
      | - Moissanite-Labs/siliqwen  (Qwen2.5-1.5B -> SiliQwen-1.0)    |
      | - Moissanite-Labs/siligemma (Gemma-4-E2B  -> SiliGemma-1/2.0) |
      | - Moissanite-Labs/silqing   (Inkling-2    -> Silqing V1/V2)   |
      | - Moissanite-Labs/holosphere (SU(2) 15M   -> HoloSphere V3..5)|
      +-------------------------------+-------------------------------+
                                      |
                                      v
      +---------------------------------------------------------------+
      | Layer 8: Moissanite-Labs/silistack (NEW — Wave 2 Umbrella)    |
      | Pinned layer manifest, DAG docs, end-to-end reproduce scripts,|
      | cross-repo 3x -I CI smoke suite, HF Flagships mapping         |
      +---------------------------------------------------------------+
```

---

## 2. Live Audit of Existing Public `Moissanite-Labs` Stack Repositories (`isPrivate == false`)

All `13` repositories below were audited live via `gh repo view` / `gh api` (`isPrivate == false` verified on every entry; private repos `n001`, `mettle`, `mlx`, `[REDACTED_SECRET:private_org_ref]`, `[REDACTED_SECRET:private_org_ref]`, `siliconcordat-site` remain strictly excluded).

| Repository | Live `isPrivate` / License / Default | Current Live State (`main` + Open PRs / Issues) | Exact Stack Role & Boundary | Action (`Wave`) |
|---|---|---|---|---|
| **`siliquant`** | `false` / `Apache-2.0` / `main` | `bounds/`, `perm/`, `lattice/`, `shape/`, `persist/`, `harness/`, `experiments/`, `notes/`, `checks/`; `11` open PRs (`#67, #97, #98, #100, #101, #103, #116, #118, #126, #127, #128`), open issues (`#72, #77, #122, #123, #125`). | **Quantization theory, codecs & packers.** Must land `#100` (`siliquant-hf-v1`), `G1..G4` gauges, `MXFP8`, `Sloane Had.16.3`, pure-$\mathbb{Q}$ Pareto BPW, `.slqi`/`.slgb`/`.slqw` wire specs, `SECDED`/`IRIS`. | **SYNC EXISTING (`Wave 2`)** |
| **`silikernels`** | `false` / `Apache-2.0` / `main` | `cuda/sm86/` (`qwen25`, `aletheion`, `holosphere`, `rtx3080_*`, `sm86_*`), `cpu/avx512/`, `cpu/avx2/`, `cpu/rapl/`, `lean/`, `receipts/`, `verify/`; `5` open PRs (`#1, #6, #12, #14, #15`), open issues (`#5, #7, #9, #11, #13`). | **Hand-written & PTX/AVX-512 silicon kernels.** Sync `<=48`-reg `0`-spill `dp4a22`, `IMMA K=64`, `Split-K BF16`, `0`-ULP `tree_reduce`, hoisted `256 B` Woodbury, `i9 AVX-512 B*=2` `SWAR127`, `.so`+bench SASS gate. | **SYNC EXISTING (`Wave 2`)** |
| **`holoemit`** | `false` / `Apache-2.0` / `main` | `lean/` (`IR`, `RegAlloc`, `EmitPTX`, `EmitAVX512`, `Proofs`, `AxiomAudit`, `24` pure-`Init` theorems), `verify_holoemit.py`, `tests/`; PR `#2` (Pages), issue `#1`. | **Formally verified pure-`Init` Lean 4.36.0 zero-spill codegen.** Extend verified emitter for `tree_reduce_128`, `SWAR127` `[1..127]`, and `dp4a22` radix-128 bounds. | **SYNC EXISTING (`Wave 2`)** |
| **`holosphere`** | `false` / `Apache-2.0` / `main` | `holosphere/` (`geometry/`, `kernels/`, `models/`, `barrington_su2`, `e2e_engine`, `e2e_inference`), `lean/` (`36` proofs), `tests/`; `6` open PRs (`#5, #7, #15, #16, #17, #19`), issues (`#2, #9, #11, #13, #14`). | **Geometric $SU(2) \cong S^3$ architecture & Lean formalizations.** Owns quaternion transport, Hillis-Steele holonomy, Hopf/Beltrami/Bingham, Monarch-2 + `HoloSphere-V5` (`#19`), `LoopCDStrang` Lean certs (`#17`). **Distinct from `sililoop`!** | **SYNC EXISTING (`Wave 2`)** |
| **`silisense`** | `false` / `MIT` / `main` | `silisense/` (`airlock`, `frame64`, `lenses`, `governor`, `autotuner`, `razor`, `holosphere_bridge`, `benchmarks/`), `include/razor_abi_4byte_sys.h`, `tests/`; `4` open PRs (`#4, #6, #8, #10`), issues (`#1, #3, #7, #9`). | **Telemetry, physics metrology, resource guard & serving contracts.** Sync PR `#8` (`contention.py`), NVML 4-field energy/thermal profiler + disclaimer, `host_resource_guard` (`flock`+PSI+GPU), and micro-budget harness. | **SYNC EXISTING (`Wave 2`)** |
| **`siliqwen`** | `false` / `Apache-2.0` / `main` | `siliqwen/` (`quant`, `gauges`, `mxfp8`, `hoist`, `es_piwl`, `specdec`, `canonical_reduce`, `sililoop`, `modeling_siliquant`, `configuration_siliquant`), `kernels/`, `tests/`; `0` open PRs, issue `#1`. | **Flagship Runtime (`Qwen2.5-1.5B` -> `ahrazzle/SiliQwen-1.0`).** Currently embeds copies of quant, ES, hoist, and loop modules; refactor in Wave 2 to import `siliquant`, `silitrain`, `sililoop`, `silikernels`. | **SYNC/REFACTOR (`Wave 2`)** |
| **`siligemma`** | `false` / `Apache-2.0` / `main` | `main` + `stage2-33kernel-v1.0` (`kernels/siligemma_*.{hpp,cu}`, `tools/pack_siligemma_formb.py`, `tools/slgb_cpu_worker.cpp`, `tests/`); `0` open PRs, issue `#1`. *(Active V2 WIP by sibling worker — DO NOT touch.)* | **Flagship Runtime (`Gemma-4-E2B-it` -> `ahrazzle/SiliGemma-1.0`/`2.0`).** Refactor post-V2-freeze to depend on `silitok` (`bos=2`/CPU-PLE), `siliquant`, `silikernels`, `sililoop`, `silitrain`. | **POST-V2 SYNC (`Wave 2`)** |
| **`silqing`** | `false` / `Apache-2.0` / `main` | `silqing_*.{c,hpp,cu,cuh}`, `verify_silqing.py`, `tests/`, `docs/V1_BENCHMARK_RECEIPT.json`, open PR `#2` (`silqing-v2` + `codeql.yml`), issue `#1`. | **Flagship Runtime (`Inkling-2-Mini` -> `ahrazzle/Silqing`).** Currently bundles `LoopCD-Hidden`, `ClassLRU`, `Riccati-Cayley`, `SWAR127`, `.slqi` loader, and eval harness; Wave 2 consumes shared layers. | **POST-R2 SYNC (`Wave 2`)** |
| **`weft`** | `false` / `Apache-2.0` / `main` | `docs/` (`I1-frame64`, `I3-invariant-gate`, `I4-shared-memory`, program & corpus), `papers/` (`00`..`03` + `e15`); `7` open PRs (`#171, #173, #180..182, #239, #240`). | **Checked self-adaptation theory & interface specs (`I1/I3/I4`).** Cross-link `silitrain` bounded rollback (`OODClamp`, `FT-PIWL`, `S97` nullspace) & `silisense` `frame64` back to `weft` invariants. | **CROSS-LINK (`Wave 2`)** |
| **`weft-loom`** | `false` / `Apache-2.0` / `main` | Research experimentation hub & `archive/razi-cells-exp-2026-11/`; `10` open PRs (`#25, #27, #29, #36, #38, #42, #44, #46, #47, #48`). | **Experimental records & cellular substrate archive.** Receives repair-signal / sign-lineage / pilot records (`#44`, `#46`); keep separate from production `silitrain` runtime. | **KEEP RESEARCH ONLY** |
| **`warp-drive`** | `false` / `NOASSERTION` / `main` | `src/warp_modeld/`, `schemas/`, `blueprints/`, `studies/` (`bounded-controller`, `gram-cert`, `latent-lattice`, `reinforce-zero-tii`), `experiments/`; `11` open PRs (`#11, #20, #36, #38, #41..43, #60..63`). | **Bounded controller daemon & Cerebras verification harness.** Add explicit `Apache-2.0` `LICENSE` if aligned, keep adapter-mount / ledger / Cerebras orchestration separate from `silitrain`. | **KEEP / LICENSE CHECK** |
| **`ml-os`** | `false` / `NOASSERTION` / `main` | `src/ml_os/` (`adapt`, `cli`, `compiler`, `gpu_lease`, `probe`, `stamp_run`), `blueprints/ux582hs-rtx3080-8gb/`, `profiles/`, `tests/`; open PR `#6`. | **Workstation OS, thermal profiles, `gpu_lease`, `stamp_run`.** Integrates cleanly below `silisense` (`host_resource_guard` + `mlos` Zone-B lease); fix missing SPDX license + PR `#6`. | **SYNC/LICENSE (`Wave 2`)** |
| **`fractal-neural-synthesis`** | `false` / `NOASSERTION` / `master` | Procedural weight synthesis papers, `arxiv/`, `benchmarks/werr_multilayer_sieve_synthesis.py`, `blackhole_v3_package/`. | **Zero-storage procedural synthesis & SU(2) transport research.** Standalone research sibling; no code duplication with `silitrain`/`siliquant`. | **KEEP STANDALONE** |

*(Confirmed live via `gh repo view`: `silitrain`, `silitok`, `sililoop`, and `silistack` did NOT exist under `Moissanite-Labs` prior to this extraction.)*

---

## 3. Stranded `$HOME/Projects/expedition/` Inventory & Component Mapping

Every stranded component in `$HOME/Projects/expedition/track-s167..s186b`, `tools/`, and `publish/` maps to exactly one target repository below (zero overlap):

| Source Path (`$HOME/Projects/expedition/...`) | Verified Proprietary Capabilities Currently Stranded | Target Repo | Action |
|---|---|---|---|
| `track-s175b*`, `track-s175c*`, `track-s175d*`, `track-s175e*`, `track-s175f*` (`*_lora_es*.py`, `*_midstack_scale.py`, `*_qwen_finale.py`) | Subspace-locked `LoRA-ES` (`0 B` backprop), `L10..23` mid-stack band (`126.6%` retention), multi-step horizon scaling, `+0 B` in-loop `FT_PIWL` (`check_a16_syndrome`, tangential strip, anti-windup), `OODClamp`, `Countdown`/`GSM8K`/`WT2` verifiers | **`Moissanite-Labs/silitrain`** | **EXTRACTED (Wave 1)** |
| `track-s179-lora-a16-tomography/` (`s179_cpu_tomography_prep.py`, `s179_gpu_tomography.py`, `MECHANISM_PREP.md`) | Layer curvature & attention-needle tomography (`21..22` rank-$\le 3$ needles), edge-vs-midstack ablation, `Block-H4` vs Voronoi diagnosis | **`silitrain` + `siliquant`** | `eval_harness`/tomography hooks -> `silitrain`; needle/gauge packing -> `siliquant` |
| `track-s180*`, `track-s180b*`, `track-s180c*` (`silinative_a16_lora4_sm86.cu`, `s180b_silinative_bench.cu`, `s180c_hoist_bench.cu`, `verify_s180*.py`) | `G-ALIGN-1/2/3`, hoisted `256 B` (`8x8`) Cayley-Woodbury constant buffer `c_wb_inv_256b`, `48`-reg `0`-spill hoisted `u[4]` `dp4a`/`fp32` GEMV, `30 kHz` PLC `ScanCycle`/`SafeHalt`, static `CUDA Graph` arena | **`silikernels` + `holosphere` + `silitrain`** | `sm_86` kernels -> `silikernels`; `SU(2)`/`G-ALIGN-2` geometry -> `holosphere`; hoisted Woodbury ES steering -> `silitrain` |
| `track-s181-golden-polytopes-s1/` (`s181_golden_polytopes.py`) | Exact $\mathbb{Q}(\sqrt{5})$ $2I \subset S^3$ (`11`-design) & $D_4$ (`5`-design) polytopes, `Plastic_PhiD_QMC` ($x^{d+1}-x-1=0$) ES perturbation variance reduction | **`silitrain` + `siliquant`** | `Plastic_PhiD_QMC` + $D_4$ ES pairs -> **`silitrain`**; polytope/ball design studies -> `siliquant` |
| `track-s182-gemma4-siliquant-s1/`, `track-s182b*` (`s182b_gemma4_deep_opt.py`, `s182b2_gemma4_bos_fix.py`, `s182b3_gemma4_kv_sanctuary.py`, `s182b4_gemma4_forma_final.py`) | `bos=2` `-6.453 nat` missing-BOS guard (`assert_sequence_has_bos`, `tokenize_wt2_windows_with_bos`), CPU-pinned `PLE` module (`make_cpu_pinned_ple_module`), `L0..9` `1.266x` hoist, `H1` (`46` linears, `d=638,976`) KV-hub, `H2` calm-valve `valve_sigma=0.0005` (`84` tensors / `107,534` FP32 params), `OODClamp` | **`silitok` + `silitrain` + `siligemma`** | `bos=2`/CPU-PLE -> **`silitok`** (Wave 2); hoist/`H1`/`H2`/valves/OODClamp -> **`silitrain`** (Wave 1); model binaries/runtime -> `siligemma` |
| `track-s182c*`, `track-s182f*`, `track-s182g*` (`s182f_siliqwen_v1.py`, `s182g_siliqwen_push.py`, `QWEN_REVERSE_FUNCTOR_SILIQWEN.md`) | `G1..G4` exact zero-drift gauge group (`BF16`-exact RMSNorm folding, half-split RoPE, $H_{128}$ + axis `o_proj`), `L0/L27` `MXFP8` cliff protection, `L0..9` `1.564x` prefix hoist, `L10..26` `51` linears + `87,040` native `BF16` valves, gauge-scaled `FT_PIWL`, `coarse_kl_top_tail` | **`siliquant` + `silitrain` + `siliqwen`** | `G1..G4` + `MXFP8` + `QuadLPT` -> **`siliquant`**; `1.564x` hoist + `87K` native valves + `FT_PIWL` -> **`silitrain`** (Wave 1) |
| `track-s182d-siliqwen-loop/` (`DESIGN_S182D_SILILOOP.md`, plus `siliqwen/siliqwen/sililoop.py`) | Closed 3-way functor `(Qwen2.5, Gemma-4, Inkling-2)`, `L12..18` `SiliLoop` & Gemma `L25..33` `0 B`-KV loop spec, `O(1)` 1-pass frame collapse, `rho < 0.6180`, `G_3(rho) <= 2` | **`sililoop`** | **Extract to `Moissanite-Labs/sililoop` (`Wave 2`)** |
| `track-s183*` (`s183b_inkling2_stream_quant.py`, `s183c_inkling2_forma.py`, `s183d_inkling2_forma_s2.py`) | Streaming `NVFP4`/`MXFP8` -> `A_16` GPU packer (`_A16ChunkAccumulator`), `[6..17]` `168`-tensor loop ES (`0` bulk experts touched), `HoistedInkling2Suffix` (`1.345x` / `~1.35x`), `LOO-ROLL`, `FP-Solve` QR nullspace (`<= 1e-7`), `HYST_2` Kirchhoff cache simulator, `NvmlEnergyMonitor`, `Countdown`/`GSM8K` AST/Fraction harness | **`siliquant` + `silitrain` + `sililoop` + `silisense`** | Streaming packer -> `siliquant`; `168`-tensor loop ES/`LOO-ROLL`/`FP-Solve`/`Eval` -> **`silitrain`** (Wave 1); `HYST_2` -> `sililoop`; `NvmlEnergyMonitor` -> `silisense` |
| `track-s184*`, `track-s184b*` (`siligemma_*.{cu,hpp}`, `verify_s184*.py`) | `3`-limb radix-128 `dp4a22`, `B=16` FP16-pair `mma.m16n8k16`, fused GeGLU+H4+q22, `0 B`-KV `L25..33` `K=2` loop, `.slgb` arena, `host_resource_guard` integration | **`silikernels` + `siliquant` + `sililoop` + `siligemma`** | Kernels -> `silikernels`; `.slgb` codec -> `siliquant`; `0 B`-KV loop -> `sililoop`; engine -> `siligemma` |
| `track-s185*`, `track-s185b*`, `track-s186*`, `track-s186b-silqing-v2-1/` (`silqing_*.{c,hpp,cu,cuh}`, `verify_s186b_silqing.py`) | `IMMA K=64` + `Split-K BF16` Tensor Core, `SWAR127` `[1..127]` checked helper, `AVX-512` `B*=2` pool, `ClassLRU CRF(128)` + `Monna 2^7=128` + Kirchhoff audit, `LoopCD-Hidden` ($h'=h_R+\omega(h_R-h_b)$, `1.000x` FLOPs), Double-GS QR `S97` (`1.93e-7`), Riccati-Cayley `K=4/5` (`rho=0.5600 < 0.618`), `Goodfire d_2027` (`|h|>8*rms` FP32 guard), norm-gated halting, `.so`+bench SASS gate | **`silikernels` + `sililoop` + `silitrain` + `silqing`** | `SWAR127`/`AVX-512`/`IMMA`/`.so` SASS gate -> `silikernels`; `ClassLRU`/`Monna`/`LoopCD-Hidden`/`Goodfire`/Riccati runtime -> **`sililoop`**; `LoopCD`/QR/Riccati/halting calibration -> **`silitrain`** (Wave 1); engine -> `silqing` |
| `publish/siliquant-s74-hf-publisher/`, `publish/silisense-*`, `publish/holosphere-*`, `publish/silikernels-*` | Unmerged staged PR worktrees (`siliquant#100` HF exporter, `silisense#8` `contention.py`, `holosphere#17` `LoopCDStrang` Lean4, `holosphere#19` `HoloSphere-V5`, `silikernels#14/#15`) | Existing repos | Land/merge existing PRs and sync `siliquant`, `silikernels`, `holosphere`, `silisense` |
| `tools/` + `$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py` | `host_resource_guard.py` (`flock`+PSI+GPU idle+`--timeout-seconds`), `NVML` 4-field telemetry + `UNCONTROLLED_LAPTOP_NOT_CLAIMED` | **`silisense`** (guard & telemetry) + `aletheia` (audit) | Extract `host_resource_guard` + `NVML` contract into `silisense` (`Wave 2`) |

---

## 4. Exact Layer Ownership & Module Decomposition (`Zero Duplication`)

### 4.1 `Moissanite-Labs/silitrain` (`NEW` — Shipped in Wave 1 at `$HOME/Projects/silitrain/`)
- **Owns:** Zero-backprop (`0 B` backprop) ES optimization, perturbation manifolds, prefix-hoist caching, functor-adapted valves, calibration-only leakage guards, and deterministic seeded eval harnesses:
  - `silitrain/es_core.py`: Antithetic Rademacher/Gaussian/$D_4$/`Plastic_PhiD_QMC` perturbations, `LOO-ROLL` advantage/gradient estimator, exact prefix-hoist cache engine (`qwen2.5` `1.564x`, `inkling2` `1.345x`, `gemma4` `1.266x`, `0.0` drift), `+0 B` `FT_PIWL` lattice step with anti-windup & tangential radial strip, seeded perturbation & snapshot rollback, cosine schedule.
  - `silitrain/valves.py`: `PRE_NORM` vs `SANDWICH_NORM` functor adapters; `H1` shared-KV hub (`46` linears, `d=638,976`), `H2` calm-valve (`valve_sigma=0.0005` KL damper, `47` linears, `d=572,416`, `84` valve tensors / `107,534` params), `Qwen2.5 L10..26` (`51` linears, `d=1,131,520`, `87,040` native `BF16` valves + gauge multiplier), `[6..17]` `168`-controller full-orbit `Loop-ES` (`0` modified bulk experts).
  - `silitrain/calibration.py`: Fail-closed disjoint calibration/eval split registry + `OODClampController`; `LoopCD-Hidden` ($h' = h_R + \omega(h_R - h_b)$) calibration + outlier guard; Double-GS QR keep-subspace projector (`<= 1e-7` leak) + `FP-Solve` Cholesky nullspace solver; contractive Riccati-Cayley orbit calibration ($\rho < 0.6180$, step ratio `< 1.5`, exit cos `>= 0.75`); norm-gated adaptive halting calibration.
  - `silitrain/eval_harness.py`: `bos` invariant guard (`bos_token_id=2` check), deterministic token-weighted NLL (preventing per-example mean mixing), exact `Fraction`/AST `Countdown` split generator & verifier, `GSM8K` `Fraction` verifier, paired bootstrap & exact sign-flip tests.
  - `silitrain/cli.py`: `silitrain --help`, `silitrain selftest` (pure CPU, `< 50 MiB` RAM, `0` PyTorch required).

### 4.2 `Moissanite-Labs/silitok` (`NEW` — Wave 2 Target)
- **Owns:** Tokenizer safety & streaming embedding I/O contract (shared by `siligemma`, `silqing`, `siliqwen`, `silitrain`, `siliquant`).
- **Planned Modules:**
  - `silitok/bos_guard.py`: `TokenizerBosPolicy`, `assert_sequence_has_bos`, `encode_with_bos` (curing Gemma-4 missing-`bos=2` `-6.453007` ~ `-6.5 nat` collapse), `chat_template` / `eos_token_id` validator, `assert_batch_has_bos`.
  - `silitok/ple_stream.py`: `262K`-vocab CPU-pinned Per-Layer Embedding (`PLE`) host buffer + async ping-pong DMA transfer contract (`make_cpu_pinned_ple_module`, zero GPU VRAM bloat for `4.375 GiB` PLE tables).
  - `silitok/collation.py`: Token-weighted NLL loss masking (`active_tokens` invariant), deterministic sliding-window chunking (`WT2` disjoint window slicer), prompt/completion boundary alignment.
  - `silitok/cli.py`: `silitok verify <tokenizer_dir>` + `silitok selftest`.

### 4.3 `Moissanite-Labs/sililoop` (`NEW` — Wave 2 Target) vs `Moissanite-Labs/holosphere`
- **Explicit Architectural Boundary:**
  - **`holosphere` owns:** Intrinsic $SU(2) \cong S^3$ quaternion geometric transformers (`Cayley-SU(2)` register transport, associative Hillis-Steele holonomy scan, non-Abelian adjoint, Hopf/$S^3$/Beltrami/Bingham/Monarch-2, and pure-`Init` Lean 4 `HoloSphere*` + `LoopCDStrang` theorems).
  - **`sililoop` owns:** Reusable Transformer-level recurrent dynamics, stability dampers, outlier protection, and heterogeneous MoE caching for quantized pretrained LLMs (`Inkling-2-Mini`, `Gemma-4 Form B`, `Qwen2.5 SiliLoop`):
    - `sililoop/zero_kv_loop.py`: `0 B`-KV upper-layer loop (`Gemma-4 L25..33` reusing `shared_KV_{13,14}`), `SiliLoop` mid-stack (`L12..18`), `P223c` `O(1)` 1-pass frame collapse (`2` static/rotating frames across arbitrary $K$).
    - `sililoop/loopcd.py`: `LoopCD-Hidden` pre-coda extrapolation ($h' = h_R + \omega(h_R - h_b)$, `1.000x` FLOPs) + `Goodfire`-style outlier-channel `FP32` guard (`|h_i| > 8 * rms` protection for `d_2027` `38.34x` & Gemma outlier channels).
    - `sililoop/riccati_halting.py`: Double-GS QR keep-subspace projector (`Q_keep`, `<= 1e-7` leak), contractive Riccati-Cayley orbit damper ($\rho < (\sqrt{5}-1)/2 \approx 0.6180$, $G_3 \le 2$), and norm-gated adaptive halting (`tau_res`, `tau_cos`).
    - `sililoop/moe_cache.py`: `HYST_2` (`MIN_ONTIME`, `theta_hi`) + `ClassLRU(CRF=128)` (`8`-tier `age_steps >> 6`, `128`-bit `cpu_share` 1-hit cold filter) + `Monna 2^7 = 128` dyadic ultrametric slabs + `W_router` top-2 lookahead prefetch + non-tautological physical Kirchhoff conservation audit (`verify_hyst2_kirchhoff_invariants`).
    - `sililoop/csrc/`: Portable C++20/CUDA headers extracted from `silqing_arena.hpp` / `siligemma_arena.hpp` for runtime parity.

### 4.4 `Moissanite-Labs/siliquant` (`SYNC EXISTING` — Wave 2 Target)
- **Already Live on `main`:** Exact combinatorics & shape bounds (`bounds/`, `perm/`, `lattice/`, `shape/`, `persist/`, `harness/`, `notes/`, `checks/`).
- **Exact Sync Targets (Merge Open PRs + Port Stranded S182..S186 Code):**
  1. Land PR `#100` (`siliquant-hf-v1` codec/exporter) + `#118`/`#101`/`#103`/`#126..#128`.
  2. Add `siliquant/codecs/`: `A_16` stratified lattice (`R^2=5213`/`651`), `G1..G4` zero-drift gauges (`BF16` norm folding, half-split RoPE, $O(128)$ WHT + axis `o_proj`), `QuadLPT-SharedNorm` (`colscale_fp32_bits` + `perm_in`), `L0/L27` / exit `MXFP8`, `Sloane Had.16.3` minimax rotation, pure-$\mathbb{Q}$ `#15550` Pareto-Lagrangian BPW optimizer, GPU streaming packer (`_A16ChunkAccumulator`, `NVFP4`/`MXFP8` -> `A_16`), `.slqi`/`.slgb`/`.slqw` wire specifications, and `[16, 11, 4]` `SECDED` + `IRIS` verification.

### 4.5 `Moissanite-Labs/silikernels` + `Moissanite-Labs/holoemit` (`SYNC EXISTING` — Wave 2 Targets)
- **Already Live:** `silikernels` (`cuda/sm86/`, `cpu/avx512/`, `cpu/avx2/`, `cpu/rapl/`, `lean/`, `receipts/`, PRs `#12, #14, #15`) and `holoemit` (`lean/HoloEmit/*.lean`, `24` pure-`Init` Lean 4.36.0 proofs).
- **Exact Sync Targets:**
  - `silikernels`: Add `sm_86` `<=48`-reg `0`-spill `0`-`LDL/STL` kernels: 3-limb radix-128 `dp4a22`, `IMMA K=64` + `Split-K BF16` `mma.sync.m16n8k16`, `0`-ULP `tree_reduce_128_sm86` (`0xbe71fa60`), hoisted `256 B` (`8x8`) Woodbury (`c_wb_inv_256b`), fused GeGLU+H4+q22, `i9 AVX-512 B*=2` hybrid pool + `[1..127]` checked `SWAR127`, `CUDA Graph` decode primitives, and the `.so` + bench `ptxas`/`cuobjdump --dump-sass` (`LDL=0/STL=0`) automated `Makefile` gate (`CYA-GAP-03` safe).
  - `holoemit`: Add Lean 4.36.0 pure-`Init` constructive proofs for `tree_reduce_128`, `SWAR127` `[1..127]` carry-free negation, and `dp4a22` 3-limb bounds.

### 4.6 `Moissanite-Labs/silisense` (`SYNC EXISTING` — Wave 2 Target)
- **Already Live:** Pure-stdlib `airlock.py`, `frame64.py`, `lenses.py`, `governor.py`, `autotuner.py`, `razor.py`, `holosphere_bridge.py` (`include/razor_abi_4byte_sys.h`, PR `#8` `contention.py`).
- **Exact Sync Targets:**
  1. Land PR `#8` (`HostContentionSentinel`) & close open review follow-ups (`#3, #7, #9`).
  2. Add `silisense/nvml_profiler.py`: Standardized 4-field NVML energy/thermal profiler (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`, `start_c`/`peak_c`/`end_c`, `UNCONTROLLED_LAPTOP_NOT_CLAIMED` + mandatory disclaimer, fail-closed init/sample/energy guards).
  3. Add `silisense/resource_guard.py`: Extract `host_resource_guard` (`flock` + `/proc/meminfo` `MemAvailable` + `/proc/pressure/memory` PSI + competing loader PID check + GPU idle `< 300 MiB` + `--timeout-seconds` + `ALETHEIA_RESOURCE_GUARD_ACTIVE=1`), cleanly layering over `ml-os` `gpu_lease`/`stamp_run`.
  4. Add `silisense/serving_contract.py`: Pre-teardown atomic verdict/receipt writer, `micro_budget` contract, and `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) R4 test harness.

### 4.7 `Moissanite-Labs/silistack` (`NEW` — Wave 2 Umbrella & Reproducibility Repo)
- **Owns:** Top-level DAG architecture doc, pinned layer dependency lock (`manifest.lock.json` pinning exact git SHAs of `silitok`, `siliquant`, `silikernels`, `holoemit`, `sililoop`, `holosphere`, `silitrain`, `silisense`, and runtime packages `siliqwen`, `siligemma`, `silqing`), reproducible CLI pipeline (`raw weights -> silitok -> siliquant -> silikernels -> sililoop/holosphere -> silitrain -> silisense -> {siliqwen, siligemma, silqing}`), cross-repo CPU `3x -I` integration test suite, and live Hugging Face `SiliQuant Flagships` mapping (`ahrazzle/SiliQwen-1.0`, `ahrazzle/SiliGemma-2.0`, `ahrazzle/Silqing`).

---

## 5. Wave-1 & Wave-2 Execution Order (Zero Collisions)

1. **Wave 1 (Completed Here):** Publish `SILISTACK_REPO_ARCHITECTURE_PLAN.md` + build, verify (`3x -I` + `silitrain selftest` + CI `3.11/3.12/3.13` + CodeQL + `aletheia audit-check --safety-scan PASS`), and ship **`Moissanite-Labs/silitrain`** (`isPrivate=false`, `Apache-2.0`, Breakthrough Issue `#1`).
2. **Wave 2A (Foundational New Layers, Parallel CPU-Only):**
   - Extract **`Moissanite-Labs/silitok`** (Wait for sibling `Track S187` / `siligemma` worker clearance before touching shared Gemma-4 consumer imports; extraction from `s182b2..s182b4`, `s183d`, `s186b` is safe and read-only).
   - Extract **`Moissanite-Labs/sililoop`** (boundary verified disjoint from `holosphere`).
3. **Wave 2B (Sync Existing Shared Layer Repos):**
   - **`Moissanite-Labs/siliquant`**: Merge `#100` (`siliquant-hf-v1`) + sync `G1..G4`, `MXFP8`, `Sloane Had.16.3`, `#15550` BPW, `.slqi`/`.slgb`/`.slqw` specs, GPU streaming packer.
   - **`Moissanite-Labs/silikernels` + `holoemit`**: Sync `dp4a22`, `IMMA K=64` + `Split-K BF16`, `tree_reduce_128`, `256 B` Woodbury, `AVX-512 B*=2`, `SWAR127`, `.so`+bench SASS gate, Lean 4 proofs.
   - **`Moissanite-Labs/silisense`**: Land `#8` + sync `nvml_profiler.py`, `resource_guard.py`, `serving_contract.py`.
   - **`Moissanite-Labs/holosphere`**: Land `#17`/`#19` + pin shared interface against `silikernels`/`silisense`/`sililoop`.
4. **Wave 2C (Flagship Sync & Umbrella Release):**
   - Refactor **`siliqwen`**, **`siligemma`** (post-`S187` R2 completion), and **`silqing`** (post-V2 R2 completion) to depend on the published layer packages (`0` duplicated core implementations).
   - Ship **`Moissanite-Labs/silistack`** pinning verified commit SHAs across all layer + flagship repos and linking live Hugging Face `SiliQuant Flagships`.
