# PORTAL SPINORFLOW DIGEST — LPI-438 (`evaccorp/spinorflow`)

Excavation date: 2026-12-31. All raw artifacts in `./raw/` (branches/tags/releases/pulls/issues JSON,
`LICENSE_verbatim.txt`, `README.md`, `COMPILER_SCALE_REVIEW.md`, `repo_inventory.tsv`,
`author_graph/`, `outbound_links.md`, `interpose_spinorflow.json`). Cloned repo in `./repo/`.
Zero edits outside this directory. No GPU runs. No GitHub writes.

---

## 1. Exact Repo Metadata, License, Author Graph, Outbound Links

### 1.1 Repository metadata (gh api + git)
- **Repo**: `evaccorp/spinorflow`, public (`isPrivate=false`), created 2026-12-31T04:07:00Z, pushed 2026-12-31T04:07:35Z, 3 stars, 2 forks.
- **Description**: "Cross-Platform Zero-Overhead Geometric Neural Compiler, Persistent-SMEM PTX / Blackwell sm_120a / AVX-512 & AVX-VNNI Codegen, and Multi-Scale Runtime".
- **Git**: single branch `master` @ `3cb46d2b99c83a5321d8b992242ffe33dbe2439f`; ONE commit total — "Initial commit" by evaccorp <203017041+evaccorp@users.noreply.github.com> at 2026-12-31T03:39:03Z. No tags, no releases, **zero PRs, zero issues** (all raw JSON empty arrays in `raw/`).
- **Size**: 68 files, 3.6 MB, ~63,714 lines across `include/` (C++20/CUDA headers), `tools/` (Python+C++ codegens), `tests/`, `docs/`, `reports/`.

### 1.2 License & quarantine audit (CRITICAL)
`LICENSE` (5,183 B, verbatim in `raw/LICENSE_verbatim.txt`) is **"MIT + NO CLAUDE License (MITNC-1.0)"**,
SPDX `LicenseRef-MITNC-1.0`, GitHub-detected as `other`/NOASSERTION.

Classification: **restrictive / source-available hybrid** — MIT-style permission grant **explicitly
void for "Excluded Parties"**: Anthropic PBC and affiliates, their personnel, and any Anthropic-owned
crawler/training pipeline/evaluation harness/model (Claude, Claude Code, ClaudeBot, etc.). Section 2
is an express **machine-readable opt-out from text and data mining** (cites EU DSM Directive Art. 4(3)),
with no-pass-through (sublicensing to Excluded Parties void) and auto-termination on breach.

Consequences:
- This is **not** an OSI-approved license; GitHub flags NOASSERTION. Redistribution/derivative-use
  rights are encumbered and party-dependent.
- **Clean-room-only mathematical extraction is REQUIRED for any external/public output.** Do not
  copy code, prose, or benchmark tables verbatim into any shared ledger, PR, or publication.
  File:line citations for internal verification (this private scratchpad) are acceptable; external
  reuse should be paraphrased at the operator level only. When in doubt, treat as quarantine.

### 1.3 Author graph — evaccorp public siblings (all `isPrivate=false`, all license "Other" except SLT=NONE)
| Repo | Pushed | Size | Contents (from `raw/author_graph/`) |
|---|---|---|---|
| `spinorflow` | 2026-12-31 | ~0 KB (68 files) | Compiler/runtimes only. **No trainer.** Consumes LLGLAB01/PDEC1/B128/.ctrl1/.mgv3 checkpoints. |
| `spinor_loop_transformer` | 2026-12-29 | 1,008 KB | Just `README.md` + `spinor_loop_transformer.pdf` (1.0 MB). Self-described **"conceptual, LLM-generated working paper"** with explicit DRAFT NOTICE: "Korobochka makes no claims regarding its validity." Source of the LLG-LLM architecture spinorflow compiles. |
| `HexODE` | 2026-12-29 | 6,482 KB | Chiral S²-LLG Hex 11×11 engine + **pure-CUDA trainer + RL self-play** + MoHex-grade solvers + LaTeX monograph. 391 tree entries. |
| `MarsMV4` | 2026-12-25 | 23,361 KB | Native-S² Spinor Othello engine **+ CUDA trainer (AdamW, MP-2S/WSD)** + champion weights + 58 MB dataset. |
| `boardpack` | 2026-12-27 | 3,052 KB | AOT WebGL2/WASM kernel-fusion compiler packaging `.ctrl1`/`.mars` models into single-file HTML board-game apps. |

Diff vs prior reports: the author graph confirms a consistent theme — spinorflow is the **compilation
and inference layer**; the **training** lives in HexODE/MarsMV4 (pure-CUDA trainers), and the
**theoretical justification** is the self-disclaimed LLM-generated spinor_loop_transformer PDF.
No newly pushed updates beyond the dates above.

### 1.4 Outbound links (SOP-18)
**Zero substantive outbound links** in spinorflow (only shields.io badges + SVG namespace).
No Hugging Face, no arXiv/DOI, no external repos/benchmarks. Details in `raw/outbound_links.md`.
No link-graph ancestry to follow; no external validation anchors.

---

## 2. Exact Code-vs-Guide Verification Table (T^0 ground truth)

Method: keyword greps across all 68 files + targeted reading of `include/spinorflow/*.h|.cuh`,
`tools/*.py|cpp`, `docs/`, `reports/`. The repo is an **inference/compiler** codebase: there is no
training loop, no optimizer step, no gradient update anywhere (only analytic "Backprop ..." comments
in `ctrl_spec.h` documenting forward-mode math). ~63.7K lines.

| # | Guide mechanism | Status | Evidence (file:line) |
|---|---|---|---|
| 1 | Pure-physics S²/S³ LLG + **BAOAB** integrator, zero Norm/RoPE/MLP | **PARTIAL / MISLABELED** | LLG *naming* present (20 files), but dynamics are **algebraic Cayley/Möbius maps**, not a time-stepped LLG ODE: `ctrl_gpu_evaluator.cuh:86` "Exact Unchoked S^2 PSL(2,C) Cayley Precession + Mobius Boost"; `ctrl_spec.h:2769` type 11 "SO(3) Cayley-Precession Residual Stream". **BAOAB: 0 occurrences** (no integrator of any kind — no Verlet/leapfrog/RK4/Euler). **RMSNorm present**: `ctrl_gpu_evaluator.cuh:390-391,536` (type 7 hybrid_conv_vit is "Euclidean Pre-RMSNorm"); **RoPE present**: `codegen_llglab_ptx.h:1480-1481` (`k_attn_rope_so63_kv`, RoPE/SO(63)-damped attention modes); **MLP present** (9 files, e.g. SwiGLU in `ctrl_gpu_evaluator.cuh:9-10`). "Zero LayerNorm/RMSNorm/RoPE/MLP" is **false as a repo-wide claim**; only specific layer types (12/13) are norm-free (`ctrl_gpu_evaluator.cuh:22-23`). |
| 2 | Zero-shock isometric embeddings: Seebeck-Faraday (a_h,b_h,theta_h), Polar-Column Extension (u_{:,r}=1), Isometric Head-Prepend | **ABSENT** (except one unrelated use) | Seebeck/Faraday/theta_h/Polar-Column/Head-Prepend: **0 occurrences**. Only "isometric" hits are `codegen_llglab_ptx.h:24,1125` and `fusion_ir.h:1413` — an FP32 "SO(64)^H Procrustes cycle bridge" preserving `||s||==1`, i.e. a rotation, **not** an isometric capacity-expansion embedding. |
| 3 | One-Way Active Channels (`active_new_channels`) | **ABSENT** | 0 occurrences. No channel-activation or expansion logic anywhere. |
| 4 | Whole-system recalibration: Bessel ρ-melt (K_new=ρK_old, I1/I0), D'Alembert L_eq | **ABSENT** | Bessel/bessel/rho-melt/I1/I0/D'Alembert/L_eq: **0 occurrences**. |
| 5 | Topological Hopf Lift (S²→S³), non-Abelian SO(4) Haar heads, S_4×Z_2 percolation | **ABSENT** | Hopf/SO(4)/SO4/Haar: **0 occurrences**. (SO(3) Cayley and SO(64)^H appear, but no Hopf lift or SO(4) Haar sampling.) |
| 6 | External W_mem + .pbkc cartridge + LSH + entity salience α_i + Wang-Isola alignment | **ABSENT** | W_mem/Wmem/pbkc/LSH/salience/Wang/Isola: **0 occurrences**. KV cache is the standard in-GPU ring buffer (`codegen_llglab_ptx.h`), not an external cartridge. |
| 7 | Live expansion triggers (ν_b, K_gap, cap5_long, tens, fp/eq), CUDA-Graph Adaptive-K decode, W8A8 INT8, Differential-LR Birth Schedule | **MOSTLY ABSENT**; CUDA-Graph + INT8 **PRESENT_VERIFIED** | ν_b/K_gap/cap5/Differential-LR/Birth: **0 occurrences** — no expansion triggers, no birth schedule. **CUDA-Graph decode PRESENT**: `codegen_llglab_ptx.h:2167-2175` (`cudaGraphInstantiate/Launch` for autoregressive decode), `ctrl_gpu_evaluator.cuh:1710,1862`; but it is **fixed-K**, not adaptive-K. **W8A8 INT8 PRESENT**: `codegen_avx2_cpp.h:487,592` (`GemmVnniW8A8`), `tools/spinor_codegen_avx2.py:848,1478,3088`; also ROW_I8/NVFP4/FP8 modes in `codegen_llglab_ptx.h`. |
| 8 | ASTRA-08 falsified claims (universal acceleration / Euclidean contraction on spinor_loop_transformer & HexODE) addressed? | **NOT ADDRESSED; claims effectively repeated upstream** | spinorflow itself makes no acceleration/contraction claims about SLT/HexODE (only an honest compiler scale audit, `docs/COMPILER_SCALE_REVIEW.md:4`). But the benchmark claims it compiles come from the **self-disclaimed LLM-generated** `spinor_loop_transformer` PDF and HexODE/MarsMV4 READMEs — i.e. the falsified-claim lineage is **inherited, not revised**. |

**Bottom line**: Of the guide's 8 mechanism groups, only two have any verified code presence
(CUDA-Graph capture/replay; W8A8/INT8/NVFP4 quantization) and both are **standard inference
techniques**, not the guide's novel expansion machinery. The guide's core contribution —
zero-shock isometric capacity expansion with recalibration — has **no implementation on disk**.
This repo is best understood as a high-performance **compiler for checkpoints produced elsewhere**
(HexODE/MarsMV4 trainers), not as the "Guided Capacity Expansion" system itself.

---

## 3. Stage A → Stage B Domain-Stripped Interposition (SOP-19)

Raw JSON: `raw/interpose_spinorflow.json` (schema `aletheia.turn0_interpose.v1`, RAG available).

### 3.1 Domain-stripped operator summary (Stage B)
AOT compiler from pre-trained checkpoint files to zero-spill GPU PTX (sm_80..sm_120a, NVFP4
block-scaled MMA) and AVX2/AVX-512/VNNI C++ headers; sphere/hyperbolic-manifold layer types via
algebraic Cayley/Möbius maps and SO(3)/SO(64) rotation bridges; per-row INT8 + 4-bit quantization;
cache-blocked (MC,NC,KC) tiling; CUDA-graph-captured KV-cache decode; three-regime scale planner
(16 KiB → multi-MB); lock-free batched MCTS + exact bitboard solvers. Inference/compilation only.

### 3.2 Interposition hits (3/7 pillars)
| Pillar | Score | Matched primitives | Target repos |
|---|---|---|---|
| architecture_silicon | **7** | `recurrent_loop_state_transport` (cayley, loop ×2); `hardware_memory_sparsity` (avx, cache, cuda, ptx, spill ×5) | HoloSphere / SiliKernels / HoloEmit / SiliSense |
| optimization_quantization | 1 | `convex_covering_packing` ×1 | SiliQuant / Weft |
| verification_swarm | 1 | `eval_governance_efficiency` ×1 | aletheia |
| bio_connectome / historical_heritage / physical_engineering / pure_math_formal | 0 | — | (incl. **math0 NOT hit** — sphere-manifold/S²→S³/SO(4) vocabulary did not register as an exact-operator match) |

Top RAG hits are Silqing-2.0 bare-metal sm_86/AVX-512 architecture tracks (S232, S186) with
`EXACT_OPERATOR_VERIFIED` gate status.

### 3.3 Law-5 exact-operator transfers vs vocabulary-only non-bridges
- **Real convergences (operator-level)**:
  - Zero-spill persistent-SMEM PTX codegen + autotuned register/SMEM bounds → direct transfer target
    for **HoloSphere/SiliKernels/HoloEmit** (their sm_86/AVX-512 zero-spill programs). The
    `schedule_autotuner.h` Pareto sweep over `(tile_k, smem_swizzle, cmem_split, regs)` is an
    exact-operator match to silicon co-design, not vocabulary.
  - CUDA-Graph capture/replay decode + KV-cache ring buffer → matches recurring-loop-state-transport
    primitive; potential transfer to **ClockGate/certified-stopping** style fixed-cost decode.
  - W8A8 VNNI + NVFP4 block-scaled MMA emission → exact-operator overlap with **SiliQuant/Weft**
    quantization pillar (weft-loom#96/kernels#103 territory).
- **Obstructions / non-bridges**:
  - The guide's signature operators (isometric expansion embeddings, Bessel ρ-melt, Hopf lift,
    SO(4) Haar heads, W_mem/.pbkc/LSH external memory, birth schedules) are **absent from the
    code**, so they cannot bridge to `n0sys` typed-graph closure, **ASTRA-76 context subtraction**,
    **ASTRA-77 pairwise-blindness**, or **Door 62** graph-damping — there is nothing exact to
    transfer. Any mapping of those would be vocabulary-only.
  - **math0 pure-math pillar was NOT hit**: the S²/S³ manifold content here is compiled away into
    algebraic maps; no formal verification (Lean/etc.) of the manifold math exists in-repo.

---

## 4. Steelmanned Falsifiable Verification Experiments + Kill Gates (follow-up strike)

Strict H4: ML/inference verification goes to `gpt-6.3-astra` / `mistral-5-0-flash`, NEVER Claude.

1. **Compiler parity audit (CPU-only, rational/exact).** Build `tests/test_llglab_v3_compiler.cpp`
   and `test_unified_ir_and_scale.cpp` with `make cpu`; verify bit-exact FP32 golden parity of the
   Cayley/Möbius emission vs the reference oracle in `spinor_ir.h`/`mobius_ir.h`. *Kill gate:* any
   non-bit-exact divergence > 0 ULP on the FP32 golden path invalidates the "zero-overhead" claim.
2. **Norm-free claim falsification.** Directly test whether layer types 12/13 truly avoid RMSNorm
   while type 7 does not (`ctrl_gpu_evaluator.cuh:390-391` vs `:22-23`). *Kill gate:* if any
   "norm-free" type emits an RMSNorm kernel, the pure-physics marketing claim is falsified.
3. **Zero-spill verification on real hardware.** Requires sm_89/sm_120a; run `ptxas -v` stats via
   `make gpu CUDA_ARCH=sm_120a` and check the `reports/ptx_fusion_bench_v2.json` pattern
   (`REGISTER_SPILL` rejects are already present in-repo, showing the gate works). *Kill gate:* any
   emitted kernel with spills on the target arch breaks the central claim. (Not run here — no GPU.)
4. **Guide-mechanism existence proof (cheap, decisive).** The strongest follow-up question is not
   about this repo but about the guide itself: produce the `.pbkc` cartridge / `active_new_channels`
   / Bessel ρ-melt implementation **in any evaccorp repo**. Current grep evidence says it does not
   exist publicly. *Kill gate:* if a follow-up strike cannot locate the expansion machinery in any
   public evaccorp repo, the "Guided Capacity Expansion Guide" should be reclassified as
   **specification-only / unimplemented**.
5. **Lineage audit of benchmark claims.** The bpc/Elo numbers spinorflow compiles trace to an
   LLM-generated draft PDF (`spinor_loop_transformer`) whose author disclaims validity. *Kill gate:*
   any downstream use of those numbers in our ledgers without independent reproduction should be
   blocked (ties to ASTRA-08 falsification history).

---

## 5. Ready-to-append LPI-438 ledger block (10 lines)

```text
LPI-438 | evaccorp/spinorflow @3cb46d2b (2026-12-31, single initial commit, master only, 0 PR/0 issue) | License MITNC-1.0 "MIT+NO CLAUDE" = restrictive source-available, NOASSERTION, explicit TDM opt-out + Anthropic exclusion -> CLEAN-ROOM-ONLY extraction for external outputs | 68 files ~63.7K LOC C++20/CUDA/Python compiler+inferencer; NO trainer, NO training loop | Code-vs-guide: of 8 mechanism groups only CUDA-Graph decode (codegen_llglab_ptx.h:2167-2175) and W8A8/INT8/NVFP4 quantization (codegen_avx2_cpp.h:592) PRESENT_VERIFIED; BAOAB, Seebeck-Faraday, Polar-Column, active_new_channels, Bessel rho-melt, Hopf/SO(4) Haar, W_mem/.pbkc/LSH, birth schedule all ABSENT (0 grep hits) | "zero RMSNorm/RoPE/MLP" claim FALSE repo-wide (RMSNorm ctrl_gpu_evaluator.cuh:390, RoPE :1480) - only layer types 12/13 norm-free | Guide's isometric capacity-expansion core = specification-only, unimplemented in any public evaccorp repo | Author graph: spinor_loop_transformer = LLM-generated draft PDF w/ validity disclaimer (claim lineage tainted, ASTRA-08 not revised); HexODE/MarsMV4 hold the actual CUDA trainers; boardpack = WASM packager | Zero outbound links (SOP-18 empty) | Interposition 3/7 pillars: architecture_silicon score 7 (zero-spill PTX/AVX autotuner = exact-operator match to HoloSphere/SiliKernels), quantization + verification weak; math0 NOT hit | Next strike: CPU-only bit-exact parity + norm-free falsification tests; kill gate = locate expansion machinery publicly or reclassify guide as spec-only; H4: verification via gpt-6.3-astra/mistral-5-0-flash, never Claude
```
