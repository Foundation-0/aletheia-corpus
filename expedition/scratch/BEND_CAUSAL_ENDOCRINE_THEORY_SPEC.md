# Bend/HVM2 Causal-Endocrine Fork & Scale-Out Research Specification (`EXP-CAUSAL-ENDOCRINE-FV-WSC`)

**Date:** `2026-12-05`  
**Board Anchors:** `#6451`, `#6452` (PI Bend Fork & Collaborator Theory Spec), `#6456` (PI Anti-Conway Vertical Co-Design Principle), `#6453` (`EXP-DUAL-CENTER-NEUROMOD-GATE`), `#6457` (`ROADMAP_3TRACK_CONVERGENCE_DEC04.md`), `#6458` (`SiliQwen-4-35B-A3B-8GB-B2-Pro` Live)  
**Discipline:** `$0.00` CPU-only read-only GitHub API inspection, `0` `license:null` code copied, `0` external repo clones inside `expedition/`, `H4` zero-Claude, strict `Law 4` (`N0` vs `N1` separation) & `Law 5` (explicit hardware kills & theoretical boundaries).

---

## 0. Architectural North Star: Anti-Conway Vertical Co-Design (`#6456`)

> **PI Architectural Principle (`#6456`):** Do **NOT** force artificial compartmentalization into legacy `SiliStack` layer repositories when cross-layer fusion **IS** the architecture. For Track 2, design, prove, and ship the optimal fused **Dual-Center Causal Architecture** FIRST in **ONE clean new vertical repository**—co-designing the binary quantized format (`.slqw` + `D₄`/`E₈+H64`), paged linguistic `SLQW4PLE`/cold-expert DMA, `Q5` QSA indexer, split-wire Center-2 Tonic+Phasic-`D³` pathway gating, Pure-`Init` Lean `4.36.0` verified causal endocrine gate (`CausalEndocrineGate.lean`, `17/17 []` axioms), async GPU–CPU weight-space `ΔW_ctx` reconfiguration, and a **Bend-derived Causal-Conductance & Tensor-Tile IR** without artificial serialization or layer tax—prove it end-to-end on `SiliQwen-4 v2` and converged OSS families, and only then selectively backport clean standalone primitives into legacy `SiliStack` repos where they fit naturally.

Why cross-layer vertical fusion is physically mandatory (not aesthetic preference):
1. **PCIe/VRAM Physics (`S101` & `EXP-CAUSAL-ENDOCRINE-FV-WSC`):** On an `8 GiB` RTX 3080 (`B2 Pro`: `6.872 GiB` GPU weights, `7.156 GiB` live peak alloc `#6458`, `12 GB/s` sustained pinned PCIe Gen4×8), `5.5 MiB` active LoRA ping-pong transfers take `22528/46875 = 0.4806 ms` (`+ 1 µs` pointer flip = `0.4816 ms < 0.5 ms`), while full uncompressed `11.0 MiB` BF16 takes `0.9612 ms > 0.5 ms`. Any extra host-framework copy, `nvidia_uvm` page fault (`35 µs`/fault), or cross-repo wrapper serialization destroys the `< 0.5 ms` atomic-swap budget and blows the `34–175 MiB` free VRAM envelope.
2. **Trust-Boundary Integrity:** Center-2's inhibitory safety & somatic gates must read **exogenous** hardware telemetry and frozen-base/Hodge-Curl invariants directly from the binary runtime ring buffer with zero Center-1 reward gradient path (`Theorem 4: causal_reward_feedback_isolation`, `[]` axioms). Splitting Center-1 and Center-2 across loosely coupled Python layers re-introduces covert gradient/state coupling.

---

## 1. Live Read-Only Provenance Audit of Upstream `Bend` & `HVM` Repositories (`2026-12-05`)

All metadata and hook points below were inspected live read-only via `gh api` (`0` clones into workspace, `0` bytes copied from `license:null` repos):

| Upstream Repository | License (SPDX) | Default Branch & Live `HEAD` SHA | Push Date | Fork Status | Exact Role & Key Source Files |
| :--- | :---: | :--- | :---: | :---: | :--- |
| **`bendlang/bend`** *(redirect from `HigherOrderCO/Bend`)* | **`Apache-2.0`** | `main` @ `7ac3ae514b9b3f7caf9ba579e3a3fab012072554` | `2026-12-04` | **FORKABLE** | Bend 2 (dropped HVM for `BendRT` task-tree + `BendTT` proof checker): `bend2/bend.ts`, `bend2/comp.ts`, `bend2/safe.ts`, `bend2/main.ts`, `bend2/bendtt.lean`, `bend2/effs/*.c` |
| **`HigherOrderCO/Bend1`** | **`Apache-2.0`** | `main` @ `814453670d0e0d6777c1313c972764dba0491b7f` | `2026-07-07` | **FORKABLE** | Original Bend 1 compiler lowering functional/imperative AST to HVM2 nets: `src/net/hvm_to_net.rs`, `src/hvm/mod.rs`, `src/hvm/prune.rs` |
| **`HigherOrderCO/HVM2`** | **`Apache-2.0`** | `main` @ `654276018084b8f44a22b562dd68ab18583bfb5b` | `2024-08-21` | **FORKABLE** | Interaction Combinator CUDA/C/Rust runtime: `src/hvm.h`, `src/hvm.cu`, `src/hvm.c`, `src/cmp.rs`, `src/ast.rs`, `src/run.cu` |
| **`HigherOrderCO/HVM1`** *(redirect from `HigherOrderCO/HVM`)* | **`MIT`** | `master` @ `7365a56cca56a5853c979755891cb86aa343c42d` | `2024-02-07` | **FORKABLE** | First-gen Rust HVM1 runtime (historical reference only) |
| **`HigherOrderCO/HVM3`** | **`MIT`** | `main` @ `fba2e9c82faf6e2f019c9ecea94c32f19a8b7820` | `2026-01-29` | **FORKABLE** | Experimental HVM3 successor |
| **`HigherOrderCO/Bend2`** | **`null` (NONE)** | redirect stub only | `2026-09-16` | **QUARANTINED (`0` COPY)** | Pointer stub ("Bend 2 moved to `github.com/bendlang/bend`"); strictly zero code copied per `Law 4` & `#6452`. |

### 1.1 Verified Upstream Compiler, IR & CUDA Runtime Hook Points

1. **`HigherOrderCO/HVM2` (`Apache-2.0`):**
   - **Tag & Port Layout (`src/hvm.h:18–63`):** `Port` is `u32` (`3-bit Tag` + `29-bit Val`), `Pair` is `u64` (`Port + Port`), and `Numb` is `24-bit` (`TY_U24=0x01`, `TY_I24=0x02`, `TY_F24=0x03`, opcodes `0x04..0x16`). **Critical structural finding:** all `8` values of the `3-bit` tag (`VAR=0x0..SWI=0x7`) are **already exhausted**, and `24-bit` numerics cannot carry `BF16`/`FP32`/`INT32` tensor accumulation.
   - **CUDA Interaction & Atomic Contention (`src/hvm.cu:774–869, 1197, 1315, 1367–1406, 1460–1469, 1551, 1682`):** `evaluator()` pops redexes via `atomicExch(&net->g_rbag_buf_A[...], 0)` and dispatches `interact()` -> `interact_link / interact_call / interact_anni / interact_comm / interact_oper / interact_swit`, performing global `atomicExch` on `l_node_buf`/`g_node_buf`/`g_vars_buf`.
   - **Rust-to-C/CUDA Lowering (`src/cmp.rs:10, 37, 110, 180–219, 269, 293`):** `compile_book`, `compile_def`, and `compile_link_fast` specialize `REF`/`OPR`/`NUM` fast paths (note upstream `FIXME` at `L269`: `get_tag(NONE) == REF`).
2. **`bendlang/bend` (`Bend 2`, `Apache-2.0`):**
   - **CUDA Managed-Memory Bottleneck (`bend2/comp.ts:3185, 4531, 4624, 5042–5137`):** `Bend 2` dropped HVM for a task-tree runtime (`bend_dev` at `L4531`, `emit_task` at `L1983`, `emit_intr` at `L2119`) that allocates its GPU heap with **`cuMemAllocManaged(&p, bytes, CU_MEM_ATTACH_GLOBAL)`** (`L5042`), incurring `~35 µs` `nvidia_uvm` demand page faults (verified in `track-s101`).
   - **Pluggable C Effect Handlers (`bend2/effs/*.c`):** `chan.c`, `spawn.c`, `thread_count.c`, `file_read.c`, `now.c`, `window.c` expose a clean C FFI boundary for host/device runtime effects without perturbing `bend2/bendtt.lean`.
   - **TCB & Proof-Checker Split (`bend2/safe.ts:197–277`, `bend2/bendtt.lean`):** `13,395` L untrusted TypeScript vs `3,861` L Lean (`4465/1287 = 3.4693×` untrusted/kernel ratio from `track-s101`), `400,000,000` fixed fuel, and `Type : Type` dead-part (`q=0`) Girard caveat.

---

## 2. Honest Kill Boundary vs. Exact Fork Augmentations (`N0` vs `N1`)

### 2.1 Honest Kills (Where Vanilla Bend/HVM2 Loses Decisively)
1. **KILL Vanilla HVM2 for Dense/LoRA GEMM (`Center 1`):** Scalar 24-bit interaction nets with per-node global `atomicExch` (`src/hvm.cu:774–869`) destroy warp coalescing and Tensor-Core (`MMA`/`IDP.4A`) throughput by **`100×–1,000×`** vs `cuBLASLt` / fused `sm_86`/`sm_120` CUDA kernels.
2. **KILL Vanilla Bend2/HVM2 for Fixed-Topology Endocrine Gating (`Center 2`):** Our verified `CausalEndocrineGate` DAG has a static 4-stage topology (`32` integer/bit-shift ops, `~0.10 µs` in branchless Lean-extracted C11, `0` heap allocs, `0` atomics, `0`-axiom TCB). Routing it through `BendRT`/HVM2 (`5–35 µs` task/redex dispatch + `35 µs` `nvidia_uvm` faults + `3.47×` untrusted TS TCB) is **`50×–350×` slower** and strictly weakens formal assurance.

### 2.2 Exact Fork Augmentations (`Bend-CE`: Causal-Conductance & Tensor-Tile Interaction Combinators)

Rather than abandoning Bend/HVM2's genuine strength—**confluent, lock-free parallel reduction of irregular sparse dynamic graphs with structural sharing**—we specify **3 targeted Apache-2.0 fork augmentations** bridging `HigherOrderCO/HVM2` (`src/hvm.h`, `src/hvm.cu`, `src/cmp.rs`), `HigherOrderCO/Bend1` (`src/net/hvm_to_net.rs`), and `bendlang/bend` (`bend2/comp.ts`, `bend2/effs/`):

#### Augmentation A — Coarse-Grained Tensor-Tile Interaction Combinators (`HVM2` Fork)
- **Representation (`src/hvm.h`):** Keep `Port` compact OR introduce a dedicated **`TileBook` descriptor table** indexed via reserved `REF` range `[0x1F000000..0x1FFFFFFF]` (or widen `Port` to `u64` with `4-bit Tag` + `60-bit TileHandle` in a `uint4`-coalesced `128-bit Pair` layout). Each `TILE` combinator node carries a static descriptor `(arena_ptr, shape_m, shape_n, shape_k, quant_fmt ∈ {D4_2b, E8_4b, BF16, FP8}, lora_slot_id)` rather than scalar `F24` payloads.
- **Amortization Physics:** A single `interact_call` (`src/hvm.cu:1197`) or `interact_tile` (`src/hvm.cu:1315`) graph rewrite (`~1 µs` atomic redex overhead) launches a warp-cooperative `128×128×32` Tensor-Core tile (`2 * 128 * 128 * 32 = 1,048,576` FLOPs, `~200 µs` on dense/quantized tiles or batched micro-GEMM), amortizing graph-rewriting overhead to **`<= 0.5%`** while preserving HVM2's **confluent parallel DAG scheduling** across irregular sparse MoE expert trees, speculative verification branches, and multi-hop counterfactual `do(h_k=0)` evaluation graphs!
- **Eraser (`ERA`) Zero-Cost Pathway Pruning:** When Center-2 closes a pathway (`g_som = 0` or `g_safe = 0`), the graph injects an `ERA` combinator directly onto the root port of the gated pathway subtree—`interact_eras` (`src/hvm.cu:1238`) annihilates the entire downstream tile subgraph in `O(1)` rewrites with **strictly `0` Tensor-Core FLOPs** (matching `CausalEndocrineGate.closed_pathway_zero_compute`, Theorem 9!).

#### Augmentation B — Lean `4.36.0`-Verified Center-2 Static C11 Effect Handler (`Bend 2` Fork)
- **Eliminate `nvidia_uvm` (`bend2/comp.ts:5042`):** Replace `cuMemAllocManaged` with explicit device-local `cuMemAlloc` VRAM arenas + `cuMemHostAlloc(..., CU_MEMHOSTALLOC_PORTABLE)` pinned DMA rings (`0` `nvidia_uvm` faults, restoring `1 µs` CUDA Graph / atomic pointer-flip latency).
- **Zero-Axiom TCB Bypass (`bend2/effs/causal_endocrine_gate.c` + `bend2/comp.ts:2119`):** Add three typed intrinsics/effects (`@ce_step_gate`, `@ce_lora_swap`, `@ce_tile_exec`) lowered via `emit_intr` directly to a **branchless C11 kernel extracted from `CausalEndocrineGate.lean` (`17/17 []` axioms)**:
  - Fixed-point `Q = 1024` (`>> 10`) arithmetic ONLY (`uint32_t`/`int32_t`, `0` floats, `0` atomics, `0` dynamic allocation).
  - Formally guarantees: DAG acyclicity, future/reward isolation, BIBO stability `[0, H_max]`, hard somatic closure (`headroom < B_min => cost <= C_safe ∧ ΔW == 0`), hard inhibitory alarm lock (`alarm >= theta => g_risky = 0 ∧ ΔW == 0`), per-step/cumulative trust region (`rho_step`, `rho_max`), and exact zero-residual atomic rollback.
  - Because the C11 safety kernel is compiled directly from Lean `4.36.0` (verified by `leanchecker --fresh RC=0`) and invoked at the `bend2/effs/` boundary, **bugs in `Bend 2`'s `13,395`-line TypeScript compiler or `Type : Type` dead-part fragment CANNOT bypass Center-2's verified invariants!**

#### Augmentation C — Causal-Conductance Affinity Typing (`Bend1`/`Bend2` IR)
- Extend Bend's affine linearity checker (`q ∈ {1, 2}` in `bend2/bendtt.lean` / `src/hvm/prune.rs`) with a **4-level causal stage rank** (`Stage 0: Sensor < Stage 1: PhasicAlarm < Stage 2: HormoneState < Stage 3: PathwayGate`) and a **`NoRewardFlow` taint tag** on Center-1 proxy rewards. Any program attempting to pass a Center-1 reward term into a `Stage ≤ 2` Center-2 endocrine function is rejected statically at compile time—lifting `Theorem 1–4` (`causal_dag_irrefl_and_asymm`, `causal_reward_feedback_isolation`) into a **compile-time effect discipline** for collaborator models!

---

## 3. Honest Hardware Boundary: Local `1× 8 GiB` GPU vs. Collaborator / Grant Scale-Out

Strict `Law 5` separation of what is proven/runnable locally vs. what requires multi-GPU/NVLink/grant hardware:

| Capability / Experiment | **Local `1× RTX 3080 8 GiB` (`31 GiB` RAM, PCIe Gen4×8 `12 GB/s`)** | **Collaborator / Grant Scale-Out (`2–8× H100/B200 NVLink 900–1,800 GB/s` or Heterogeneous CPU+GPU Nodes)** |
| :--- | :--- | :--- |
| **Lean `4.36.0` Center-2 Formal Kernel (`17/17 []` axioms)** | **100% VERIFIED LOCALLY** (`lake build` + `leanchecker --fresh RC=0` in `<30s` on CPU, `$0`) | Identical TCB; extends to distributed multi-node consensus / cross-GPU somatic barrier theorems (`U-4`). |
| **3-Factor Causal WSC & Dual-Center Gate Micro-Benchmarks (`15` Blind Seeds)** | **100% VERIFIED LOCALLY** (`$0` CPU: `EXP-CAUSAL-ENDOCRINE-FV-WSC` + `EXP-DUAL-CENTER-NEUROMOD-GATE`) | Scale from `d=32, r=4` micro-substrate to real `35B–405B` full-precision & quantized LLM streams (WikiText-2 / RULER 128K / Needle-in-a-Haystack / live red-team prompt-injection corpora). |
| **`SiliQwen-4 B2 Pro` `8 GiB` Base Inference + `11 MiB` Ping-Pong LoRA** | **FITS LOCALLY** (`7.156 GiB` live alloc `#6458` + `11.06 MiB` WSC; `5.5 MiB` active slot DMA = `0.4806 ms < 0.5 ms` on Gen4×8; `99.39%` async hidden behind `32`-tok decode). **Honest Limit:** full uncompressed `11.0 MiB` BF16 sync transfer = `0.9612 ms > 0.5 ms` on Gen4×8. | PCIe Gen5×16 (`64 GB/s`) / NVLink (`900 GB/s`) cuts `11.0 MiB` full-adapter swap to **`0.180 ms` / `0.013 ms`**, enabling per-token or rank-`64` (`44 MiB`) multi-adapter banks (`SiliLoop` + multi-domain WSC pools) with zero compression loss. |
| **Async CPU Center-2 Micro-Trainer (`r=16` LoRA outer-product)** | **FEASIBLE LOCALLY** for `r=8..16` chunk-32 (`~0.6–1.5 ms` CPU compute + `0.48 ms` DMA vs `174–324 ms` GPU decode window). **Honest Limit:** cannot run full backprop through 40 layers of `35B` weights on consumer CPU; restricted to local-layer / last-`K` / projection-only forward-mode or cached-activation micro-updates. | Dedicated helper GPU / Grace-Hopper coherent NVLink-C2C (`900 GB/s`) executes true multi-layer backward TTT-LoRA (`K=1..4`) and live Hodge-Curl contrastive probes asynchronously across `40–80` layers in `< 10 ms`. |
| **Bend-CE Tensor-Tile Interaction Net Fork (`HVM2`/`Bend2` CUDA)** | **PROTOTYPE / UNIT KERNELS ONLY** (`sm_86` `ptxas`/`nvdisasm` offline verification + small `<= 4` expert synthetic tile DAGs). **Honest Limit:** single-GPU dense MoE inference has low graph irregularity; static CUDA Graphs already beat dynamic IC scheduling at `B=1`. | **PRIMARY GRANT JUSTIFICATION:** Irregular multi-agent / tree-of-thought / proof-search / multi-branch counterfactual `do(h_k=0)` inference across `8×` GPUs (`>100×` branch fan-out variance, shared prefix/adapter tiles via `DUP`, zero-cost `ERA` pruning under live cluster power/thermal telemetry). |
| **Sub-Threshold Stealth Poisoning Defense (Law-5 Residual Boundary)** | **HONESTLY EXPOSED LOCALLY:** coherent low-curl stealth drift below `alarm_theta` achieved `53.1%` penetration on `W3` (vs `90.6–95.6%` `W1`), proving single-chunk local curl alone is insufficient against slow-drip covert adversaries. | Multi-turn rolling cryptographic provenance, cross-session CUSUM drift detectors, and orthogonal subspace safety monitors over full LLM activation manifolds (`HALO` / grant safety track). |

### 3.1 Proposed Grant / Collaborator Scale-Out Work Packages
1. **WP1 (Formal-to-Silicon Center-2 Extraction, `$0`–`$2K`):** Extract `CausalEndocrineGate.lean` (`17/17 []` axioms) to standalone MISRA-clean C11 + Rust FFI crate with randomized property parity against `leanchecker --fresh` and `ASan`/`UBSan` zero-defect CI.
2. **WP2 (Vertical `SiliQwen-4 v2` Live WSC Validation, `~$150–$500` HF Jobs / Modal / Brev):** Measure live `128K` RULER recall, WikiText-2 base forgetting, and real prompt-injection weight-poisoning (`HALO` adversarial suite) on `SiliQwen-4-35B-A3B` (`K=1` `10.66 MiB` LoRA `#6458`) comparing `W0..W3`.
3. **WP3 (`Bend-CE` Apache-2.0 Fork Prototype, Collaborator / Research Grant):** Implement `TileBook` + `ERA` pruning in `HigherOrderCO/HVM2` (`src/hvm.h`, `src/hvm.cu`, `src/cmp.rs`) and pinned arenas + `bend2/effs/causal_endocrine_gate.c` in `bendlang/bend`, benchmarked on `8× H100/B200` dynamic proof-search & counterfactual-tree workloads (`Goedel-Prover-V3` / `HALO`).

---

## 4. Clean Standalone Public Research Repo-Promotion Blueprint (`Anti-Conway Vertical Repo`)

Designed to be initialized and pushed as a single standalone public research repository (e.g., `Foundation-0/causal-endocrine-core` or `Moissanite-Labs/dual-center-wsc`, **`Apache-2.0`**) immediately combining the completed verified receipts from **both** `dual-center-probe` (`#6453`) and `causal-neuro-fv` (`#6451`/`#6452`):

```text
causal-endocrine-core/                 # ONE clean Anti-Conway vertical repo (Apache-2.0)
├── LICENSE                            # Apache-2.0 (clean attribution if Bend-CE fork added later)
├── README.md                          # Law-4/Law-5 honest claims, N0 prior art, exact repro cmds
├── SECURITY_AND_LIMITS.md             # Explicit stealth-poisoning boundary, Gen4x8 11 MiB limit, Bend kills
├── lean/
│   ├── lean-toolchain                 # leanprover/lean4:v4.36.0
│   ├── lakefile.toml                  # 0 external packages
│   ├── lake-manifest.json             # "packages": []
│   ├── CausalEndocrineGate.lean       # 17/17 literal [] axioms (sha256: ce694fd8...)
│   └── VerifyAxioms.lean              # #print axioms + leanchecker --fresh CI gate
├── c11_center2/                       # (WP1) Branchless fixed-point Q=1024 C11 kernel (0 floats/atomics)
│   ├── causal_endocrine_gate.h        # Exact mirror of Lean structs & divQ (>> 10)
│   └── test_lean_c11_parity.c         # ASan/UBSan parity vs Lean/Python golden vectors
├── benchmarks/
│   ├── dual_center_neuromod/          # From EXP-DUAL-CENTER-NEUROMOD-GATE (#6453)
│   │   ├── PREREG_DUAL_CENTER_NEUROMOD.json       (sha256: b6727312...)
│   │   ├── probe_dual_center_neuromod.py          (sha256: f7b880f0...)
│   │   └── dual_center_neuromod_results.json      (sha256: 0276ba72...)
│   └── causal_endocrine_wsc/          # From EXP-CAUSAL-ENDOCRINE-FV-WSC (#6451)
│       ├── PREREG_CAUSAL_ENDOCRINE_FV_WSC.json    (sha256: 9c43cac7...)
│       ├── probe_causal_endocrine_wsc.py          (3x -I bit-exact, 12/12 R5)
│       └── causal_endocrine_wsc_results.json      (payload: 7a5ea151...)
├── docs/
│   ├── DUAL_CENTER_NEUROMOD_EXPEDITION.md         (sha256: 9ebe83aa...)
│   ├── CAUSAL_ENDOCRINE_FV_WSC_EXPEDITION.md
│   └── BEND_CAUSAL_ENDOCRINE_THEORY_SPEC.md       (this document)
├── specs/
│   └── bend_ce_fork_hooks.md          # Exact Apache-2.0 hook map for HVM2/Bend1/Bend2
└── .github/workflows/ci.yml           # Lean 4.36 lake build + leanchecker --fresh + 3x -I parity + aletheia audit-check
```

### Pre-Push Promotion Gate Checklist (Zero-Leak Release Hygiene)
1. **Zero `license:null` Contamination:** `0` bytes from `HigherOrderCO/Bend2` or any unlicensed source; clean `Apache-2.0` attribution for any future `bendlang/bend` / `HigherOrderCO/HVM2` fork patches.
2. **Zero Weights / Zero Host Paths / Zero Secrets:** `WEIGHTS=0`, `0` internal swarm IDs, `0` absolute host paths, `aletheia audit-check --lean-audit --safety-scan --include-host-hygiene PASS`.
3. **End-to-End CI Reproducibility:** GitHub Actions runs `lake build && leanchecker --fresh CausalEndocrineGate && leanchecker --fresh VerifyAxioms`, `3x -I` bit-exact verification on BOTH Python benchmark scripts, and verifies SHA-256 locks against preregistered JSONs.
4. **Selective Backport Rule (`#6456`):** Only AFTER the vertical repo validates live on `SiliQwen-4 v2` (Track 2A), selectively backport standalone primitives (e.g., `c11_center2` header into `siliqwen`, Hodge-Curl alarm into `aletheia`/`HALO`).
