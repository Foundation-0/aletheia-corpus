# `LPI-122` / `SOP-26` Org-Repo Taxonomy Migration Manifest (`Foundation-0/f0#95..#106`)

> **Status:** `STAGED_AWAITING_PI_CHOICE` (`2026-12-16`, Cycle 99, `#7866`). **ZERO GitHub PRs were closed, edited, or mutated.**
> **Fail-Closed Prevention Gate:** `tools/org_repo_router_gate.py` (`rc=0` PASS / `rc=2` BLOCKED, `3x -I/-O/-W` bit-exact, `0` bare asserts, `aletheia audit-check --safety-scan PASS`).

## 1. Root Cause (`LPI-122`)

During the high-velocity Math $\to$ ML wave (`LPI-120`–`LPI-121`), workers defaulted to `Foundation-0/f0` for standalone exact-operator studies (`f0#95..#106`) because `f0` had an existing `studies/` tree and fast site CI — violating PI repository taxonomy:

| Org / Repo | Canonical Mandate | Allowed Payloads | Blocked Payloads (`rc=2`) |
| :--- | :--- | :--- | :--- |
| **`Foundation-0/f0`** | **Mapping / Index ONLY** | `INDEX.md`, `catalog.json`, map stubs, cross-link registries | Study/code/verifier dumps (`studies/*`, `*.py`, `*.lean`, AI/ML, silicon) |
| **`Foundation-0/silic0n`** | **Silicon / Hardware / Compute Tech** | IEEE-754 arithmetic/FMA substrate, RTL/ASIC/FPGA, SRAM/HBM/carry chains, chip/wafer compute tech | Model-level AI/ML studies (KV serving, MoE, LoRA/TIES, spec-decode, RL) |
| **`Moissanite-Labs/*`** | **AI Lab (ALL AI/ML-specific studies & code)** | Quantization (`siliquant`), interp/adapters/consolidation/looped-LM (`transverse-interp`), GPU kernels (`silikernels`), `hone`, `holosphere` | Pure math, historical heritage, power grids, photonic/device hardware |
| **`Foundation-0/*`** (other) | **STEM Frontier Science Org** | Pure math (`math0`, `quotient-lp-bounds`, `gfq-codes`, `incentre-lattices`, `point-charges`, `continuum`, `bi0`), historical math-physics (`bayt-al-hikma`), archive (`ground0`), verifier (`aletheia`, `verge`) | AI/ML studies/code (`-> Moissanite-Labs/*`), silicon HW (`-> silic0n`), applied devices/grid (`-> aska-physical/*`) |
| **`aska-physical/*`** | **Applied Materials / Devices / Grid / Manufacturing** | Power grids (`IEEE 14/30/57/118`), NCS control hardware, photonic MZI/DAC/EP devices (`works`, `optifab`), materials, CAD/fab | AI/ML studies/code, pure math |

## 2. Exact Migration Table (`Foundation-0/f0#95..#106` — `12` Open PRs)

| Current PR (OPEN, Untouched) | Branch & Head SHA | Study Scope | Canonical Target Repo & Path | Paired Production PR | `Foundation-0/f0` Map Stub |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **`f0#95`** | `study/vector4-wilkinson-cliffs` (`1aaa69a0`) | **SPLIT:** (a) IEEE-754 `binary64`/LAPACK storage cliffs & abstaining cert; (b) AC/swing physical grid panel | **(a)** `Foundation-0/silic0n` (`studies/ieee754-wilkinson-cliffs/`) + **(b)** `aska-physical/works` (cross-link `#44`/`#47`) | `works#44`, `works#47` | `entries/wilkinson-cliffs.md` |
| **`f0#96`** | `feat/lowbit-wilkinson-caustic-cliffs` (`88170421`) | Low-bit FP4/FP8/INT2-4 Wilkinson cliffs & INT4 damped target merge (`M2ML-02`) | **`Moissanite-Labs/siliquant`** (`studies/lowbit-wilkinson-caustics/`) *(cross-ref `silic0n` for radix substrate)* | `siliquant#196` | `entries/lowbit-wilkinson-cliffs.md` |
| **`f0#97`** | `feat/simplex-snf-bit-kv-budget` (`027dd5cd`) | SNF digit loss & weighted simplex paged-KV bit-allocation budgets (`M2ML-03`) | **`Moissanite-Labs/siliquant`** (`studies/simplex-snf-kv-budget/`) | `siliquant#196`, `#197` | `entries/simplex-snf-kv-budget.md` |
| **`f0#98`** | `feat/tropical-ternary-cerny-ml-bounds` (`16638706`) | Moving-hull binning, trifference key separation, Černý forgetting (`M2ML-06..08`) | **`Moissanite-Labs/transverse-interp`** (`studies/tropical-ternary-cerny-ml/`) | `transverse-interp#29` | `entries/tropical-ternary-cerny-ml.md` |
| **`f0#99`** | `feat/exact-operator-ml-braids` (`6eaf4d57`) | Replay-error vs positive-pivot exact-operator ML braids (`M2ML` braid) | **`Moissanite-Labs/transverse-interp`** (`studies/exact-operator-ml-braids/`) | `transverse-interp#26`, `#29` | `entries/exact-operator-ml-braids.md` |
| **`f0#100`** | `feat/pd-disagg-tropical-kv` (`04853eaf`) | Prefill-decode disaggregation tropical KV makespan & splits (`M2ML-10`) | **`Moissanite-Labs/siliquant`** (`studies/pd-disagg-tropical-kv/`) | `siliquant#197` | `entries/pd-disagg-tropical-kv.md` |
| **`f0#101`** | `feat/neurips26-exact-operator-audits` (`829f931d`) | Loop-dropout variance, diagonal rotation & bit-allocation audits (`M2ML-11`) | **`Moissanite-Labs/transverse-interp`** (`studies/neurips26-operator-audits/`) | `transverse-interp#28`, `#29`, `siliquant#197` | `entries/neurips26-operator-audits.md` |
| **`f0#102`** | `feat/asym-kv-quant-pd-operator` (`1696e4ee`) | Asymmetric KV quantization & whole-page DP allocation (`M2ML-12`) | **`Moissanite-Labs/siliquant`** (`studies/asym-kv-quant-pd/`) | `siliquant#198` | `entries/asym-kv-quant-pd.md` |
| **`f0#103`** | `feat/weight-edit-quant-commutator` (`1418cfe6`) | Multi-edit Gram, Schur guard, TIES/DARE, quantization commutator & Fréchet (`M2ML-13`) | **`Moissanite-Labs/transverse-interp`** (`studies/weight-edit-commutator/`) | `transverse-interp#30` | `entries/weight-edit-commutator.md` |
| **`f0#104`** | `feat/moe-router-quant-caustics` (`2abe99cf`) | Top-$k$ MoE router quantization caustics & per-row vs FWHT/PCA (`M2ML-14`) | **`Moissanite-Labs/siliquant`** (`studies/moe-router-quant-caustics/`) | `siliquant#199` | `entries/moe-router-quant-caustics.md` |
| **`f0#105`** | `feat/quant-training-newton-schulz` (`4a6070ce`) | Quantized training RTN/SR, Muon Newton-Schulz escape & AdamW underflow (`M2ML-15`) | **`Moissanite-Labs/siliquant`** (`studies/quant-training-newton-schulz/`) | `siliquant#200` | `entries/quant-training-newton-schulz.md` |
| **`f0#106`** | `feat/spec-decode-quant-cliffs` (`87cc9a89`) | Speculative decoding draft quantization TV/greedy cliff & KV DP (`M2ML-16`) | **`Moissanite-Labs/siliquant`** (`studies/spec-decode-quant-cliffs/`) | `siliquant#201` | `entries/spec-decode-quant-cliffs.md` |

## 3. `SOP-26` Options (A Applied; B & C Staged for PI Decision)

- **Option A (Applied Locally Now — Zero GitHub Mutation):** Deployed fail-closed `tools/org_repo_router_gate.py` (`rc=2` on any `f0` study/code dump or cross-org domain mismatch; `26/26` self-test cases `3x -I/-O/-W` bit-exact) + this migration manifest. All future spawns run `org_repo_router_gate.py` pre-PR.
- **Option B (Recommended PI-Approved Clean Migration):** Replay `f0#96..#106` into their canonical `Moissanite-Labs/{siliquant,transverse-interp}` targets (`#95` split into `Foundation-0/silic0n` + `aska-physical/works` cross-link), close `f0#95..#106` with clean pointer comments, and open ONE index-only PR on `Foundation-0/f0` adding the 12 lightweight map stubs (`0` study/code blobs in `f0`).
- **Option C (Grandfather `#95..#106` + Strict Enforcement `#107+` & Optional Plugin Hook):** Keep existing open `f0#95..#106` as pre-`LPI-122` historical PRs (or merge only stubs), enforce `org_repo_router_gate.py` on all `#107+` PRs, and optionally wire `org_repo_router_gate.py` into `aletheia-research` `hooks.json` / `ext_worker_run.py` preflight (preserving `AGENTS.md`/`SKILL.md` `< 24,000 B` caps).
