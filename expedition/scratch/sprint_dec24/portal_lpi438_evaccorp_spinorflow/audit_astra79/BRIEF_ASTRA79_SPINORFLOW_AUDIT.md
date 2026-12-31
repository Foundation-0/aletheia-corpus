# ASTRA-79-SPINORFLOW-COMPILER-AUDIT (`LPI-438` — Clean-Room Verification & Exact-Operator Transfer)

## Mission & Strict Clean-Room / License Boundary
Execute an independent, adversarial, **CPU-only** (`CUDA_VISIBLE_DEVICES=""`) mathematical and compiler verification audit of `evaccorp/spinorflow` (already cloned read-only at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi438_evaccorp_spinorflow/repo/`, commit `3cb46d2b99c83a5321d8b992242ffe33dbe2439f`).

**CRITICAL LICENSE BOUNDARY (`MITNC-1.0`):**
`evaccorp/spinorflow` is licensed under `MITNC-1.0` (source-available, non-OSI, party-restricted, TDM opt-out).
- Do **NOT** copy any code or prose verbatim from `./repo/` into any reusable library or external deliverable!
- Your job is **independent mathematical verification, empirical CPU test execution in an isolated `/tmp` build dir (deleted before exit), adversarial bug/claim auditing, and clean-room operator-level architecture synthesis** for our own stack (`SiliKernels` / `HoloEmit` / `Weft` / `SiliQuant` / `kernels#113`).
- Do **NOT** modify anything inside `./repo/` or `./raw/`, and do **NOT** edit `cartography/` or `verification/`.

---

## Primary `T^0` Inputs (Read-Only)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi438_evaccorp_spinorflow/PORTAL_SPINORFLOW_DIGEST.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi438_evaccorp_spinorflow/repo/` (specifically: `docs/COMPILER_SCALE_REVIEW.md`, `include/spinorflow/mobius_fused_ptx.cuh`, `include/spinorflow/fusion_ir.h`, `include/spinorflow/ir.h`, `include/spinorflow/schedule_autotuner.h`, `include/spinorflow/codegen_llglab_ptx.h`, `include/spinorflow/codegen_avx2_cpp.h`, `include/spinorflow/ctrl_gpu_evaluator.cuh`, `include/spinorflow/spinor_ir.h` / `mobius_ir.h`, `reports/ptx_fusion_bench_v2.json`, `tests/*`, `Makefile`)
- Prior `ASTRA-08` audit of `evaccorp/spinor_loop_transformer` & `HexODE` (search `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/` for `ASTRA08_EVACCORP_SPINOR_HEXODE_REPORT.md` if present).

---

## Mandatory 5-Part Audit

### Part 1: Isolated CPU Build & Executable Test Replay
- Copy `./repo/` into an isolated temporary build directory `/tmp/astra79_sf_build`, compile and run the CPU test targets (`Makefile` CPU targets, e.g. `test_llglab_v3_compiler.cpp`, `test_unified_ir_and_scale.cpp`, or whatever CPU unit tests exist in `tests/`).
- Record exact compiler version, commands, exit codes, test counts, warnings, and any build failures/crashes/divergences.
- **Clean up `/tmp/astra79_sf_build` completely before exiting!**

### Part 2: Exact Integer Verification of the `SMEM_CTA` Equation & 3-Regime Planner
- Read `mobius_fused_ptx.cuh::FusedSmemLayout`, `tools/spinor_codegen_ptx.py` (`plan_model_layout`), `ir.h`, and `docs/COMPILER_SCALE_REVIEW.md` Table 2.1.
- Write a **zero-shared-code exact integer Python script** (`verify_smem_and_operators.py`, using `int` and `fractions.Fraction`, `0` floats in exact paths, `0` bare `assert`s) in your workspace (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi438_evaccorp_spinorflow/audit_astra79/`) that:
  1. Independently recomputes the exact byte count `SMEM_CTA` from the actual C++ struct layout in `mobius_fused_ptx.cuh` vs the printed equation & all 11 rows of Table 2.1 (`35.0 KiB`, `48.5 KiB`, `53.8 KiB`, `71.7 KiB`, `74.1 KiB`, `96.1 KiB`, `141.4 KiB`, `296.4 KiB`, `819.2 KiB`, `11.0 MiB`, `218 MiB`) — flag EVERY discrepancy (even 1 byte, padding, alignment, or `M_cur` spill exception!).
  2. Computes the exact L2 arithmetic-intensity amplification factor of weight-tied looped blocks ($L=1, K$ ticks vs untied $L=K$) as an exact rational function of $(N, D, d_{\text{ff}}, K, B, \text{bytes/weight})$ and verifies the exact physical Regime A -> Regime B -> Regime C cliff for `sm_89` (`99 KiB` SMEM, RTX 4060 Laptop 8 GB `32 MiB` L2 vs RTX 4090 `72 MiB` L2!).

### Part 3: Exact Algebraic Audit of the Geometric Operators (`SO(3)` Cayley, `PSL(2,C)` Möbius, `SO(64)^H` Procrustes, `loxo-rel`)
- Inspect the actual algebraic equations implemented in `mobius_ir.h`, `mobius_fused_ptx.cuh`, `ctrl_gpu_evaluator.cuh`, `codegen_llglab_ptx.h`, and `ctrl_spec.h` for:
  1. `SO(3)` Cayley-Precession (exact rational check: is $(I - [\omega]_\times)^{-1}(I + [\omega]_\times)$ exact orthogonal $R^\top R = I$, $\det R = +1$? Does the emitted code match exact Cayley or an approximation? Any denominator/singularity or normalization drift?).
  2. `PSL(2,C)` Möbius boost (exact check: does it preserve $S^2$ / Poincaré ball exactly? What happens at large boost norm — choking/saturation/NaN?).
  3. `SO(64)^H` Procrustes cycle bridge & `loxo` (`\mathbf{1}_{\text{loxo}}` positional bias): extract the EXACT bare mathematical operator (Stage A -> Stage B) for `loxo`! How does `loxo` actually differ mathematically from RoPE / ALiBi / relative bias — is it genuinely novel/superior (`LPI` peer claim "loxo-rel > rope") or a rebranded relative decay/rotation?
  4. **Norm-Free Claim Falsification:** Audit layer types `12`/`13` vs type `7` (`ctrl_gpu_evaluator.cuh`, `codegen_llglab_ptx.h`) — verify directly in codegen whether types `12`/`13` emit zero RMSNorm/LayerNorm/RoPE/MLP or if any normalization/MLP slips in!

### Part 4: Benchmark & Autotuner Integrity Audit (`reports/ptx_fusion_bench_v2.json` & `schedule_autotuner.h`)
- Inspect `reports/ptx_fusion_bench_v2.json`, `reports/best_config_chess_64k_w1.json`, and `schedule_autotuner.h`.
- Audit:
  1. Are `REGISTER_SPILL` rejects consistently enforced across all winning configs, or do any winning configs have spills / fallback paths / missing `ptxas` metadata?
  2. Are the headline `10-25x` / `500K-850K bd/s` claims strictly tied to tiny `< 256 KiB` board-game models (`N=64..121`, `D=30..144`, `B=1..64`), and how sharply do they collapse when scaling to real LLM shapes (`N >= 2048, D >= 2048`)?
  3. Compare against `evaccorp`'s earlier `spinor_loop_transformer` / `HexODE` audit (`ASTRA-08`): separate **verified compiler engineering reality** from **unverified/LLM-generated physics claims**!

### Part 5: SOP-27 Why-Peel & Clean-Room Operator Transfer to Our Stack
Apply strict SOP-27 T1–T4 false-bedrock peeling to the 3-regime compiler cliff (`Regime A` persistent SMEM -> `Regime B` L2 tiled -> `Regime C` HBM / multi-chip Cayley fabric `LPI-437A`), and deliver a **100% clean-room** architectural design note (zero copied code!) identifying the top 2–3 high-EV mathematical/compiler primitives worth implementing clean-room inside OUR `SiliKernels` / `HoloEmit` / `Weft` / `weft-loom#96` / `kernels#113` (specifically accounting for our `sm_89` RTX 4060 `99 KiB` SMEM / `32 MiB` L2 envelope AND multi-chip `LPI-437A` scaling!).

---

## Verification & Deliverable Requirements (in `./audit_astra79/`)
1. `verify_smem_and_operators.py` — zero-shared-code exact `int`/`Fraction` verifier (checking SMEM layout math, Cayley orthogonality, Möbius sphere invariance, `loxo` operator algebra, `ptx_fusion_bench_v2.json` spill/parity invariants).
2. `mutate_audit.py` — `>= 25` in-memory adversarial mutants (`100%` killed, `0` survivors, `0` misattributed).
3. `run_r4.py` — 3x R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`, AST 0 bare `assert`s, `R4_RECEIPT.json`, `SHA256SUMS.txt`).
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_lpi438_evaccorp_spinorflow/audit_astra79/ASTRA79_SPINORFLOW_AUDIT_REPORT.md` — concise, forensic, `file:line`-grounded audit report covering Parts 1–5 + exact verification & SHA-256 table + explicit clean-room compliance certification.

Constraints: `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `0` `__pycache__`, delete `/tmp/astra79_sf_build` before finishing, zero edits to `./repo/` or `cartography/`, zero network calls.
