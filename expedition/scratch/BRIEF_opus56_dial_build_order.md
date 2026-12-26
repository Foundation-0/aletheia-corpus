# Pure-Systems Build Order Execution (Steps 1–7) & Hardware/Compiler Compute Multiplier Invention
ALETHEIA-SCOPE: systems

## Domain Boundary & Host Safety Constraints
- **Pure hardware/systems/compiler/DMA/SRAM/formal-verification engineering ONLY.** Zero references to ML/AI/neural/inference workloads.
- **DO NOT run GPU commands, DO NOT touch `door2_zeta_record`, and DO NOT run heavy `lake build` or Mathlib** (another GPU job owns the local GPU right now; lightweight `g++ -std=c++20 -O2` and pure Python/NumPy CPU tests are totally fine, and standalone Lean 4 pure-`Init` proof files may be written + checked ONLY if single-file `lean` uses <200 MiB and <5s, otherwise mark for post-GPU verify).
- Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (do NOT create `.venv`/`.uv`; ZERO bare `assert`s; pass `3x` R4 `-I -B`, `-I -O -B`, `-I -B -W error` with byte-identical stdout).
- Build ALL deliverables under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing/dial_compiler_suite/`.
- Read your own prior blueprint & reference script:
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing/opus56_impl_consult/BRONZE_DIAL_IMPL_BLUEPRINT.md`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing/opus56_impl_consult/dial_scheduler_ref.py`

## Mission A — Complete Build Order Steps 1–7 as a Clean, Tested Production Suite
1. **Step 1 — `dial_compiler.py`:** Production certifying schedule compiler, barrier placer, and issue-time linearizer emitting ordinary in-order DMA/copy-compute IR + machine-checkable optimality certificates (`6,048/6,048` issue-time linearization equivalence; `4,032/4,032` separate-port and `1,849/2,016` shared-port optimality proofs; exact `B = P(a+b)` port ceiling and `P*L` batch cap; exact `N > B and 2B <= B_c` doubling-vs-reordering rule).
2. **Step 2 — `dial_verifier.hpp` + `test_dial_verifier.cpp`:** Clean zero-dependency header-only C++20 max-plus timing verifier + $O(N)$ full-forward-plan irregular prefetch sizer (catching all `542/5,000` margin-only stalls) + compiled binary test matching Python on `115,200+` machine configurations and `5,000` irregular streams (`g++ -std=c++20 -O2 -Wall -Wextra -Werror`).
3. **Step 3 — `dial_telemetry.hpp`:** Header-only `(#I, #O)` lossless pair counter (zero clashes vs `#I-#O`'s 9 clashes) + per-run `early_waits = blkWait - blkAsk + bubbles` instrumentation + 13-transfer box+extremum collision self-test.
4. **Step 4 — `DialScheduleCert.lean`:** Clean, zero-Mathlib (`Init`-only) Lean 4 schedule-certificate verifier and optimality theorem family (`23`-cycle lower bound for `N=16, B=4, L=4, 1R+1W` + parameterized release-table checker). Compile-check ONLY if single-file `lean DialScheduleCert.lean` takes <5s and <200 MiB RAM (otherwise document cleanly).
5. **Step 5 — `bank_stride_lint.py`:** Static & CLI SRAM bank-stride linter that detects XOR-fold traps (`{31, 33, 62, 66}` -> `~15.3` stalls/access), computes exact bank conflict rates for arbitrary `(M_banks, stride, swizzle)`, and synthesizes conflict-free odd-padded or conflict-minimal layouts.
6. **Step 6 — `event_wire_codec.py`:** Adaptive trace wire codec switching cleanly between bit-parallel `20`-bit channel-mask (`1,031 B` framed, zero-decomp SIMD-friendly) and framed `zlib` (`918 B` bandwidth-optimal), round-trip verified on `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_visual_timing/artifacts/braille_register_168_T2b6d.txt`.
7. **Step 7 — `sturmian_credit_arbiter.sv` + `sim_credit_arbiter.py`:** Synthesizable SystemVerilog `8:5` (parameterized `P:Q`) balanced-carry credit arbiter + cycle-accurate Python golden simulator verifying `<1` bounded service error across `12/13` ratios (explicitly tag SV simulation status honestly if no SV simulator is installed).

## Mission B — Invent the Biggest Domain-General Pure-Systems Compute Multipliers (`PURE_SYSTEMS_COMPUTE_MULTIPLIERS.md`)
Go beyond implementing the 8 steps: apply first-principles systems theory + max-plus algebra + buffer/SRAM physics to **invent 3–5 concrete, falsifiable, high-leverage compute multipliers** that compound these discoveries:
- Example directions (and invent better ones!):
  1. **Compiler-Only Linearized Multi-Stage Overlap × Minimal-SRAM Occupancy Multiplier:** Reclaiming dead buffers above `B = P(a+b)` frees on-chip SRAM to double concurrent resident warps/tiles while issue-time linearization captures the `2.83x` overlap for zero hardware cost — derive the exact compound throughput formula and boundary conditions!
  2. **Irregular-Stream Full-Forward Prefetch Compaction + Dynamic Barrier Hoisting:** Eliminating all `542/5,000` margin-only stalls on irregular/variable-size tile streams via $O(N)$ static/JIT forward-plan barrier placement.
  3. **Algebraic Conflict-Free Bank Swizzle Synthesis:** Exact `GF(2)` / modular rank theorem predicting & eliminating ALL catastrophic stride traps (`31, 33, 62, 66`, general $2^k \pm 1$) across arbitrary SRAM bank geometries.
  4. **Exact Hardware Calibration Kit (`copy_engine_calibrator_spec.md`):** Exact protocol + synthetic trace suite for the Step-0 `<5%` median cycle-prediction kill gate on a real copy engine!
- For EVERY proposed multiplier: give exact bare-operator formula, theoretical ceiling, honest failure modes/obstructions (Law 4), and falsifiable benchmark kill gates!

## Verification & Receipt
- Run a master verification driver `run_suite_r4.py` (`0` bare `assert`s) executing Steps 1–7 + C++20 binary parity + `3x` R4 (`-I -B`, `-I -O -B`, `-I -B -W error`) byte-identical stdout.
- Write `FINDINGS.md` (`<=40L`) with exact pass counts, C++/Lean/SV status, top invented compute multipliers, R4 stdout SHA-256, and `SHA256SUMS` covering all suite files.
