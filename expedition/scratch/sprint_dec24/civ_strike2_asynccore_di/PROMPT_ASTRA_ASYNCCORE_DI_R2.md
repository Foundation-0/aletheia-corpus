# Round 2 Adversarial Ping-Pong, Execution & Hardware Audit: AsyncCore-DI (Clockless Delay-Insensitive Silicon Compute Fabric)

You are working in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike2_asynccore_di`.
CPU-only (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`). Pure Python 3 stdlib + Yosys (`yosys` installed on PATH — verify version!). ZERO bare `assert`s — use explicit `if ...: raise ValueError(...)`.

## Context
Read `PROMPT_OPUS56_ASYNCCORE_DI_R1.md` and inspect ALL Round 1 files built by our peer in `deliverable/` and `work/`:
- `deliverable/di_cca.sv` (`5.6 KB`)
- `deliverable/di_mac8.sv` (`8.5 KB`)
- `deliverable/sync_mac8_baseline.sv` (`1.3 KB`)
- `deliverable/netlists/`
- `deliverable/yosys_verify_asynccore.py` (`41.1 KB`)

Round 1 built the complete SystemVerilog RTL for the clockless delay-insensitive carry-completion adder (`di_cca`) & pipelined 8x8 MAC (`di_mac8`), synthesized netlists, and finished writing the 41 KB `yosys_verify_asynccore.py` right at its 1200s wall limit before executing the full verification, mutation/skew attack battery, switching-energy comparison, and final docs.

## Your Round 2 Mission (Adversarial Audit -> Execute -> Multi-Wire Skew Attack -> Seal)

### 1. Independent RTL & Yosys SAT Audit of Round 1
- Inspect every line of `di_cca.sv`, `di_mac8.sv`, `sync_mac8_baseline.sv`, and `yosys_verify_asynccore.py`.
- Check for ANY logical, completion-detection, dual-rail encoding, Muller C-element, spacer/reset-phase, synthesis-mapping, or Yosys SAT-script bugs (remember our `IQ15` lesson: check for premature completion, spacer-overlap hazards, orphan-wire acknowledgment, and multi-wire arbitrary delay skew!).
- Document every bug or subtle hazard you catch in `deliverable/AUDIT_R1_ASYNCCORE.md` and repair it cleanly in the RTL/scripts!

### 2. Execute Full Yosys Synthesis, Equivalence & Delay-Insensitivity Proofs
- Run Yosys synthesis (`yosys`) on `di_cca` (`8-bit` and `16-bit`), `di_mac8`, and `sync_mac8_baseline`, saving clean gate-level netlists and exact cell/area statistics (gate count, C-elements, combinational depth).
- Prove via **Yosys SAT (`sat -prove ...`)**:
  1. **Exact Arithmetic Equivalence:** `di_cca` matches exact binary addition and `di_mac8` matches exact 8x8 MAC arithmetic for ALL $2^{16}$ (and full-width) input combinations!
  2. **Delay-Insensitive Completion Safety (Monotonicity / No Premature Done):** Under arbitrary non-negative gate/wire delays (no clock!), the completion signal `done` can NEVER assert before ALL dual-rail output bits have settled to valid codewords, AND during return-to-zero (spacer) phase `done` can NEVER de-assert before ALL internal/output rails have returned to `00`!
  3. **Input-Data-Dependent Carry-Completion Latency Advantage:** Measure exact carry-chain completion path length across exhaustive/uniform random operands (and sparse/zero-heavy neural-network weight/activation operands!) showing the exact $O(\log N)$ average-case carry completion vs worst-case $O(N)$ clocked ripple-carry / fixed worst-case clock period!

### 3. Adversarial Multi-Wire Skew & Transient-Fault Simulator + Switching-Energy Benchmark (`deliverable/check_asynccore_independent.py`)
- Write a **100% ZERO-SHARED-CODE** independent gate-level event-driven simulator & checker (`deliverable/check_asynccore_independent.py`, Python 3 stdlib ONLY, zero bare `assert`s, importing NOTHING from `yosys_verify_asynccore.py`):
  - Re-parses the synthesized JSON/gate netlists directly,
  - Subjects `di_cca` and `di_mac8` to **adversarial arbitrary gate & wire delay skew** (including extreme `1x-100x` skew across late/early rails and multi-wire simultaneous skew!) across thousands of operands + spacer transitions — certifying **`0` premature-completion / silent data corruption errors** (or reporting the exact minimal failing delay witness if any hazard exists, then fixing it in RTL and re-verifying `0` failures!),
  - Benchmarks **exact gate-toggle switching activity per operation** on uniform random operands AND realistic sparse/low-magnitude (`0`, small-int) workloads vs `sync_mac8_baseline` (explicitly separating combinational logic toggles from clock-tree distribution toggles, reporting BOTH logic-only and clock-tree-inclusive energy ratios honestly — ZERO cherry-picking!),
  - Runs at least **12 adversarial netlist/RTL mutations** (broken C-element holding state, missing completion-tree input, bypassed spacer check, stuck-at-valid rail, swapped dual-rail wire, wrong partial-product bit) verifying `100%` mutation kill rate (`0` false accepts, `0` crashes)!
  - Verifies **byte-identical** JSON summary output across all 3 R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`).

### 4. Documentation, Scope & Seal
- Write `deliverable/THEOREMS.md` (exact dual-rail / QDI / DI invariance definitions, Yosys SAT proof obligations, carry-completion latency analysis, switching-activity model scope & physical-silicon caveats — gate-level toggle model, not taped-out SPICE/post-P&R silicon!), `deliverable/README.md` (clean public prose, ZERO em dashes U+2014, ZERO `/home/` paths, ZERO internal IDs), and seal `deliverable/SHA256SUMS` (`sha256sum -c SHA256SUMS` clean, `0` `__pycache__`).
- Write `deliverable/FINDINGS.md` (`<=38` lines) reporting:
  - Every R1 bug/hazard caught and fixed,
  - Exact Yosys synthesis cell counts (`di_cca8`, `di_cca16`, `di_mac8`, `sync_mac8_baseline`) and SAT proof exit/verdict counts,
  - Average-case completion latency speedup (`O(log N)` vs worst-case clocked),
  - Adversarial multi-wire skew trial count (`0` silent corruptions), switching-toggle comparison (uniform vs sparse, logic-only vs with clock tree),
  - Independent checker verdict, mutation kill score (`K/K`), 3x R4 SHA-256, and `SHA256SUMS` count.

Execute everything completely and verify every single command on disk before finishing.
