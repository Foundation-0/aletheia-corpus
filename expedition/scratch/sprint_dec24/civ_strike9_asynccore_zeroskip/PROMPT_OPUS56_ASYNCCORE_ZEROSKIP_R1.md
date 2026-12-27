# Civilization Silicon Breakthrough — AsyncCore-ZeroSkip: Formally Verified Clockless Silicon That BEATS Synchronous CMOS Switching Energy

## The Exact Obstruction Just Proved (`civ_strike2_asynccore_di`)
Read `../civ_strike2_asynccore_di/deliverable/FINDINGS.md` and `../civ_strike2_asynccore_di/deliverable/AUDIT_R1_ASYNCCORE.md` first!

Our formally verified dual-rail delay-insensitive MAC (`AsyncCore-DI`: `1,675` Yosys 0.72 SAT proofs + `4/4` wire lemmas, `16,000` skew runs up to `100x` with `0` faults, `9.97x` average-case carry speedup at 64b) exposed a classic hardware obstruction (`SOP-25`):
- Because naive dual-rail DI transitions EVERY bit (`DATA -> SPACER -> DATA`) on every transaction even when operands are zero or small, its switching activity was **higher than the synchronous clocked MAC (`sync_mac8_baseline`)**:
  - Uniform: `3270.70` vs `460.08` logic (`6.239x` with clock)
  - Small: `2643.42` vs `47.29` logic (`23.725x` with clock)
  - Sparse: `710.01` vs `9.14` logic (`9.691x` with clock, where sync pays `64.125` clock pin edges per operation even when idle/zero!).

## Your Mission (Solve the Clockless Energy Wall — With Formal Yosys SAT & 100x Skew Proofs!)
Notice the fundamental physical asymmetry:
- A synchronous clocked MAC (`sync_mac8` or `sync_mac16`) MUST toggle its clock tree (`~64` to `128+` clock pin edges per op, plus pipeline flops) on EVERY cycle — even when `a == 0` or `b == 0` or the workload is sparse/event-driven!
- A **Zero-Suppressing / Sign-Magnitude-or-Width-Gated Clockless DI MAC (`AsyncCore-ZeroSkip`)** can detect zero operands (and optionally narrow/small upper-halfword zeros!) using a minimal DI `zero_token` / `width_token` handshake that **COMPLETELY QUENCHES (holds at SPACER = 0 transitions!)** the entire multiplier array and accumulator datapath whenever `a == 0` or `b == 0`, advancing completion directly through a tiny 1-token bypass handshake!
- Even better: for **small/narrow operands** (e.g., 4-bit active magnitude inside an 8-bit or 16-bit MAC — upper bits zero!), a **byte/nibble-sliced DI guard** keeps the unused upper partial-product & upper carry slices completely silent (`0` transitions!), while active lanes still benefit from exact `Theta(log N)` completion-sensing speed!

Build **`AsyncCore-ZeroSkip`** in `./deliverable/` and **PROVE** BOTH formal delay-insensitive correctness AND a real, honest switching-activity victory (`< 1.0x` total transitions including clock distribution vs fair synchronous baselines on sparse / event-driven workloads — AND honest exact crossover sparsity `p_zero*` where clockless beats clocked!!):

### Required Deliverables & Proofs
1. **Synthesizable RTL (`di_zeroskip_mac8.sv` + fair `sync_mac8_baseline.sv` AND `sync_mac8_clockgated.sv`!):**
   - **CRITICAL FAIRNESS (Law 2 Steelman!):** Do NOT beat only a naive un-gated synchronous MAC! Compare against **BOTH**:
     - `sync_mac8_baseline.sv` (standard synchronous MAC with clock tree)
     - `sync_mac8_clockgated.sv` (industry-standard clock-gated synchronous MAC using an `ICG` latch/enable when `a == 0 || b == 0`, where the global clock root/ICG input pin STILL toggles every cycle!).
   - Build `di_zeroskip_mac8.sv` (zero-bypass + optional nibble-width bypass) using the **protected DI wire-skew discipline** from `AsyncCore-DI` (retained validity boundaries, receiver receipts, proved acknowledgment per routed edge, zero orphan-branch hazards, zero premature completions!).
2. **Formal Verification with Yosys 0.72 (`yosys_verify_zeroskip.py`):**
   - Synthesize all designs via Yosys 0.72 (`yowasp-yosys` or system `yosys` — check `civ_strike2_asynccore_di` for exact invocation!).
   - Formally prove via Yosys SAT:
     - Exact functional equivalence across ALL `2^16` / `2^32` `(a, b, acc)` states (both zero-bypass path AND active-compute path AND nibble-bypass path, including wrap!).
     - Completion-safety & indication invariants (no premature `done`, no orphan transitions on bypassed lanes, clean SPACER return on EVERY routed wire, delayed-wire skew lemmas!).
     - Non-vacuity witnesses for every SAT proof (`0` vacuous passes!).
3. **Adversarial Multi-Wire Skew Event-Driven Simulator & Independent Oracle (`sim_verify_zeroskip.py`):**
   - Zero-shared-code independent golden oracle!
   - `>= 10,000` adversarial transactions mixing zero, small, sparse, uniform, and back-to-back zero->active->zero transitions under random per-wire delays up to `100x` (plus targeted worst-case single-delayed-branch `1..100x` sweeps like the `23x/25x` hazard from `AsyncCore-DI`!).
   - **Target:** `0` premature completions, `0` data corruptions, `0` bypassed-lane spurious toggles!
4. **Exact Switching-Activity & Crossover Law (`energy_crossover_bench.py`):**
   - Measure exact unit-weight switching transitions (logic + state + explicit clock-pin activity clearly separated AND combined!) across:
     - Uniform dense (`0%` zeros)
     - Small-magnitude (`4-bit` active inside `8-bit`)
     - Sparse sweep: `p_zero ∈ {0.0, 0.25, 0.50, 0.75, 0.85, 0.90, 0.95, 0.98, 0.99}`!
   - Compute the **EXACT algebraic crossover sparsity `p_zero*`** where `AsyncCore-ZeroSkip` beats `sync_mac8_baseline` AND where (or whether!) it beats `sync_mac8_clockgated` — report honestly even if clock-gated sync remains ahead at some regimes (Law 4)!
5. **Adversarial Mutation Suite (`mutation_tests.py`):**
   - `>= 30` named RTL/protocol/oracle mutations (bypass leak, premature done, missing receipt ack, wrong zero-flag polarity, skipped accumulator update, orphan spacer) -> **100% killed, 0 false accepts, 0 crashes**.
6. **Mode Parity, Manifest & Clean Writing:**
   - Independent verification output byte-identical across all three Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`), SHA-256 recorded.
   - Generate and verify `deliverable/SHA256SUMS` (`0` `__pycache__`, `0` `/home/` paths, `0` em-dashes, `0` internal IDs).
   - Write crisp, honest `deliverable/README.md`, `deliverable/FINDINGS.md` (`<=38` lines), and `deliverable/THEOREMS.md` passing `verify_apros_gate.py --dupes --strict` (`0/0` PASS).
