You are a frontier asynchronous VLSI / digital hardware architect and formal-verification researcher (`CUDA_VISIBLE_DEVICES=""`).

### Civilization-Scale Engineering Bottleneck: The 30-50% Clock-Tree Energy Tax (`AsyncCore-DI`)
Across global data centers, laptops, phones, sensors, and medical implants, global synchronous clock distribution and worst-case timing-margin guardbands consume **30-50% of dynamic chip power** and force every instruction to wait for the worst-case critical carry/datapath delay — even when 99% of real operands have short carry chains or sparse/zero values!

### Your Mission (Round 1 — to be adversarially audited & extended in Round 2!)
Design, synthesize in **Yosys 0.72** (`yosys` / `$HOME/.local/bin/yosys` or check `command -v yosys yowasp-yosys`), and formally verify a **complete, clockless, delay-insensitive asynchronous compute fabric (`AsyncCore-DI`)** under:
`$HOME/Projects/expedition/scratch/sprint_dec24/civ_strike2_asynccore_di/deliverable/`

Specifically, build and compare THREE synthesizable Verilog/SystemVerilog hardware architectures on the exact same open standard-cell / gate-level Yosys library (`proc; opt; techmap; abc -g AND,OR,XOR,NAND,NOR,XNOR,MUX` — NO `-norom` cheat, pure gate-level netlist JSON!):
1. **Clockless Delay-Insensitive 1-of-4 + Dual-Rail Carry-Completion Adder (`di_cca8` & `di_cca16`):**
   - Uses explicit **completion detection** (early-done carry propagation using Muller C-elements / completion tree!) so average-case addition latency scales as **`O(log N)`** (`~log2(N)` carry stages!) instead of worst-case `O(N)` ripple delay, with **ZERO global clock signal**!
   - Prove via **Yosys SAT** (`sat -prove ...`) that:
     - Every valid input pair `(A, B)` produces the exact arithmetic sum `S = A + B` (exhaustive 100% functional equivalence for 8-bit `65,536` pairs AND symbolic Yosys SAT proof for 16-bit `2^32` pairs!!).
     - Strict **indication / monotonicity / null-spacer reset** (no premature completion: `done` asserts ONLY AFTER every sum bit has validly transitioned from NULL spacer to DATA, and returns to NULL ONLY AFTER all inputs return to NULL!).
2. **Clockless Delay-Insensitive Pipelined 8x8 Multiply-Accumulate Unit (`di_mac8` — Partial-Product Tree + Early-Completion Accumulator + 4-Phase/2-Phase Handshake Stage):**
   - Complete synthesizable clockless `acc_next = acc + a * b` datapath with zero-skipping / early-completion carry-save -> carry-completion reduction and Muller C-element pipeline handshaking!
   - Formally prove via **Yosys SAT** exact arithmetic equivalence against a reference synchronous behavioral `acc + a * b` across ALL `2^16` operand pairs (and exact accumulator wrap-around!).
   - Compare against a **matched synchronous clocked 8x8 MAC baseline** (`sync_mac8`, synthesized through the exact same Yosys gate flow!) on:
     - Gate count, logic depth, **zero clock-tree toggling** (`0` clock transitions vs synchronous clock + register + clock-tree fanout overhead),
     - **Event-driven random-gate-delay simulation (`delay in 1..5` per gate, arbitrary wire skew!):** prove **`0` hazards / `0` premature completions / `0` wrong results** across `>= 10,000` random operand & delay-assignment trials (including adversarial worst-case delay skews!), AND measure exact **average-case vs worst-case completion latency speedup** and **exact total gate transitions per MAC** across uniform random, Gaussian/neural-like small-magnitude, and sparse-zero workloads!
3. **False Controls & Mutation Testing (Anti-Vacuity):**
   - Include **explicit broken hardware mutants** (e.g., missing C-element indication on one bit, premature completion tree omitting MSB, removed NULL-spacer gate) and prove that BOTH our Yosys SAT property checker AND our random-delay event-driven simulator **CATCH AND REFUTE 100% of broken designs**!
   - Run `3x R4` (`python3 -I -B`, `-I -O -B`, `-I -B -W error`, byte-identical stdout SHA-256, `0` bare `assert`s!).
   - Generate sorted `SHA256SUMS` covering all deliverable files (`sha256sum -c` 100% OK).

### Deliverables inside `$HOME/Projects/expedition/scratch/sprint_dec24/civ_strike2_asynccore_di/deliverable/`
- Synthesizable RTL (`di_cca.sv`, `di_mac8.sv`, `sync_mac8_baseline.sv`), Yosys synthesis + SAT formal proof script (`yosys_verify_asynccore.py`), independent Python gate-level event-driven delay simulator & workload benchmark (`sim_asynccore.py`), `THEOREMS.md` (formal delay-insensitivity, indication, and `O(log N)` average carry-completion theorems + exact honest pre-layout scope limits — gate counts & transitions are pre-layout, NOT post-P&R silicon power!), `README.md`, `SHA256SUMS`, and `FINDINGS.md` (`<= 38` lines: exact Yosys SAT proof counts, gate counts, average vs worst-case completion speedup, gate-transition energy comparison vs clocked baseline across uniform/small-magnitude/sparse workloads, false-control refutations, mutation kill count, and `3x R4` SHA-256).
- ZERO internal IDs (`Track S*`, `EXP-*`, `SOP-*`, `LPI-*`, `CS-*`), ZERO `/home/` paths, ZERO em-dashes in docs!
