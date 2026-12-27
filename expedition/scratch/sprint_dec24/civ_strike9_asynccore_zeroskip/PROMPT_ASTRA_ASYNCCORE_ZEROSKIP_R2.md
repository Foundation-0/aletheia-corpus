You are conducting Round 2 adversarial verification, completion, and sealing of `AsyncCore-ZeroSkip` (a clockless delay-insensitive zero-suppressing / width-gated MAC designed to break the dual-rail switching energy obstruction discovered in `AsyncCore-DI` and beat BOTH synchronous CMOS and clock-gated synchronous CMOS energy per MAC!).

Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike9_asynccore_zeroskip/`
Read the Round 1 artifacts already built in `deliverable/`:
- `deliverable/di_zeroskip_mac8.sv`
- `deliverable/sync_mac8_baseline.sv`
- `deliverable/sync_mac8_clockgated.sv`
- `deliverable/yosys_verify_zeroskip.py`
- `deliverable/netlists/`

Your mission (Adversarial Round 2 — steelman, break any hidden hazards, repair, and seal!):
1. **Delayed-Branch Wire-Skew & DI Hazard Audit (CRITICAL):**
   - Audit EVERY internal fork, spacer/reset path, zero-skip bypass mux, completion-detector tree, and handshaking loop in `di_zeroskip_mac8.sv` (and its Yosys-synthesized gate netlist!).
   - Explicitly test for delayed-branch wire-skew hazards (isochronic fork violations, orphan transitions, premature ack before zero-skip/non-zero branch drains, dual-rail `11` illegal codes, dirty reset).
   - If you find ANY skew, orphan, or dual-rail hazard, fix the RTL cleanly and re-synthesize with `yosys` (`yosys` is installed locally).
2. **Full Formal Yosys SAT + Exhaustive Skew + Mutation Suite:**
   - Complete/harden `yosys_verify_zeroskip.py` so it runs cleanly under `python3 -I -B` (and 3-mode parity: `-I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s!).
   - Prove via Yosys SAT:
     - Functional equivalence of `di_zeroskip_mac8` vs exact 8-bit x 8-bit + 16-bit MAC across all operands (including zero operands, signed/unsigned boundary cases, overflow wrap).
     - Strict dual-rail mutual exclusion (`!(d0 & d1)`), monotonic spacer/data phases, completion soundness (ack cannot rise until output rails are valid AND skipped-unit rails stay quiet), and delayed-wire SAT checks.
     - Non-vacuity witnesses for every SAT theorem!
   - Run `>= 10,000` randomized gate+wire-skew event-driven transactions up to `100x` wire-delay skew (`0` functional or dual-rail faults).
   - Run single-cell fault/substitution & mutation suite (every intentional fault/bug MUST be caught -> `100%` kill rate!).
3. **Brutally Honest Energy & Throughput Comparison (Fair Baselines!):**
   - Synthesize ALL THREE circuits (`di_zeroskip_mac8`, `sync_mac8_baseline`, `sync_mac8_clockgated`) to the SAME standard-cell primitive basis in Yosys and compare switching activity (gate toggles weighted by fanout capacitance + explicit clock-tree & ICG overhead sensitivity sweep!).
   - Sweep input/weight operand sparsity across `p_zero in {0%, 25%, 50%, 75%, 85%, 90%, 95%, 99%}` PLUS realistic quantized-NN/edge-sensor workload distributions (small magnitudes + sparse activations + structured zeros).
   - Report the EXACT crossover sparsity `p*` where `AsyncCore-ZeroSkip` beats (a) `sync_mac8_baseline` and (b) `sync_mac8_clockgated`, AND report honestly where it STILL loses (e.g., dense `0%` zero workloads or area/cell-count overhead!). Include exact rational/integer toggle ratios and an honest sensitivity table across clock-tree capacitance ratios (`0%`, `25%`, `50%` of logic cap).
4. **Deliverable Hygiene & Sealing:**
   - Write `deliverable/FINDINGS.md` (`<= 40 lines`, concrete numbers, exact crossovers, honest limitations, reproduction commands, zero internal project tags, zero `/home/` paths, zero em-dashes).
   - Write `deliverable/METHODS.md` documenting exact netlist counts, SAT properties, skew model, and energy accounting.
   - Verify 3-mode parity (`-I -B`, `-I -O -B`, `-I -B -W error`), zero `__pycache__`, zero bare `assert`s, and write `deliverable/SHA256SUMS` covering all deliverable files except `SHA256SUMS` itself (`sha256sum -c SHA256SUMS` must pass `100%`).
   - Do NOT use GPU (`CUDA_VISIBLE_DEVICES=""`). Do NOT spawn heavy parallel Yosys jobs that exceed 4 cores.
