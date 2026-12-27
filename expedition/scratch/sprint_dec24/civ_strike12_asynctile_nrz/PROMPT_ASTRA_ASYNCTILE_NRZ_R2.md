# Civilization Strike 12 — AsyncTile-NRZ (Round 2 Cross-Family Adversarial Audit, Hardening & Sealing)

Working directory: `$HOME/Projects/expedition/scratch/sprint_dec24/civ_strike12_asynctile_nrz/`

Round 1 built `deliverable/` containing `asynctile_nrz.sv`, `sync_tile_baseline.sv`, `sync_tile_clockgated.sv`, `tile_datapath.sv`, `netlists/`, `tile_common.py`, `energy.py` + `ENERGY.json`, `events.cpp`, `formal.py` + `FORMAL.json`, `stress.py`, and `timed.py`. Round 1 hit its wall-clock cap before finishing the independent verifier, mutation suite, exact crossover table, `FINDINGS.md`, and `SHA256SUMS`.

## Your Adversarial Audit & Hardening Mission (ZERO Compromise!)
1. **Deep RTL + Netlist + Timing + Protocol Audit:**
   - Read `PROMPT_OPUS56_ASYNCTILE_NRZ_R1.md` and inspect ALL RTL (`*.sv`), `netlists/`, `formal.py`, `FORMAL.json`, `energy.py`, `ENERGY.json`, `events.cpp`, `timed.py`, and `stress.py`.
   - Look aggressively for ANY hidden bug, timing/glitch hazard, premature ack, latch/mux setup or hold race under arbitrary wire/gate skew, unfair comparison against `sync_tile_clockgated.sv` (e.g., missing clock-tree/enable/latch overhead, mismatched throughput or bit-width, or hidden dual-rail vs bundled-data assumptions), or subtle `formal.py` / `stress.py` vacuity!
   - If you find ANY bug or hazard (just like the tick-51 premature-ack bug in `AsyncCore-ZeroSkip`), FIX IT cleanly in RTL + regenerate `netlists/`, `FORMAL.json`, and `ENERGY.json` deterministically via Yosys!
2. **Exact Energy Crossover Analysis (vs Clock-Gated Synchronous CMOS AND vs `AsyncCore-ZeroSkip` Dual-Rail):**
   - Verify the exact cell counts, toggle energy model (explicitly stating all assumptions: clock-tree energy fraction, matched-delay line overhead, 2-phase NRZ Muller-C / toggle control overhead, zero-skip lane gating overhead), and exact rational (`Fraction` / `int`) zero-density crossover threshold $p_0^*$ where `AsyncTile-NRZ` beats `sync_tile_clockgated` (for BOTH realistic tile sizes / lane counts and across clock-tree energy sweeps)!
   - Explicitly test and report the honest boundary: DOES coarse-grain 2-phase NRZ bundled-data actually break `AsyncCore-ZeroSkip`'s `99.64%–99.83%` bit-level dual-rail energy wall (e.g., beating clock-gated CMOS at realistic sparsity `50%–90%`, or at what exact sparsity/clock-tree ratio)? Report BOTH wins AND honest obstructions/limits!
3. **Independent Zero-Shared-Code Verifier & Hard Mutation Suite:**
   - Verify or add an independent verifier (`verify_asynctile.py`, zero imports from `energy.py` / `formal.py`, exact `Fraction`/`int` for all crossover & energy checks, zero floats, zero bare `assert`s) AND run `stress.py` + `events.cpp` timed simulation + Yosys SAT formal checks + a comprehensive single-cell / timing-contract / protocol mutation suite (all mutations MUST be killed at 100%, both pinned and unpinned!).
   - Verify 3-mode Python parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on ALL Python scripts in `deliverable/`.
4. **Seal Deliverable:**
   - Ensure zero `__pycache__`, zero temp binaries left unindexed, zero `/home/` paths in any deliverable file.
   - Write `deliverable/FINDINGS.md` (`<= 40` lines, exact verified numbers, exact rational crossover bounds, exact SAT/timed/mutation counts, honest limitations/timing-assumption boundary vs DI).
   - Verify `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" deliverable/FINDINGS.md --dupes --strict` exits `0` (`0/0` PASS).
   - Generate `deliverable/SHA256SUMS` covering all deliverable files (excluding `SHA256SUMS` itself) and confirm `sha256sum -c SHA256SUMS` exits `0` inside `deliverable/`.
