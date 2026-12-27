You are solving TWO deeply connected, high-impact open problems in extremal coding theory and radiation-hardened asynchronous VLSI hardware design, directly extending the verified `PSL14` / `IQ15` / `IQ16` codecs in `$HOME/Projects/expedition/scratch/sprint_dec24/opus56_seu_d4_async_codec/deliverable/`.

Work directory: `$HOME/Projects/expedition/scratch/sprint_dec24/opus56_a15_4_5_and_iq15_radhard/`
Create it fresh (read-only reference to `../opus56_seu_d4_async_codec/deliverable/` — do NOT modify anything inside `../opus56_seu_d4_async_codec/deliverable/`!).
Strict rules: `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`, zero bare `assert`s, 3-mode R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`), zero `/home/` paths in deliverables, and brutal mathematical/engineering honesty (report exact failures/obstructions if any sub-goal proves impossible!).

### Problem 1 — Extremal Combinatorics & Coding Theory: Resolve `A(15, 4, 5) >= 256` vs `< 256`!
In `THEOREMS.md`, `(n=15, w=5, d_min=4)` was left OPEN:
- We know `A(14, 4, w) < 256` for `w <= 5` (Johnson bound gives `A(14, 4, 5) <= floor(14/5 * A(13, 4, 4))`), and `A(15, 4, 5) <= 273` by the Johnson bound (`A(14,4,4) <= 91`, `floor(15*91/5) = 273`).
- A constant-weight `(n=15, w=5, d_min=4)` code of size `>= 256` would cut switching energy by another **16.7%** below `IQ15` (`w=5` vs `w=6`, **-37.5%** below dual-rail `w=8`!) while keeping `n=15` wires and full `d_min=4` immunity against all 1-, 2-, and 3-wire upsets!
- Conversely, proving `A(15, 4, 5) < 256` (via exact combinatorial/algebraic/SDP/LP/SAT-UNSAT certificate or citing + independently verifying the tightest exact mathematical bound, e.g., Schrijver's Terwilliger-algebra SDP bound / integer programming / Graham-Sloane / exact Johnson-type refinement!) would prove **`w = 6` is strictly optimal at `n = 15`**, closing the ENTIRE `(n <= 15, w, d_min >= 4)` Pareto frontier!
- **Your attack:**
  1. First compute exact Delsarte LP + Schrijver/Terwilliger SDP / exact integer bounds (using exact rational/interval arithmetic or Python `scipy`/`cvxpy` if installed, verified by exact dual certificate!) AND run structured algebraic/cyclic/orbit/tabu/SAT construction searches (`PSL(2,q)`, `Z_15`, `Z_5 x Z_3`, `AGL`, shortened Steiner systems `S(2,5,21)`/`S(3,6,22)`, Graham-Sloane cosets, simulated annealing / clique search on the `w=5, d>=4` graph of `C(15,5) = 3003` vertices!).
  2. **Either:**
     - **(Breakthrough A — Existence):** Construct an EXPLICIT `256`-word constant-weight `(n=15, w=5, d_min=4)` code (`|C| = 256`, exact `w=5`, exact `d_min=4`), check if an algebraic/structured variant exists with compact Yosys 0.72 `proc -norom` gate count, and verify `0 / 147,200` silent errors across ALL 1/2/3-bit upsets!
     - **(Breakthrough B — Sharpness / Exact Lower+Upper Window):** Prove an exact machine-checked upper bound `< 256` (e.g., exact rational dual certificate from Delsarte/Schrijver/Johnson/clique-partition/SAT!) OR, if `256` lies strictly inside a certified gap `[L, U]` (e.g. best constructed `L` vs tightest proved dual upper bound `U`), report the EXACT largest code `L` constructed + verified exact rational upper bound `U` honestly without overclaiming!

### Problem 2 — Hardware Engineering Breakthrough: Eliminate Internal-Receiver SET Corruptions on `IQ15` (`307 / 20,094 -> 0`)!
In `opus56_seu_d4_async_codec/deliverable/FINDINGS.md`, `Limit 1` was the single biggest real-world radiation-hardening gap:
- Link wires of `IQ15` had **`0` corrupted / `0` dropped / `0` runts** across `71,460` timed SET pulse runs,
- **BUT** single transient pulses INSIDE the receiver corrupted **`307 / 20,094`** runs (`68 / 197` internal nets)!
- **Your attack:**
  1. Design a **truly end-to-end radiation-hardened `IQ15` receiver (`IQ15-RAD`)** in clean SystemVerilog synthesized via **Yosys 0.72 `proc -norom`** (using structural dual-modular redundancy with C-element / Muller-C interlocking, DICE-style dual-rail internal completion/output voters, or triple-modular voter / temporal filter ONLY where needed so gate overhead stays tight — target compact gate count vs naive full TMR!).
  2. Test `IQ15-RAD` under the EXACT SAME adversarial timed SET pulse simulator (`pulses.py` — sweeping EVERY internal gate net in the synthesized `proc -norom` netlist AND every link wire!) and prove:
     - **0 silent corruptions across ALL 1-, 2-, and 3-wire simultaneous link upsets (`0 / 147,200`)** via Yosys 0.72 SAT on RTL + gates,
     - **0 silent corruptions on link-wire SET pulses**,
     - **0 silent corruptions (or exact mathematically bounded residual with exact pulse-width theorem!) across ALL single-gate internal-receiver SET pulses** (compare directly against unhardened `IQ15`'s `307 / 20,094` AND naive full-TMR `IQ15` cell count!),
     - **100% gate-swap mutant kill check** (honestly distinguishing true redundant fault-masking gates — which by definition mask a single static gate swap! — by checking **fault-tolerance proof** that every single static gate fault is either masked with 0 wrong output OR detected with `valid=0`, AND every double-fault / functional path is tested!).
  3. Run full Yosys 0.72 `proc -norom` synthesis + formal SAT proofs (including false controls!) + fresh-synthesis byte-identical determinism check.

### Deliverable (`deliverable/` subfolder inside work directory)
- Clean, reproducible scripts, SystemVerilog RTL, synthesized Yosys netlists, exact code certificate(s), sorted `SHA256SUMS` (`sha256sum -c SHA256SUMS` PASS), 3-mode R4 verified stdout SHA-256, `THEOREMS.md`, and `FINDINGS.md` (`<=35` lines).
