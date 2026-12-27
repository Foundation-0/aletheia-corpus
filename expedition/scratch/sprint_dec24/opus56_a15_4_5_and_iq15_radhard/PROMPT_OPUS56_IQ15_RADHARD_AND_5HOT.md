You are extending the verified delay-insensitive asynchronous VLSI byte-link designs in `$HOME/Projects/expedition/scratch/sprint_dec24/opus56_seu_d4_async_codec/deliverable/` (read-only reference — do NOT modify anything inside that folder).

Work directory: `$HOME/Projects/expedition/scratch/sprint_dec24/opus56_a15_4_5_and_iq15_radhard/`
Strict rules: `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`, zero bare `assert`s, 3-mode R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`), zero `/home/` paths in deliverables, and exact empirical/mathematical honesty.

### Part 1 — Internal-Gate Radiation-Hardened `IQ15` Receiver (`IQ15-RAD`)
In `opus56_seu_d4_async_codec/deliverable/FINDINGS.md`, `Limit 1` showed:
- Single transient pulses on the `15` link wires of `IQ15` caused **`0` corrupted, `0` dropped, `0` runts** across `71,460` simulated runs.
- However, single transient pulses on internal gates inside the receiver corrupted **`307 / 20,094`** runs (`68 / 197` internal nets).

Design, synthesize via **Yosys 0.72 `proc -norom`**, and formally verify **`IQ15-RAD`** (an end-to-end radiation-tolerant receiver for the same `15`-wire, `w=6`, `d=4` `IQ15` wire protocol):
1. Compare clean hardware architectures for internal-gate transient tolerance (e.g., dual-rail / dual-copy receiver with Muller C-element or interlock output filtering vs triple-modular voter vs selective protection of the `68` sensitive nets) to minimize cell overhead while eliminating internal single-gate transient corruptions.
2. Run formal **Yosys 0.72 SAT proofs** (both RTL and `proc -norom` gate netlist, including false controls and byte-identical fresh synthesis) verifying:
   - Exact 256-byte round-trip bijection,
   - `0 / 147,200` silent wrong outputs across ALL 1-, 2-, and 3-wire simultaneous link upsets,
   - Single static gate-fault tolerance proof (proving every single static gate fault inside the receiver either produces the exact correct byte or withholds valid/ack with zero silent wrong output!).
3. Sweep EVERY internal gate net AND every link wire in the `proc -norom` synthesized `IQ15-RAD` netlist using the exact same timed transient-pulse simulator methodology from `pulses.py`, and report exact corrupted / dropped / runt counts vs unhardened `IQ15` (`307 / 20,094`) and exact Yosys cell counts vs `IQ15` (`373` cells) and naive full-TMR `IQ15`!

### Part 2 — Tightness of `w = 6` at `n = 15` Wires (`15`-choose-`5` Constant-Weight Signaling Alphabet)
In `THEOREMS.md`, whether a `256`-symbol `5`-of-`15` (`n=15, w=5, d>=4`) delay-insensitive signaling set exists was left open (note Johnson bound `<= 273`, reducing switching transitions per byte from `6` to `5`, `-37.5%` below dual-rail `8`).
1. Compute exact linear-programming / integer / combinatorial bounds (with exact rational dual certificate if `< 256` is proved!) AND run structured set-packing / local-search / orbit constructions on the `3,003` `5`-hot `15`-bit vectors (`pairwise intersection <= 3`, i.e., Hamming distance `>= 4`).
2. Either construct an explicit `256`-symbol `5`-of-`15` `d>=4` signaling alphabet (and measure its Yosys 0.72 `proc -norom` encoder/decoder cell count!) OR report the tightest verified rational upper bound `U` alongside the largest explicitly verified `5`-of-`15` `d>=4` set `L` constructed.

### Deliverable (`deliverable/` subfolder inside work directory)
- Clean reproducible SystemVerilog RTL, synthesized Yosys 0.72 netlists, Python verifiers, sorted `SHA256SUMS` (`sha256sum -c SHA256SUMS` PASS), 3-mode R4 verified stdout SHA-256, `THEOREMS.md`, and `FINDINGS.md` (`<=35` lines).
