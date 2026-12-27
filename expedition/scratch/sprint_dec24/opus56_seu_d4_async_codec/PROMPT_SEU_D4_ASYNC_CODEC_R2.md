You are continuing your Round-1 design and formal verification of the minimum-wire (`n <= 15`), sub-dual-rail energy (`w = 5..6 < 8`), distance-4 (`d_min >= 4`) SEU-immune delay-insensitive asynchronous VLSI byte codec in this working directory (`$HOME/Projects/expedition/scratch/sprint_dec24/opus56_seu_d4_async_codec`).

Round 1 already built and synthesized:
- `seu_d4_codec_ref.sv`, `psl14_codec.sv`, `baseline_codecs.sv`
- `seu_d4_netlist.json`, `s2x8_baseline_netlist.json`
- `yosys_seu_d4_check.py`, `seu_d4_model.py`, `pulses.py`, and `work/`
Round 1 hit its 20-minute wall-clock cap while optimizing and running the pulse/fault verification suite.

Your Round-2 mission (complete cleanly within 15 minutes):
1. Inspect your existing files (`seu_d4_codec_ref.sv`, `psl14_codec.sv`, `yosys_seu_d4_check.py`, `seu_d4_model.py`, `pulses.py`, `work/`) and check which candidate (`psl14` vs `iq15` or both) achieves the strictest provable dominance over both 16-wire dual-rail (`w=8`, `d_min=2`) and the prior 12-wire `w=4, d_min=2` codec (`silic0n#14`), cleanly separating wire count `n`, switching weight `w`, minimum Hamming distance `d_min`, Yosys 0.72 `proc -norom` gate counts, and exact multi-bit upset + SET pulse immunity.
2. Complete ALL formal and exhaustive verifications cleanly (with zero `bare assert`s, 3-mode R4 parity `-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONDONTWRITEBYTECODE=1`):
   - **Algebraic & coding-theory certificate:** Exact proof of `|C| = 256`, constant weight `w`, minimum pairwise Hamming distance `d_min >= 4` (and exact weight enumerator / distance spectrum), delay-insensitive (unordered/Sperner) completion, and exact detection/correction boundaries across ALL 1-, 2-, and 3-bit simultaneous wire upsets (`C(n,1) + C(n,2) + C(n,3)` per byte — report exact counts of silent wrong outputs, detected faults, and corrected faults, with ZERO silent wrong outputs on all 1-, 2-, and 3-bit flips!).
   - **Formal Yosys 0.72 SAT proofs** (on both RTL and `proc -norom` synthesized gate netlists): round-trip bijection for all 256 bytes, invalid-input rejection (including all 1-, 2-, and 3-bit upset codewords and all non-weight-`w` patterns), and fresh-synthesis byte-identical determinism check.
   - **Timed SET transient pulse & sequential-latch hardening:** Complete the timed SET pulse sweep (`pulses.py`) comparing unhardened vs hardened accept/completion latch (dual-interlocked / C-element / majority or temporal filter) and report exact surviving/eliminated pulse failure counts honestly (zero hand-waving — if any pulse window remains, bound its exact width/condition mathematically!).
   - **Full gate-swap mutant-killing sweep** on the synthesized `proc -norom` netlist (aim for `100%` killed with zero excused equivalents, or report exact uncovered count and why).
   - **Clean-up:** Remove temporary `work/` scratch scripts (or keep only the clean reproducible artifact set in a dedicated clean subdirectory `deliverable/`), generate sorted `SHA256SUMS` covering every deliverable file, verify `sha256sum -c SHA256SUMS`, and verify 3-mode R4 byte-identical stdout SHA-256 on the main verifier.
3. Write:
   - `THEOREMS.md`: Complete exact mathematical & hardware theorems, counterexamples/impossibility bounds (e.g. Johnson/A(n,4,w) bound showing why `n=14` or `n=15` is optimal or tight for `|C| >= 256`, `d_min >= 4`, constant weight `w`), and full Yosys 0.72 gate comparison table vs dual-rail (`n=16, w=8`) and `LWC-12` (`n=12, w=4`).
   - `FINDINGS.md` (`<=35` lines): Concise executive receipt with exact `n, w, d_min`, gate counts (enc/dec/total), Yosys SAT proof counts, exact 1/2/3-bit upset silent-error counts (`0 / total`), SET pulse counts, mutant-kill counts, `3x R4` stdout SHA-256, `SHA256SUMS` status, and honest open limitations.

Remember: zero `/home/` paths in deliverables, zero bare `assert`s, zero `TODO`/placeholders, and `PYTHONDONTWRITEBYTECODE=1`.
