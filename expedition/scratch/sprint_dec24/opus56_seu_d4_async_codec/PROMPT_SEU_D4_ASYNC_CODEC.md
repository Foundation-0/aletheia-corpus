# Frontier Hardware & Coding Breakthrough: Minimum-Wire, Sub-Dual-Rail Energy, Distance-4 SEU-Immune Delay-Insensitive Byte Interconnect (`Foundation-0/silic0n`)

## Engineering Problem & Civilization/Industry Impact
In `Foundation-0/silic0n#14` (your just-completed work in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_silic0n_pr14_fix/silic0n_repo`), you proved a 254-cell delay-insensitive byte codec with `0` single-flip silent errors across `16,776,960` post-completion patterns and `1,348/1,348` killed mutants — and honestly disclosed the two fundamental real-world hardware failure modes that still block radiation-hardened / aerospace / medical-implant / automotive clockless interconnects:
1. **Simultaneous double-bit flips arriving with the word alias (`3,200/30,720`).** (Standard Dual-Rail 8-bit uses `16` wires, `8` transitions/byte, and has $d_{\min} = 2$, so every 2-bit rail-pair inversion aliases silently!)
2. **Timed single-event transient (SET) pulses** caused `248` dropped words and **`3` corrupted next-words** across `19,872` runs at the accept latch.

## Core Research Question & Exact Mathematical Target
Can we discover, algebraically structure, synthesize in Yosys 0.72, and formally SAT-prove a **clockless, delay-insensitive (DI), constant-weight byte codec ($\ge 256$ codewords)** with **minimum Hamming distance $d_{\min} \ge 4$** AND a **transient-pulse-hardened accept/completion pipeline** that simultaneously beats textbook Dual-Rail (`16` wires, `8` transitions/byte, $d_{\min}=2$) on:
- **Wire count $n < 16$** (e.g., $n = 14$ or $15$!),
- **Switching energy $w < 8$ transitions/byte** (e.g., $w = 5$ or $6$ — `25%–37.5%` less wire switching energy than Dual-Rail, with `0` clock tree!),
- **Simultaneous upset immunity:** **ZERO silent wrong outputs across ALL 1-bit, 2-bit, AND 3-bit simultaneous wire upsets** (not just post-completion single flips — also simultaneous multi-bit upsets arriving with the word!), AND
- **Transient-pulse hardening:** **ZERO next-word corruption** across exhaustive timed SET pulse injection!

## Strict Scientific Protocol (Exact Bounds -> Algebraic Structure -> Yosys Silicon -> SAT + Mutation)
Work exclusively inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_seu_d4_async_codec/` (you may read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_silic0n_pr14_fix/silic0n_repo/studies/async-vlsi-interconnect/` for reference, do NOT modify that repo!).

### Stage 1: Exact Combinatorial Frontier & Honest Prior-Art Baseline
1. Compute the exact Johnson / linear-programming / Graham-Sloane bounds on $A(n, 4, w)$ (maximum constant-weight $w$-of-$n$ code of minimum Hamming distance $d_{\min} \ge 4$) for all $n \le 20$ and $w \le \lfloor n/2 \rfloor$, finding EVERY $(n, w)$ pair capable of carrying a full byte ($A(n, 4, w) \ge 256$) AND its exact Pareto frontier in `(wires n, transitions w, delay-insensitivity)`.
   - Explicitly check:
     - $6$-of-$14$ ($n=14, w=6$): Graham-Sloane residue classes $\sum_{i \in S} i \equiv c \pmod{14}$ give $\lfloor \binom{14}{6}/14 \rfloor = 214 < 256$ — wait! Can a **structured algebraic/cyclic/coset/split-block construction** achieve $\ge 256$ codewords at $(14, 4, 6)$ (known $A(14,4,6) \ge 278$) OR at $(15, 4, 5)$ ($A(15,4,5) \ge 263$, only `5` transitions/byte!) OR $(16, 4, 5)$ / $(16, 4, 6)$ (where e.g. extended Hamming / parity-augmented `m-of-n` / product-code structure makes encoder/decoder area tiny!)?
     - Also check **dual-rail + parity** (`18` wires, `9` transitions, $d_{\min}=4$ — textbook baseline!) and **Verhoeff (1988) / Bose-Lin / Blaum-Bruck** constant-weight DI codes honestly so we know exact prior art (`N0`/`N1`/`N2`)!
2. **Gate-Area vs Wire/Energy Tradeoff (Real VLSI, Not Unsynthesizable LUTs!):**
   - An unstructured random table of 256 14-bit codewords can blow up encoder/decoder gate count and cancel wire-energy savings!
   - Find the **Pareto-optimal algebraically structured $d_{\min} \ge 4$ constant-weight byte codec(s)** (comparing e.g. structured $(14,4,6)$, structured $(15,4,5)$, structured $(16,4,6)$ / parity-checked `2×(3-of-8)` or `4×(1-of-4)` + parity, vs textbook 18-wire Dual-Rail+Parity and `silic0n#14`'s `Sparse LWC-12`), measuring **actual Yosys 0.72 synthesized cell counts**, critical-path gate depth, wire count $n$, transitions/byte $w$, and switching energy proxy $E(\lambda) = w + \lambda \cdot (\text{cells/transitions})$ across wire-to-gate energy ratios $\lambda$!
   - **Kill Gate:** If every $n \le 15$ $d_{\min} = 4$ construction requires $> 4\times$ the gate count of an algebraically clean $n = 16$ construction, report the exact Pareto curve honestly and synthesize BOTH the minimum-wire champion (`n=14` or `15`) AND the minimum-total-energy structured algebraic champion!

### Stage 2: Synthesize, Hardening-Prove, and SAT-Verify the Winning Codec in Yosys 0.72
1. Write clean, synthesizable Verilog/SystemVerilog (`seu_d4_codec_ref.sv`) for the winning $d_{\min} \ge 4$ DI codec AND its **transient-pulse-hardened completion + accept latch** (e.g., dual-interlocked / redundant C-element / glitch-filtered valid handshake — prove whether single timed SET pulses can EVER corrupt the next word!).
2. Synthesize with **Yosys 0.72** (`yosys_seu_d4_check.py`) to gate-level netlist (`seu_d4_netlist.json`) and run **formal Yosys SAT proofs** proving:
   - Exact round-trip bijection on all 256 byte values (`decode(encode(b)) == b`, `valid == 1`).
   - Exact constant weight $w$ on all 256 codewords and exact pairwise Hamming distance $\ge 4$ on all $\binom{256}{2} = 32{,}640$ codeword pairs!
   - **ZERO silent wrong outputs under ALL 1-bit, 2-bit, AND 3-bit simultaneous wire upsets arriving with the word** (formal SAT proof on BOTH RTL and gate-level netlist: $\forall b \in \{0..255\}, \forall e \text{ with } 1 \le \mathrm{wt}(e) \le 3: \text{valid}(\text{encode}(b) \oplus e) = 0$!!).
   - **Post-completion / spacer / reset wire patterns:** exhaustive fault verification (`0` silent errors).
   - **Timed SET pulse sweep** (exact comparison against `silic0n#14`'s `19,872`-run timed pulse harness: report exact dropped words and next-word corruptions — target `0` next-word corruptions!).
   - **Gate-level mutation testing:** report exact killed/total mutants (target `100%` kill rate on all non-equivalent gates, documenting any remaining gaps honestly!).

### Stage 3: Strict Verification, 3-Mode R4 Parity & Clean Packaging
- Run all Python verifiers in 3-mode R4 parity (`PYTHONDONTWRITEBYTECODE=1`, `-I -B`, `-I -O -B`, `-I -B -W error`, ZERO bare `assert`s, exit 0, empty stderr, identical deterministic stdout SHA-256).
- Generate `SHA256SUMS` and verify `sha256sum -c SHA256SUMS` passes 100%.
- Ensure ZERO `/home/` host paths, ZERO secrets, ZERO `__pycache__`, ZERO vendor/model names in the output artifacts.
- Write:
  - `PROOF_AND_PARETO_D4_ASYNC.md` (full mathematical bounds, algebraic codec construction, honest prior-art comparison against Verhoeff/Blaum-Bruck/Dual-Rail+Parity/`silic0n#14`, Yosys gate counts, SAT proofs, timed-pulse results, and explicit limitations)
  - `FINDINGS.md` (`<=30` lines executive receipt with exact `(n, w, d_min, Yosys cells, 1/2/3-bit SAT proof result, timed-pulse next-word corruptions, mutant kill rate, 3× R4 SHA-256)`).
