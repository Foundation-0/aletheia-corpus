# Phase-1 Discovery Ring Brief — `yupana-carryfree-alg` (`LPI-501`: *Yupana* Redundant `{5,3,2,1}` & Carry-Free Local Arithmetic)

**PHASE-1 DISCOVERY RING ONLY (Strict Two-Phase Wall `LPI-479`):**
NO Lean boilerplate, NO R4 packaging, NO PR drafts, NO `apros` formatting.
**STRICT LAW-5 HISTORICAL HONESTY:** Anchor strictly in the primary source — **Felipe Guaman Poma de Ayala, *El primer nueva corónica y buen gobierno* (1615, fol. 360)**, showing a $5 \times 4$ counting grid with dot patterns **`5, 3, 2, 1`** (black/white dots) + archaeological stone/clay *yupana* boards!
EXPLICITLY separate:
- **Attested historical structure:** A physical multi-compartment counting board with row compartments containing `5, 3, 2, 1` dots (most historians — Wassen, Moscovich, Mackey, Radicati — read this as a decimal or quinary-decimal redundant counting board where `1+2+3+5 = 11` gives built-in carry headroom!).
- **Modern mathematical reconstructions (explicitly labeled as such, NEVER falsely claimed as proven Inca practice!):** Nicolino De Pasquale's base-40 / Fibonacci (`1, 2, 3, 5` -> Zeckendorf-like) reconstruction and Burns's decimal column-weight reconstruction.

## Your Bare-Operator Excavation & Exact Python Experiments
Strip the `{1, 2, 3, 5}` row-weight structure to its **EXACT bare arithmetic & silicon-circuit operator** (`t0_raw/yupana_carryfree.py`):
1. **Redundant Mixed-Weight `{1, 2, 3, 5}` Carry-Free Addition (vs Binary Ripple-Carry & Avizienis Signed-Digit):**
   - Because $1+2+3+5 = 11 \ge 10$ (decimal) AND $\{1,2,3,5\}$ is a prefix of the **Fibonacci sequence** ($1+2=3, 2+3=5, 3+5=8, 5+5=10$), local reduction rules (`1+2 -> 3`, `2+3 -> 5`, `5+5 -> 10` carry!) enable **strictly local, parallel, O(1)-depth carry-absorption addition** — the exact physical-board ancestor of **carry-save / redundant signed-digit (Avizienis) adders**!
   - Test in Python: exact carry-chain length distribution, maximum parallel rewrite depth, bit/token efficiency, and error-free local normalization for:
     (a) `{1,2,3,5}` decimal redundant board (`sum = 11`),
     (b) full **Zeckendorf (Fibonacci) redundant representation** (parallel addition with $O(1)$ bounded carry propagation via local rewrite window of width 4!),
     (c) **RNS / mixed-radix carry-free silicon arithmetic (`LPI-492` / `kernels#128`)**!
2. **Sharp Comparison with `LPI-496..500` Silicon Arithmetic:**
   - Compare `{1,2,3,5}` / Zeckendorf carry-free local rewrites vs: (i) *Fāngchéng* red/black counting rods (`LPI-498`), (ii) Brahmagupta *vallī*/Garner (`LPI-496`), (iii) Egyptian smooth-auxiliary unit fractions (`LPI-500`), and (iv) our `kernels#128` RNS + `mockingbird` 2-slice FP8 (`Swarm AO`).
   - **Honest Falsifier:** On modern binary CMOS/GPU tensor cores (`int8`/`int32`), does Zeckendorf or `{1,2,3,5}` redundant encoding offer ANY real hardware win over binary carry-save + RNS, OR is its true win strictly in **low-fan-in physical/optical/neuromorphic/reversible local cellular-automaton addition** (zero long-wire carry propagation!)? Quantify honestly!

## Output & Collaboration
- Save derivations & Python scripts under `t0_raw/yupana_operators.md` and `t0_raw/*.py`.
- Actively challenge and collaborate with `@khipu-tree-checksum`, `@tupu-chakana-ceque`, and `@andean-skeptic-weaver`!
