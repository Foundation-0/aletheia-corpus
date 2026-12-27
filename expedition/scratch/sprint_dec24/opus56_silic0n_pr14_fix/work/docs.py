import os
S=os.environ['S']
class Doc:
    def __init__(s,n): s.p=S+'/'+n; s.t=open(s.p).read()
    def R(s,a,b):
        if s.t.count(a)!=1: raise SystemExit("%s: count %d for: %s"%(s.p[-20:],s.t.count(a),a[:90]))
        s.t=s.t.replace(a,b)
    def save(s): open(s.p,'w').write(s.t)
d=Doc('async_codec_ref.sv')
d.R("// valid_o and illegal_o are never high together once the logic has settled.\n","""// valid_o and illegal_o are never high together once the logic has settled.
// Consumer rule: read data_o while valid_o is high and steady, raise ready_i, wait for valid_o to
// fall, and keep the word only if illegal_o is low. Then drop ready_i.
""")
d.save()

d=Doc('README.md')
d.R("They win only when the synchronous side must pay for its own timing wire and words are short. With a free clock, every delay-insensitive code is strictly beaten.",
"With a free clock, every delay-insensitive code is strictly beaten. They can win only when the synchronous side must pay for its own timing wire (a strobe), and then the winner depends on the wire count, the coupling and the kind of synchronous code.")
d.R("It prints 73 exact results, 13 SymPy results and 9 negative controls. Run","It prints 89 exact results, 13 SymPy results and 11 negative controls. Run")
d.R("- `ASYNC_VLSI","""- `verify_codec_faults.py` attacks the codec gates: every set of wire flips after completion (16,776,960 cases), timed pulses on the running link, and 1348 changed-gate copies that the tests must reject. Plain Python, about 30 seconds on 8 cores. Its output is `codec_faults.out`.
- `yosys_check.py` rebuilds the netlist from the RTL, checks it byte for byte and proves eight decoder properties for all states and inputs. It needs Yosys (0.72 was used). Its output is `yosys_check.out`.
- `ASYNC_VLSI""")
d.R("gate-level netlist bound to the RTL by SHA-256.","gate-level netlist (encoder 77 cells, decoder 177 cells), bound to the RTL by SHA-256.")
d.R("4. When the synchronous side pays one strobe wire, delay-insensitive codes win for short words and lose once a strobe is shared across two or more byte lanes.\n5. The Pareto frontier for 8-bit words contains no delay-insensitive code when the clock is free or when the async side also pays its acknowledge wire.\n",
"""4. When the synchronous side pays one strobe wire, sharing that strobe across byte lanes does not settle the matter by itself. An 8-bit delay-insensitive code copied once per lane does lose its lead when two lanes share a strobe (X10). A delay-insensitive word as wide as the strobe's own word can still win: at 16 bits, 1-of-16 x4 needs 4 toggles against 4.33, and 6-of-27 needs 6 against 6.37 (S5, S6). These wins are over strobed codes that use the same word list in every bus state.
5. The Pareto frontier for 8-bit words contains no delay-insensitive code when the clock is free or when the async side also pays its acknowledge wire. When only the strobe is charged, strobed codes that pick their words from the current bus state remove `4-of-11` for L = 1, 2, 4, 5 and `sparse-14` at every L tested. `1-of-16 x2` beats every possible one-strobe code on the same tracks for L = 0 to 4; L = 5 is open (F7 to F9).
""")
d.R("Distance-4 codes have zero exposure.","A constant-weight code with distance 4 has zero exposure. Distance 4 alone is not enough: {0111, 1000} has exposure 1/5 (E4a).\n7. After completion, the S2x8 decoder refuses the word if any wire changes before the consumer takes it. It drops `valid_o`, raises `illegal_o` and holds `data_o`.")
d.R("Only the link wires are delay-insensitive;","Two flips that arrive together with a word can form another legal word, and no decoder can see that. A pulse that hits the accept latch at the same moment as `ready_i` can lose a word, but never delivered a wrong one in our runs. Only the link wires are delay-insensitive;")
d.save()

d=Doc('FINDINGS.md')
d.R("Async (DI) codes win only when sync must pay for its own strobe and words are short.","Async (DI) codes can win only when sync must pay for its own strobe, and then it depends on wires, coupling and the sync code.")
d.R("4. **Strobe charged, best vs best** (b<=5, n<=10):","4. **Strobe charged, against sync codes with one word list for all bus states** (b<=5, n<=10):")
d.R("5. **Amortisation kills the win:** 1-of-4 ties the 3-wire LWC at exactly 8 bits per strobe and loses beyond. Sparse-14 loses once a strobe serves 2 byte lanes.",
"5. **A shared strobe beats copied DI lanes, not all DI codes:** 1-of-4 ties the 3-wire LWC at exactly 8 bits per strobe and loses beyond, and sparse-14 loses its lead over sparse LWC-12 when 2 byte lanes share a strobe. But at 16 bits 1-of-16 x4 (4 vs 4.33) and 6-of-27 (6 vs 6.37) still win on equal tracks (S5), and wide DI words win at most wire counts from 8 to 64 bits (S6).")
d.R("Strobe charged: 1-of-16 x2, sparse-14, 4-of-11. Ack also charged: no DI code.","Strobe charged: 1-of-16 x2, plus 4-of-11 at L=0 only. State-dependent strobed codes remove 4-of-11 at L=1,2,4,5, and sparse-14 loses at every L (F7). 1-of-16 x2 beats every one-strobe code on 34 tracks for L<=4; L=5 is open (F9). FPF-11 is gone too: sparse LWC-12 with an edge strobe strictly dominates it (F10). Ack also charged: no DI code.")
d.R("S2x8 25/72; distance-4 codes 0.","S2x8 25/72; constant-weight codes with distance 4 have 0. Distance 4 alone is not enough ({0111, 1000}: 1/5).")
d.R("pass 3 delay corners x 6144 (byte, arrival order) pairs with 0 errors.","(77 + 177 cells) pass 3 delay corners x 6144 (byte, arrival order) pairs with 0 errors. After completion, all 16,776,960 (byte, flip set) cases give valid_o=0, illegal_o=1 and unchanged data. The first published decoder missed 32 of 128 single flips in one lane, 25 with wrong data.")
d.R("14. **Negative controls (9):**","14. **Tests that can fail:** all 254 one-gate swaps and 1094 other gate faults are caught, with none excused as equivalent. The first test set missed 19 of 223 swaps.\n15. **Negative controls (11 + 2):**")
d.R("OR completion fires early 32/32;","OR completion fires early 32/32 and reads 25/32 wrong;")
d.R("S2x8 is wire-minimal","3-of-14 is a DI byte code missing from the list (F11). S2x8 is wire-minimal")
d.R("73 EXACT, 13 SYMPY, 9 NEGCTL pass; about 10 s.","89 EXACT, 13 SYMPY, 11 NEGCTL pass; about 10 s. `python3 -I -B verify_codec_faults.py`: 23 EXACT, 2 NEGCTL; about 30 s on 8 cores. `python3 -I -B yosys_check.py --yosys PATH` needs Yosys 0.72.")
d.R("**R4 stdout SHA-256 (all 3 modes):** `4cf1d00818bc95e64e7cecdf3dcf635c341b446c98c8c1a7c2c24d4fae320d7a`","**R4 stdout SHA-256 (all 3 modes):** main verifier `@MAIN@`, fault tests `@FAULT@`")
d.R("`r4_{normal,optimized,warnings}.out`, `SHA256SUMS`","`r4_{normal,optimized,warnings}.out`, `verify_codec_faults.py`, `codec_faults.out`, `yosys_check.py`, `yosys_check.out`, `README.md`, `SHA256SUMS`")
d.save()

d=Doc('ASYNC_VLSI_INTERCONNECT_THEOREMS.md')
d.R("Every number here is printed by `verify_async_vlsi_interconnect.py` (tags in brackets, e.g. [O1]).","Numbers with a tag in brackets, e.g. [O1], are printed by `verify_async_vlsi_interconnect.py`. In sections 6 and 8, tags F1-F6 with the word \"faults\", U and M come from `verify_codec_faults.py`, and p1-p8 from `yosys_check.py`.")
d.R("DI wins for short words (b <= 8 in the cases below), and loses once a strobe is shared by about 2 byte lanes [S1, X8-X10, F2, F4]","No general winner. Against sync codes with one fixed word list, DI wins at most sizes [S1, S5, S6, X8, X9]. Against sync codes whose word list follows the bus state, 4-of-11 (λ>=1) and sparse-14 lose, and 1-of-16 x2 still wins for λ<=4 [F2, F7-F9]")
d.R("## 4. When timing is charged: where DI wins\n\n**S1.** The optimum DI code","## 4. When timing is charged: where DI wins\n\n\"State-independent\" means that a strobed code uses the same list of transition masks in every bus state. S1, S3-S6, X8, X9 and X10 compare against such codes only. Codes whose list follows the bus state are stronger; see F7 in section 5.\n\n**S1.** The optimum DI code")
d.R("was compared with the optimum one-strobe code on equal wires","was compared with the optimum state-independent one-strobe code on equal wires")
d.R("**S3 (amortisation).** K digits","**S3 (one code pair).** K digits")
d.R("LWC uses fewer wires for K>=2.\n","""LWC uses fewer wires for K>=2. This is a fact about 1-of-4 copied K times, not about every DI code.

**S5, S6 (one strobe shared by a wide word).** With 16 bits on one strobe and D <= 1+2λ, two DI codes still beat every state-independent strobed code on the same tracks:

| DI code | tracks | α | best strobed α |
|---|---|---|---|
| 1-of-16 x4, shielded | 68 | 4 | 141869/32768 (4.33) |
| 6-of-27, no two adjacent | 28 | 6 | 417225/65536 (6.37) |

Over all feasible wire counts n up to 8b, constant-weight DI codes of this kind win at 49 of 51 (b=8), 102 of 103 (16), 151 of 155 (24), 202 of 207 (32) and 402 of 416 (64). So sharing a strobe does not decide the winner. What loses is a small DI code copied once per lane.
""")
d.R("The FTF/FPF comparisons use the first 256 codewords in numeric order; another selection could do better.","The FTF/FPF comparisons use the first 256 codewords in numeric order; another selection could do better. The win does not extend to strobed codes that follow the bus state [F7].")
d.R("**X10.** The win over sparse LWC disappears when one strobe serves 2 or more such lanes, since 377/128 + 1/2 < 941/256.","**X10.** The win over sparse LWC disappears when one strobe serves 2 or more copies of this 8-bit lane, since 377/128 + 1/2 < 941/256. A wider DI word can win it back [S5].")
d.R("add T(1+2λ)/8 to E/bit and 1-2 tracks to W for every \"free\" row.","add T(1+2λ)/8 to E/bit and 1-2 tracks to W for every \"free\" row (2 with a shielded strobe; 1 with the strobe on an edge wire, which can raise D).")
d.R("| LWC 2x(0-or-1-of-15) shielded | free |","| LWC-13 (lightest 256) | free | 14 | 1 | 661/256 | 1+4λ | 661/2048 | 1983/2048 | 3305/2048 | 5949/2048 | 7271/2048 | 1003/1664 |\n| LWC 2x(0-or-1-of-15) shielded | free |")
a=d.t.index("**Frontier on (E/bit"); b=d.t.index("FPF-11 is 1+3λ here")
d.t=d.t[:a]+"""**Frontier on (E/bit, D, bits/track/slot), at λ = 0, 1, 2, 4, 5.** The DI codes on it are:
- A: none [F1].
- B: `1-of-16 x2` at every λ, and `4-of-11` at λ=0 only [F2].
- C: none [F3].

**Strobed codes that follow the bus state [F7].** From each bus state u, take the 256 next states with the lowest cost(u,v) + h(v) - h(u). Here h is a multiple of the number of neighbouring wires that sit at different levels. The h terms cancel along any path, so the mean energy is at most the worst per-state average. This gives exact upper bounds on word energy, strobe included:

| λ | 10 wires + strobe in the middle (12 tracks, D<=1+4λ) | 4-of-11 (12 tracks, D=1+4λ) | 12 wires + shielded strobe (15 tracks, D<=1+2λ) | sparse-14 (15 tracks, D=1+2λ) |
|---|---|---|---|---|
| 1 | 3057/256 | 12 | 10739/1024 | 2823/256 |
| 2 | 1259/64 | 20 | 8781/512 | 4705/256 |
| 4 | 2235/64 | 36 | 7769/256 | 8469/256 |
| 5 | 10887/256 | 44 | 37777/1024 | 10351/256 |

At λ=0 every D is 1. There sparse-14 loses to strobed LWC-13 (917/256 < 941/256) [F7a], and 4-of-11 stays, because no one-strobe code on 12 tracks gets below 259/64 > 4 [F8].

**What survives [F9].** A transition of weight w in r runs costs at least w + 2λr, and the strobe is always one of the switching wires. Counting the 256 cheapest such masks bounds every one-strobe code, whether or not it follows the state. On 34 tracks the floor stays above the 2+4λ of `1-of-16 x2` for λ = 0, 1, 2, 3, 4. At λ=5 the floor is 5543/256 < 22, so that case is open.

**Strobe on the edge [F10].** Every strobed code is now tried with a shielded strobe and with the strobe on an edge wire, using its exact class; none is left out. Sparse LWC-12 with an edge strobe (14 tracks, D=1+3λ, α=505/128) strictly dominates FPF-11 with a shielded strobe for every λ>=0. FPF-11 with an edge strobe is 1+4λ and is dominated too, so FPF-11 is on frontier B at no tested λ.

**Limit of the list [F11].** 3-of-14 without three wires in a row is also a DI byte code (α=3, 15 tracks, D<=1+3λ). At λ=0 no one-strobe code on 15 tracks reaches it. For λ>=1 we have no exact result for it, so \"the only DI codes left\" is a statement about the table.

"""+d.t[b:]
d.R("- **After completion**, a constant-weight code detects every single flip (rate 1).","- **After completion**, a constant-weight code detects every single flip (rate 1). The receiver must still act on it: the first published S2x8 decoder let 32 of 128 such flips through in one lane, 25 with wrong data. Section 8 describes the fix.")
d.R("- **Fix [E4].** One upset completes a wrong word only if |s∩t| = m-1, i.e. at distance 2. A constant-weight code with distance >= 4 has exposure 0. The four-word 3-of-6 code does this at a cost of 6 wires for 2 bits.",
"""- **Fix [E4, E4b, E4c].** One upset can turn s into t only if t has exactly one wire that s lacks. So the exposure is 0 exactly when every ordered pair of words has |t minus s| >= 2. For a constant-weight code this is the same as distance >= 4. The four-word 3-of-6 code does this at a cost of 6 wires for 2 bits.
- **Distance 4 alone is not enough [E4a].** {0111, 1000} is an antichain with distance 4 but mixed weights, and its exposure is 1/5.
- S2x8 has constant weight 2 but distance 2, so its exposure is not 0 [E4d, E4e].""")
d.R("5. *Why does it stop winning?* One strobe is shared across lanes, but each DI lane pays its own antichain loss (S3, X10).","5. *Why can it stop winning?* One strobe is shared across lanes, but each copied DI lane pays its own antichain loss (S3, X10). A DI word as wide as the strobe's word pays that loss once, and often still wins (S5, S6).")
d.R("For short words that toggle costs more than Sperner's loss (S1).","That toggle often costs more than Sperner's loss (S1, S6), unless the sync code also follows the bus state (F7).")
d.R("S2x8 needs one extra AND and two C-elements per lane.","S2x8 needs two C-elements and a small word check per lane.")
a=d.t.index("**Architecture.**"); b=d.t.index("**Synthesis guidance.**")
d.t=d.t[:a]+"""**Architecture.** Encoder: 4-phase request in, toggle flops out, stalls until the ack phase matches. Decoder: OR per half, C-elements per lane and a C-element tree across lanes detect completion. Completion closes the capture latches `cap`. The word is decoded from `cap` XOR `prev`, never from the live wires.
`valid_o` is high only while three things hold: completion, both captured lanes are codewords (exactly 2 toggled wires each, never {3,4}), and the live wires still equal `cap`. Otherwise `illegal_o` is high. `prev` updates only after the consumer accepts, and the ack toggles only after completion has returned to zero.
`cap` and `prev` are intended latches. The C-elements are intended gate loops.

**Consumer rule.** Read `data_o` while `valid_o` is high and steady, raise `ready_i`, wait for `valid_o` to fall, and keep the word only if `illegal_o` is low.

**Verification of normal operation.**
- Yosys `synth` succeeds for LANES = 1, 2, 4. Apart from ABC's note about combinational blocks, its only warnings are the intended C-element and handshake loops.
- `async_codec_netlist.json` is the Yosys gate netlist (`techmap`, no ABC): encoder 77 cells, decoder 177 cells, bound to the RTL by SHA-256 [R1]. The Python simulators run those gates.
- Encoder: all 256 bytes [R2]. Decoder: all 256 patterns of a lane; the 231 illegal ones are flagged and refused [R3]. All 65,536 patterns of both lanes [faults B2].
- End to end: 3 gate-delay corners x all 6144 (byte, arrival order) pairs, 0 errors [R5]; near-zero ack delay also passes [R6].
- Negative controls: a missing wire stalls and never lies [N1]; NRZ-4+strobe under skew fails at rate 49/80 [N2]; OR-gate completion fires early in 32/32 orders and reads a wrong nibble in 25 [N3].

**Flips after completion (`verify_codec_faults.py`).** \"Undetected\" means `valid_o` high and `illegal_o` low after the flip.

| flips between completion and acceptance | cases | undetected, first decoder | wrong data, first decoder | both, this decoder |
|---|---|---|---|---|
| single, one lane | 128 | 32 | 25 | 0 |
| single, both lanes, all bytes | 4,096 | 1,024 | 800 | 0 |
| double, both lanes, all bytes | 30,720 | 4,736 | 4,655 | 0 |
| every non-empty flip set, all bytes | 16,776,960 | not run | not run | 0 |

Yosys also proves p1-p8 by SAT, on the RTL and on the gates, for every value of the wires and of the stored state. Among them: `valid_o` implies constant weight 2 per lane and correct data (p1, p2), and any wire difference before acceptance forces `valid_o` low and `illegal_o` high (p4). A deliberately false claim is refuted, so the proofs are not empty.

**Limits of the protection.**
- Flips that arrive with the word are a property of the code. No single flip gives a codeword, but 3200 of 30,720 double flips do, and no decoder can see them [faults F6].
- Timed pulses on the running link, 19,872 runs with random gate delays: the attacked word was never delivered wrong or twice (4,134 times with the first decoder) [U2]. In 248 runs the word was lost. Each time the pulse met `ready_i` at the accept latch and left a runt pulse there, which is metastability [U3]. In 3 runs the pulse outlived acceptance and damaged the arrival of the next word.
- The last few gate delays before `cap` closes count as \"before completion\".

**Can the tests fail? [M0-M2]** Each mutant changes one gate, and port-level tests must notice.

| mutants | first test set | this test set |
|---|---|---|
| one gate swap per cell | 204 of 223 caught | 254 of 254 caught |
| all: swaps, stuck outputs, stuck inputs, broken latches and flops | not run | 1348 of 1348 caught |

No mutant is excused as equivalent. Gates whose loss could not be noticed, such as a reset in every C-element, were removed. The last eight survivors needed slow-gate tests: one lane or one latch 60 gate delays late.

"""+d.t[b:]
d.R("2. Only the link wires are delay-insensitive. Inside each module we assume gates settle faster than a handshake: data-to-`valid_o` decode, mask-to-`fire` setup, and `prev` closing before the next token. Constrain these three paths.\n3. Exclude the C-element and `prev` loops",
"2. Only the link wires are delay-insensitive. Inside each module we assume gates settle faster than a handshake: completion-to-`cap` closing, decode to `valid_o`, mask-to-`fire` setup, and `prev` closing before the next token. Constrain these four paths.\n3. Exclude the C-element, `tok`, `cap` and `prev` loops")
d.R("4. `illegal_o` may pulse while wires settle. Sample it with `valid_o`.","4. `illegal_o` may pulse while wires settle. Read it as the consumer rule says, after `valid_o` has fallen.")
d.save()
