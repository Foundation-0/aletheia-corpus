# Distance-4 constant-weight byte link: theorems, bounds and gate counts

Labels in brackets are the lines printed by `verify_seu_d4.py` (recorded in `verify.out`) or `yosys_seu_d4_check.py` (`yosys.out`).
`n` = wires, `w` = wire transitions per byte, `d` = minimum Hamming distance, `L` = checker depth in gates.

## 1. What dominates what

| code | n | w | d | encoder | decoder | total cells | silent wrong / all 1-,2-,3-wire upsets |
|---|---|---|---|---|---|---|---|
| **PSL14** (fewest wires) | 14 | 6 | 4 | 1391 | 1451 | 2842 | 0 / 120,064 |
| **IQ15** (reference design) | 15 | 6 | 4 | 176 | 197 | 373 | 0 / 147,200 |
| **IQ16** (fewest gates at w=6) | 16 | 6 | 4 | 92 | 131 | 223 | 0 / 178,176 |
| dual-rail | 16 | 8 | 2 | 47 | 95 | 142 | 2,048 / 178,176 |
| dual-rail + parity | 18 | 9 | 4 | 59 | 127 | 186 | 0 / 252,672 |
| 1-of-4 x5 | 20 | 5 | 4 | 89 | 150 | 239 | 0 / 345,600 |
| S2x8 x2 (`silic0n#14`) | 16 | 4 | 2 | 77 | 177 | 254 | 3,200 / 178,176 |
| sparse LWC-12 + strobe | 12 + 1 | 0..4, mean 377/128 | 1 | not built | not built | - | 17,598 / 76,288 |

All cell counts are Yosys 0.72 with `proc -norom`. Every row except the last two uses the same hardened sender and receiver, latches and
two delay macros included. S2x8 x2 has its own unhardened pipeline; it gives 254 cells with either `proc` or `proc -norom`.

**Baseline correction.** `silic0n#14` is not a 12-wire, w=4 codec. Its 254-cell design is S2x8 x2: **16 wires**, w=4, d=2. "Sparse LWC-12" is a
different item in the same study: a clocked/strobed word table, not constant weight, not delay-insensitive, d=1, with no gates. It is listed
separately for that reason, and no gate count is claimed for it.

- **Against dual-rail:** IQ15 and PSL14 are strictly better on n, w and d together. Both are **worse on gates**: 2.6x and 20x.
- **Against S2x8 x2:** IQ15 and PSL14 are better on n and d and on link-wire pulses, but **worse on w (6 against 4) and on gates**. This is not dominance.
- **Choice:** PSL14 is strictest on wires. IQ15 is the practical one: one more wire than PSL14, 7.6x fewer gates. IQ16 gives up the wire saving to save
  another 150 cells. PSL14 and IQ15 do not dominate each other.
- **Energy.** With E = w + g x cells (g = gate energy per cell, in units of one wire transition), IQ15 beats dual-rail only if g < 2/231, IQ16 only if
  g < 2/81, PSL14 only if g < 2/2700. The saving is real for long wires only.

## 2. Bounds

**Theorem 1 (Johnson) [B1, B2].** In a constant-weight code with d >= 4, two words share at most w-2 ones. Fixing one wire at 1 or at 0 gives
A(n,4,w) <= min( floor(n A(n-1,4,w-1) / w), floor(n A(n-1,4,w) / (n-w)) ), with A(n,4,1) = 1 and A(n,4,2) = floor(n/2). Evaluated exactly:

| n | w=3 | w=4 | w=5 | w=6 | w=7 |
|---|---|---|---|---|---|
| 13 | <256 | <256 | <256 | <256 | <256 (largest: 182) |
| 14 | 28 | 91 | 182 | **308** | 364 |
| 15 | 35 | 105 | **273** | 455 | 660 |

- **n = 14 is optimal:** no constant-weight d>=4 code on 13 or fewer wires holds 256 words, for any w. PSL14 attains 14.
- **w = 6 is optimal at n = 14:** w=5 allows at most 182 words. PSL14 attains (14, 6).
- **IQ15 is not proved optimal in w.** At n=15 the bound leaves w=5 open (at most 273 words). No (15,5) byte code is given or excluded here.
- **Any d>=4 code of 256 words, whatever its weights, needs n >= 13 [B4]:** puncturing gives d=3, and sphere packing gives floor(2^11/12) = 170 at n=12.
  Unordered mixed-weight codes at n=13 are not excluded.

**Theorem 2 (no constant-weight d>=4 code dominates S2x8 x2) [B3].** A constant-weight d>=4 byte code with w <= 4 needs n >= 20. So none can match S2x8 x2 on w=4 and n=16
while reaching d=4. Distance 4 has to be paid for in transitions or wires.

**Counterexample [B5].** The Graham-Sloane classes (sum of positions mod n) stop at 217 words for (14,6) and 201 for (15,5). The simplest algebraic
construction cannot replace PSL14.

## 3. Codes

**Theorem 3 (PSL14) [C5].** PSL(2,13), of order 1092, acts on the 14 points of the projective line. Three of its 91-word orbits on 6-subsets have a union of
273 words with d=4. PSL14 is 256 of them. Hence A(14,4,6) >= 273.

**Theorem 4 (IQ16, IQ15) [C1].** IQ16: four 1-of-4 symbols with XOR 0, and the group named by the top two bits complemented to 3-of-4: 64 x 4 = 256 words of
weight 3x1+3 = 6. IQ15 deletes wire 12. It keeps the 160 IQ16 words that do not use that wire and adds 96 words that have even weight in every group:
affine words with slopes {1,2,3} on three groups and one empty group.

Pairs of words by distance (32,640 pairs each):

| code | 4 | 6 | 8 | 10 | 12 |
|---|---|---|---|---|---|
| IQ15 | 4296 | 9840 | 13632 | 4176 | 696 |
| IQ16 | 3456 | 7680 | 15744 | 4608 | 1152 |
| PSL14 | 5767 | 10564 | 12946 | 2879 | 484 |

Constant weight with distinct words makes each code unordered (Sperner), so completion needs no timing assumption on the wires.

## 4. Upsets on the wires

**Theorem 5 [C2, G1, G2, SAT p1, p2, p4, p5].** The receiver accepts a pattern if and only if it is a codeword. Since d=4, every 1-, 2- and 3-wire upset of a
complete word is refused. Counts per weight 1 / 2 / 3, all with 0 silent errors:

- IQ15: 3,840 / 26,880 / 116,480. PSL14: 3,584 / 23,296 / 93,184. IQ16: 4,096 / 30,720 / 143,360.
- **Detected = all of them. Corrected = 0.** The receiver detects; it does not correct. A pulse is ridden out and the word then arrives normally. A permanent
  flip stops the link: no ack, no wrong byte.
- **Why no correction [C3].** d=4 allows either correcting 1 upset or detecting 3, not both. A correcting receiver would fix all 3,840 single upsets of IQ15
  and then miscorrect 34,368 of its 116,480 triple upsets (PSL14: 46,136 of 93,184).
- **Four upsets can alias.** The SAT control "4-wire upsets are always caught" is refuted, as it must be.

**Theorem 6 (partial words) [SAT p3, C4].** With any subset of the transitions arrived and any single upset, only the true byte can be accepted. If j transitions are
missing, any other word is at distance at least max(j, 4-j) >= 2 from the wires, so one upset is never enough.
**Two are enough when j = 2.** This happens in exactly 2 x (pairs at distance 4) cases: IQ15 8,592 of 403,200, PSL14 11,534 of 349,440, IQ16 6,912 of
460,800. The 2- and 3-upset guarantee is therefore for complete words, not for words still in flight.

## 5. Pulses

**Receiver.** The live wires reach only the capture latches. A word must stay a codeword for T1 before the latches close (`lock`). It is then checked again
while frozen, for T2, before `valid_o` rises. If a pulse was caught while closing, the check fails and the latches reopen.

**Theorem 7 (one pulse on a link wire, any start, any width).** It never causes a wrong, lost, repeated or next-word byte, given T2 > 5(L+3) in gate-delay units.
*Proof.* While the latches are closed no net depends on the wires [SAT p6]. The frozen pattern is the arrived part of the word plus at most one flip.
By Theorem 6 it is accepted only if it decodes to the true byte. If the checker still shows an old value when the latches close, it settles within
5(L+3) < T2, `lock` falls and `valid_o` never rises. After acceptance, `prev` copies the frozen word, which is the true one, so the next word starts from a
correct reference. Scope: digital gate model. Metastability of a latch hit exactly while closing is not modelled.
Values [G3]: IQ15 70 < 100, IQ16 65 < 100, PSL14 185 < 200.

**Timed sweeps, one wire hit per run.** Gate delays are random in 1..5. Pulse widths are 1, 3, 10, 30, 100 and permanent.

| design and window | runs | corrupted | dropped | runt handshakes |
|---|---|---|---|---|
| S2x8 x2, accept window [P1] | 19,872 | 3 | 248 | 2,598 |
| IQ15, accept window [P2] | 42,030 | 0 | 0 | 0 |
| IQ16, accept window [P2] | 45,408 | 0 | 0 | 0 |
| PSL14, accept window, coarse grid [P2] | 1,176 | 0 | 0 | 0 |
| S2x8 x2, whole word cycle [P3] | 16,992 | 0 | 43 | 621 |
| IQ15, whole word cycle [P4] | 29,430 | 0 | 0 | 0 |

In the hardened designs every finite pulse ended in correct delivery, and every permanent flip stopped the link. S2x8 x2 also hung after 857 finite pulses in P1.

**Ablation on IQ15, finite pulses, whole cycle [P5].** T1=T2=1: 247 hangs in 14,160 runs. T1=1, T2=100: 82 hangs in 16,920. T1=100, T2=1: 0 failures in
16,920. No setting gave a corrupted byte. So the sweep shows that T1 is needed, and that the freeze-and-recheck structure prevents corruption. It does **not**
show that T2 must be long; that condition comes from the proof of Theorem 7.

**Theorem 8 (two overlapping pulses on a partial word).** Suppose no other wire changes meanwhile. The checker can show a false word for at most the overlap plus
5(L+1) = 60 units, and it must do so for T1 = 100. So for IQ15 any overlap below T1 - 5(L+1) = **40 units is safe**. In the simulated worst-case arrangement,
every tested width (step 5) below **140** was safe, and 140 gave a wrong byte [P8]. Raising T1 widens the safe range one for one.

**Limit: pulses inside the receiver [P6, P7].** The guarantee covers link wires only. With pulses of 3, 30 or 100 units on every receiver net:

| receiver | runs | corrupted | dropped | runts | hangs | nets that can corrupt | corruptions by net |
|---|---|---|---|---|---|---|---|
| S2x8 x2 | 9,558 | 54 | 218 | 390 | 703 | 17 of 177 | data_o: 22, other gates: 30, prev: 1, tok: 1 |
| IQ15 hardened | 20,094 | 307 | 188 | 473 | 378 | 68 of 197 | cap: 30, data_o: 40, other gates: 196, prev: 30, sure: 11 |

The hardened receiver is therefore **not** immune to pulses on its own nets, and it is not better than the old one there.
Protecting it needs redundant logic (for example a triplicated or dual-interlocked `cap`/`prev`/`tok` and a checked `data_o`), which was not built.

## 6. Formal proofs and mutants

**SAT.** For each of IQ15, IQ16 and PSL14, on the RTL and on the gates: 8 receiver and 3 encoder properties. That is **66 proofs**, plus **24 false controls**, all refuted.
State nets are cut, so each property holds for every latch state and every value of the live wires. The properties are printed at the end of `yosys.out`; they
include the round trip on all bytes, refusal of all 1-, 2- and 3-wire upsets, refusal of every non-codeword, constant weight, and d>=4 on all 32,640 pairs.
A fresh synthesis reproduces `seu_d4_netlist.json` byte for byte.

**Mutants [M1].** Every cell is swapped once: AND/OR, XOR/XNOR, NOT/buffer, opposite clock edge or latch enable, and rising/falling delay.

| code | killed | exhaustive | link | survivors |
|---|---|---|---|---|
| IQ15 | 373 / 373 | 302 | 71 | 0 |
| IQ16 | 223 / 223 | 148 | 75 | 0 |
| PSL14 | 2842 / 2842 | 2775 | 67 | 0 |

"Exhaustive" compares the checker, encoder and control equations on all inputs. "Link" runs the whole link, sender steps, resets and delay contracts. No mutant
is excused as equivalent. Two kill criteria are contract checks, not wrong bytes: the ack must follow the token's fall, and all wires must launch before `src_ack_o`
falls. This is one fault model; stuck-at and multiple faults were not run.

## 7. Timing contract

- **R1.** T1 must not be cut to about one gate delay (the ablation then hangs); it also sets the double-pulse margin of Theorem 8. T2 > 5(L+3).
- **R2.** `en` falls before the capture latches reopen (1 gate against 6).
- **R3.** `req_i` stays low for at least one gate delay after `src_ack_o` falls. A sender that raises it at the same instant can launch a word twice.
- The two delay elements are black-box macros counted as one cell each. A real delay chain adds area that these counts leave out.
- Results are pre-layout. Cell counts are not area, and no power was measured.
