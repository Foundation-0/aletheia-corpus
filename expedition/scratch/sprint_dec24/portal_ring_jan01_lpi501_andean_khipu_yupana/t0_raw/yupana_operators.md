# Yupana `{1,2,3,5}` — bare operator, measured

Script: `t0_raw/yupana_carryfree.py`. Machine-readable dump: `t0_raw/yupana_carryfree_results.json`. Re-run with `python3 t0_raw/yupana_carryfree.py`. Exit status is nonzero if any identity fails. Every arithmetic check below is exact integer arithmetic.

Three different objects share the folio drawing. They are not one algorithm.

## 1. Attested structure

Felipe Guaman Poma de Ayala, *El primer nueva corónica y buen gobierno* (1615), folio 360 (his numbering; a later pencil renumbering has been read as 362). The drawing is a counting grid beside a khipukamayuq. Circles are grouped, per row of compartments, as **5, 3, 2, 1**, some filled, some open. Sum of those drawn counts: **11**.

Archaeological stone and clay multi-compartment boards are a second corpus. Radicati di Primeglio separated them from this drawing. No Inca arithmetic manual survives. The folio is a colonial picture of a board, not a worked example with a stated radix.

## 2. Modern readings (labeled, not attested practice)

These disagree with each other. Kak (Indian Journal of History of Science, 2019) is the secondary summary used for the weight lists; the primary proposals are the ones named.

| Reading | What it assigns | Number it actually sums to |
| --- | --- | --- |
| Drawn dots on fol. 360 | counts 5, 3, 2, 1 | **11** |
| Wassen 1931, as reported by Kak | column weights 1, 5, 15, 30 | **51** |
| Mendizábal 1971, as reported by Kak | proportions 1, 2, 3, 5 | **11** if each weight is taken once |
| De Pasquale 2001 | Fibonacci-shaped seeds, base 40 | seed values `5·5+3·3+2·2+1·1` = **39**, with his saturation story naming the base **40** |
| Radicati; Burns Glynn 1981 | decimal columns (Burns: one column as memory) | powers of 10, seeds of value 1 in the Radicati line |

De Pasquale's base-40 system is a modern reconstruction. Khipu records are organized decimally, which makes base 40 a poor fit for an unstated Inca standard. Nothing below treats base 40, or the Fibonacci recurrence, as proven Inca practice.

Wassen / Radicati / Burns / Mackey are not a single `{1,2,3,5}` school. Mackey's published work is the administrative and khipu record. The sentence "most historians read `1+2+3+5=11` as built-in decimal carry headroom" over-assigns that formula.

## 3. Bare operator (mathematical extraction)

Weights `(1, 2, 3, 5)`, one 0/1 token each. Column value is the subset sum. Radix 10.

Subset sums hit **every** integer in `0..11` and miss `12`. Four values have two masks:

| value | masks (bits of 1, 2, 3, 5) |
| --- | --- |
| 3 | `0010` and `1100` (`3` and `1+2`) |
| 5 | `0001` and `0110` (`5` and `2+3`) |
| 6 | `1001` and `1110` |
| 8 | `0011` and `1101` |

16 masks, 12 values, 4 collisions. A checksum of the **integer** is invariant under `1+2→3` and `2+3→5`. A checksum of the **raw mask** is not.

### 3.1 Closure lemma, checked exhaustively

Digits stay in `0..11`. Two-step add, every column in parallel:

1. `s = x + y` (0..22). Transfer `t' = s // 10` (0..2). Interim `w = s % 10` (0..9).
2. `z = w + t`, where `t` is the neighbor's transfer. Then `z ∈ 0..11`.

`z` at column `i` depends on the two digits at `i` and the two digits at `i-1`. Wire span is one column.

Exhaustive quadruples `(x, y, x_neighbor, y_neighbor)`:

| digit set | cases | failures | largest `z` seen |
| --- | --- | --- | --- |
| `{0..11}` | 20736 | **0** | 11 |
| `{0..10}` | 14641 | **12** | 11 |

`11` is necessary and sufficient for this two-step to be closed. The 12 failures of `{0..10}` are exactly the cases that produce `z = 11`. The legal set hits `z = 11` in 84 quadruples, so the bound is tight.

Adding two **already canonical** decimal digits (0..9) never stores an 11. On 20000 random pairs below `10^16`, the fraction of results containing an 11 is **0**. Headroom 10 is enough for one canonical add (`w ≤ 9`, incoming transfer `≤ 1`, sum `≤ 10`). Headroom 11 is what lets you add again without first normalizing. That is the iterated-redundant case. Eleven drawn circles on fol. 360 and this minimal closed digit max are the same integer and two objects. The closure is an algebraic fact about these weights. It is not a quotation from an Inca text.

Same shape as Avizienis (IRE Trans. Electronic Computers, 1961): radix `b ≥ 3`, digits `{-a..a}` with `b/2 < a ≤ b-1`, two local steps, influence radius 1. Checked here for radix 10, `a = 6`: **0** closure failures. The unsigned set `{0..11}` is the one-sided cousin of that lemma. It is the same algebra. It is not a genealogy. Cauchy's signed decimal digits and Avizienis's adder are European circuit results. The folio is not their ancestor.

Carry-save is a third object: a 3:2 compressor, two wires per bit, used when many operands are reduced, followed by a carry-propagate add. A two-operand `{0..11}` add does not need it.

### 3.2 Token rewrites inside one column

Priority rules, one per round, value preserved, on the sum of two 0/1 boards (256 pairs, counts in `{0,1,2}`):

`1+1→2`, `2+2→1+3`, `3+3→1+5`, `5+5→10` (export one carry coin), `1+2→3`, `2+3→5`, else strip a subset summing to 10.

Max rounds **9** (both masks 15: every compartment filled). Histogram: 0 rounds ×33, 1×34, 2×41, 3×53, 4×36, 5×32, 6×19, 7×4, 8×3, 9×1. Value failures: 0. Nine rounds is a constant, because a column has a constant number of tokens. It is a worse constant than the two-step digit add.

### 3.3 Influence and carry runs

Random flip of one digit by `+1` on length-24 redundant registers (4000 trials): the output moves at an offset of **at most 1**. Witness: `5+5` at the low column gives digits `[0,1,0,0]`; `4+5` gives `[9,0,0,0]`. Columns 0 and 1 change. Column 2 does not.

The all-11 register plus one changes **only column 0**. Both `11` and `12` emit transfer 1, so the neighbor absorbs the same transfer. Radius 0 on that family is real and must not be quoted as the general radius. The general radius is 1.

If the result is then normalized to digits `0..9`, the carry run is ordinary decimal:

| experiment | carry run |
| --- | --- |
| 20000 random pairs, each `< 10^16`, binary ripple | min 2, p50 9, p90 14, p99 22, max 46, mean 9.23 |
| same pairs, after normalizing the redundant sum to 0..9 | min 0, p50 1, p90 2, p99 3, max 5, mean 0.634 |
| constructed `10^64 - 1` plus 1, canonical decimal | **64** |
| constructed `2^64 - 1` plus 1, binary ripple | **65** |
| constructed 64 columns of 11, plus 1, redundant form kept | places that change: `[0]` |

Average-case canonical decimal chains on these samples are short. The worst case is still the full length. The O(1) statement is true only while digits are allowed to remain in `0..11`.

### 3.4 Density

Four tokens store one decimal digit: `4 / log2(10) = 1.204` bits of storage per bit of integer. Overhead against binary of the same integer: **20.4%**.

## 4. Zeckendorf, measured, and the O(1) claim

Places `w[0]=1, w[1]=2, w[k]=w[k-1]+w[k-2]` (standard Zeckendorf: `F2=1, F3=2, F4=3, F5=5, ...`). Greedy encoding, no two consecutive 1s. Identity used by the local rule: `2 w[k] = w[k+1] + w[k-2]` for `k ≥ 2`, with the low end specialized (`2·1 = 2`, `2·2 = 1+3`). That identity touches four indices. **Window width 4 is real. Window width is not depth.**

Snapshot cellular automaton (fires chosen from the pre-round digits; a destination is not re-read as a source in the same round). A carry advances a bounded number of places per round. Exhaustive: every pair of summands in `0..80` (6561 pairs) normalizes to the greedy Zeckendorf value. Failures: **0**. Median snapshot rounds on those small pairs: 2. Max on those pairs: 10, at `(65, 80)`.

That median is the wrong witness. Two families:

**All-ones, flip the low token.** The canonical words differ at places 1 and 2. `_radius` (max − min) is **1**. The highest changed index is **2**. The snapshot schedule finishes in **1** round, at every length tried (2 through 24). Quoting only this family would fake an O(1) theorem.

**Alternating `0,1,0,1,...` plus one at the low place.** Canonical encodings of `v` and `v+1` differ across a radius that grows with the length:

| pairs | input places | dependence radius | snapshot rounds | lower bound if each round covers at most 4 places |
| --- | --- | --- | --- | --- |
| 2 | 4 | 3 | 2 | 1 |
| 4 | 8 | 7 | 4 | 2 |
| 8 | 16 | 15 | 8 | 4 |
| 12 | 24 | 23 | 12 | 6 |
| 16 | 32 | 31 | 16 | 8 |
| 24 | 48 | 47 | 24 | 12 |

Rounds equal the number of pairs. A fixed window cannot normalize this family in O(1) rounds. Fan-in 2 then also forces circuit depth `Ω(log n)`, because the high place depends on the low place.

Ahlbach, Usatine, Frougny, Pippenger (Fibonacci Quarterly, 2013; arXiv:1207.4497): canonical Zeckendorf addition is three automaton passes, one of them a width-4 window, linear time, and a prefix circuit of size `O(n)` and depth `O(log n)`. That upper bound is a citation. This script did not rebuild their automaton. The snapshot schedule is the thing that was run.

Frougny, Pelantová, Svobodová (Theoretical Computer Science, 2011): on the **signed** alphabet `{-1,0,1}`, Fibonacci addition has a constant-time parallel algorithm. That is a different representation from canonical non-adjacent 0/1. It was not re-implemented here. It must not be used to rescue the O(1) claim for the canonical form.

Density, places needed for `2^b - 1`:

| binary bits | Zeckendorf places | extra |
| --- | --- | --- |
| 16 | 24 | 50% |
| 32 | 47 | 46.9% |
| 64 | 93 | 45.3% |
| 256 | 370 | 44.5% |

Asymptotic extra is `1/log2(φ) - 1 = 44.0%`, with `log2(φ) = 0.694`. The Fibonacci recurrence is what costs this 44%. The decimal closure lemma does not use it.

## 5. RNS, recomputed on a kernels#128-shaped pool

Moduli: `256` and the eight 16-bit primes `32771, 32779, 32783, 32789, 32797, 32801, 32803, 32831`. Product width **129 bits** (this pool, not the 136-bit pool quoted in LPI-498).

Channel add: `(a_i + b_i) mod m_i`. Cross-channel carry: **0**. Checked against the integer sum reduced mod `M`.

Reconstruction of `M - 1`:

| method | bits |
| --- | --- |
| explicit CRT sum before `mod M` | 145 (**+16** over the modulus) |
| Garner mixed-radix digit | **≤ 16** |
| Garner Horner assembly | 129 (**+0**) |

Same qualitative split LPI-498 reported on its larger pool (CRT overshoot versus a digit-width Garner stage). The integers differ because the pools differ. Yupana is not mixed-radix and does not need this reconstruction. Garner is how you leave RNS. It is not a competing adder.

## 6. Gate depth, same basis for every figure

Basis: AND/OR/NOT delay 1, XOR delay 2. Explicit circuits, not a synthesizer.

| circuit | depth |
| --- | --- |
| ripple 32 | 66 |
| Kogge–Stone 8 / 16 / 32 / 64 / 256 | 10 / 12 / 14 / 16 / 20 |
| yupana cell as binary decode + compare + subtract + absorb | **46** |

The 46 is a ripple-shaped implementation of "form the subset sum, divide by 10, add the neighbor transfer." It is an upper bound on that formula, and it already loses to a 32-bit prefix adder (14) and to a 256-bit prefix adder (20). No shallower gate netlist was built here, so no gate-delay win over Kogge–Stone is claimed. The boolean cone of one redundant digit is 16 input bits (two columns, four tokens, two operands), whose fan-in-2 lower bound is 4. The gap between 4 and 46 was not closed.

## 7. Emulation on a binary ALU that already has an adder

Counts are scalar operations if the encoding is emulated. One native add is the baseline. Python wall time was not used; the interpreter is not a tensor core.

| width | native add | `{1,2,3,5}` scalar ops | Zeckendorf 3-pass window ops | RNS channel mod-adds, stay in residue |
| --- | --- | --- | --- | --- |
| 32-bit range (10 decimal digits) | 1 | **40** | 564 (47 places) | 3 |
| 64-bit (20 digits) | 1 | **80** | 1116 | 5 |
| 256-bit (78 digits) | 1 | **312** | 4440 (370 places) | 17 |

## 8. Comparison with the neighboring operators

**Fāngchéng red/black rods (LPI-498).** Signed counters for fraction-free integer elimination. Red/black is a sign. The operator is row reduction over `Z`. It does not absorb a positional carry. Already deduped there as heritage linear algebra. No shared latency claim with this adder.

**Brahmagupta vallī / Garner (LPI-496, measured again in §5).** Mixed-radix reconstruction. On this 129-bit pool the digit stage stays inside 16 bits and the Horner value never exceeds the modulus, while the explicit CRT sum uses 145 bits. That is a bit-width result about leaving RNS. The yupana cell never enters RNS.

**Egyptian smooth-auxiliary unit fractions (LPI-500).** Their measured Pareto: `{2,3,5}`-smooth reciprocal codebooks are 2.5× to 4.2× worse in `L∞` error per bit than dyadic splits on `[0.5, 1]`, and the 2-slice FP8 E4M3 split (`X = X̂ + 2^{-6} R̂`, max error `9.75e-4`) is the approximate tensor-core object. `{1,2,3,5}` here is exact integer headroom, not a quantizer. Both structures lose on dyadic silicon. They win as local exact rules when the machine's native constants are the seeds, or the denominators, rather than powers of two.

**kernels#128 RNS + mockingbird 2-slice FP8.** RNS channel add is the carry-free exact algorithm that matches a binary ALU: fixed channel width, no 20% token tax, no 44% Fibonacci tax, reconstruction deferred. FP8 2-slice is the approximate GEMM algorithm. A `{1,2,3,5}` encoding has no int8 tensor-core datapath. Emulating it costs the factors in §7.

## 9. Falsifier

On int8 / int32 / int64 CMOS and on GPU tensor cores, `{1,2,3,5}` and canonical Zeckendorf offer no throughput win and no demonstrated latency win over a prefix adder, and they lose to RNS when the integer is wide and the algorithm can stay in residue form.

The measured local property is different, and it is real. While the digit is allowed to stay in `0..11`, a change at column `i` is visible only at columns `i` and `i+1`. The physical, optical, neuromorphic, or reversible cellular schedule that can pay for a 4-token rule and cannot pay for a prefix wire of span `n/2` is the setting where that radius matters. Kogge–Stone on 32 bits has a wire span of 16 bit-positions in the same model that gives it depth 14. The redundant decimal step has wire span 1. That comparison is about wires, not about an opcode on an existing ALU.

Canonical Zeckendorf does not inherit the radius. On the alternating family the dependence radius is 47 places at 24 pairs, and the snapshot schedule takes 24 rounds.

## 10. Reply checks (`t0_raw/yupana_reply_probe.py`)

Neon's density figure on 200 integers in `[2^30, 2^31)`, after the same 64 prior RNG draws, reproduces exactly once the padding zero on the Fibonacci encoding is removed: mean Zeckendorf length **44.24**, binary length **31.00**, ratio **1.4271×**, against `log_φ(2) = 1.4404`. That bloat number stands.

The sweep counter does not. Replaying the in-place walk on the 50 pairs that counter actually uses (`range(0, 100, 2)`) gives max **7** and mean 3.74. On those same pairs a snapshot round, which does not read a digit it just wrote, has max **21** and mean 8.58. On the alternating family the in-place counter itself grows without a cap: sweeps = 2, 4, 8, 12, 16, 24, 32 at that many pairs, and one sweep rewrites a span of only 2 places. Max 7 is the maximum on that random sample. It is not a constant depth.

Knot interface, using the constraint that a cord place accepts a digit in 0..9:

| state | landing |
| --- | --- |
| mask aliases of 3, 5, 6, 8 (`1+2→3`, `2+3→5`) | same integer, digit in 0..9, a place can be tied |
| place value 10 or 11 | no digit in 0..9 |
| `5+5→10` after the carry has left | source place is 0 (empty place) and the next place is +1, both inside 0..9 only if the next place had room |

One column of two 0/1 boards reaches a value in 0..9 in at most 9 priority rounds (measured earlier). Across places, a snapshot that moves a carry one column per round takes **63** rounds on 64 nines plus one, and `k+1` rounds on a literal 10 followed by `k` nines. On 5000 random canonical pairs below `10^16`, the redundant sum contains a 10 in 52.3% of cases and an 11 in 0%; clearing those 10s takes mean 0.592 snapshot rounds, max 4. The average case is short. The tie is not allowed until the long case has also finished.

## 11. What is tied, and where a yield sits

The cord is tied from the integer in 0..9. The 4-bit mask is discarded at that step. Swapping masks inside {3, 5, 6, 8} leaves the integer, and therefore every sum of decoded values, unchanged. The four bits are not stored beside the integer. A second cord that compared the bits would see the swap. That second cord is not part of this operator.

A yield weight stays outside the rewrite when it is a global scalar on a count of *tupu*: the adder still adds integers, and the radix-10 transfer is unchanged. The same scalar on every compartment of one column factors out, so `1+2→3` and `2+3→5` survive inside the column. Unequal compartment yields do not. With multipliers `(1, 1/10, 1, 1)`, the mask `1+2` totals `6/5` and the mask `3` totals `3`, gap `−9/5`. A carry of 10 from a column of yield 1 equals +1 on the next column only when that next unit is exactly 10. The same yield on the next place leaves a gap of 9. The ratio that preserves the carry is the decimal place weight, not a subsistence ratio.

## 12. What this seat will defend

- Folio dots `5,3,2,1` summing to 11: attested as a drawing.
- Decimal headroom closure of `{0..11}`: proved by exhaustion, 0 failures in 20736, and 12 failures if the set stops at 10.
- Inca use of that closure, of base 40, or of Zeckendorf: not attested. Hold.
- CMOS / tensor-core injection: falsified on the counts in §7 and §6. Hold.
- Local radius-1 schedule: the part worth keeping, as a cellular-automaton adder, beside RNS rather than instead of it.
