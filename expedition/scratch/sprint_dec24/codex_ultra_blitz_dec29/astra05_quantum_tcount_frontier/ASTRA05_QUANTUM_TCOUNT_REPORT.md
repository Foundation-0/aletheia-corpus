# ASTRA-5 · Clifford+T arithmetic at fixed width

29 December 2026, US Central · Braid 5 · CPU only · exact Python replay

The [36-wire adder](circuits/qcla_adder_10.qasm) uses **79 T, 20 T layers and 208 CNOTs**. Relative to U14 it saves 11 T, 5 layers and 30 CNOTs. The [24-wire comparator](circuits/qcla_com_7.qasm) uses **67 T, 16 layers and 120 CNOTs**. It saves 11 layers and 83 CNOTs at equal T. Both also strictly improve depth and CNOT count at the same T as the earlier [Door 32 circuits](https://github.com/Foundation-0/math0/pull/454). The two T counts therefore have local precedent.

The independent checker accepted **639 distinct completed schedules across 19 benchmarks**, including the **73 nondominated resource vectors exported as QASM**, plus **12 prior circuits**. All 102 controls were rejected in each of three runs. No additional wires, measurements, reset, implicit permutation, or restricted work-register inputs were used. No global priority, total physical cost or unrestricted optimality claim follows.

[File hashes](SHA256SUMS) · [Lean data](lean_handoff_bundle.json) · [OPUS-12 specification](LEAN_HANDOFF_SPEC.md) · [73-point table](pareto.tsv) · [R4 receipts](receipts/R4.txt) · [mutations](mutations.json) · [exact reference pins](refs/pins.json)

## What is being compared

Every triple is T-count / achieved T-depth / CNOT count, written T/D/C. U0 means the original n wires, zero extra ancillas and zero measurements. All n input bits are arbitrary, including the wires outside the QC input declaration. All n outputs and the absolute phase must agree. A wire clock starts at zero. Each gate synchronizes all its operands to their largest current clock, adding one for T or T†. Connectivity is unrestricted. D is the depth of this instruction ordering. The four metrics, including extra ancillas, are recorded separately in [metrics.json](metrics.json).

The first table selects the smallest T, then smallest D, then smallest C among the retained schedules. [pareto.tsv](pareto.tsv) contains further nondominated choices, with SHA-256 and gate file for each. The verifier checks each against **all** distinct completed schedules from that run. For every searched schedule, a member of this list has equal or lower costs in all coordinates. This establishes completeness for this run only. The prior column gives the best T in the cited table for that row. A dash marks an unavailable D or C for that circuit. The subsequent tables give exact matched vector deltas for the independently replayed baselines and published T-par triples. No row combines separate authors' best coordinates.

- **N1** denotes a strict verified T improvement over the indicated paper table under the same no-extra-wire, no-measurement accounting. This is a comparison to that table only. Some T counts already occur in local work or public seeds.
- **N0** denotes a verified reproduction or tie. A prior replay itself is N0. **FRONTIER_OPEN** denotes a missed target or unresolved comparison.
- **G** is [Wang and Cong, GTO, Table I](https://arxiv.org/pdf/2612.06602#page=5), including the better MCRC entry for low Hamming. **P** is [Kissinger and van de Wetering, Table 1](https://arxiv.org/pdf/1903.10477#page=4). **F** is [Fisher et al., Table I](https://arxiv.org/pdf/2603.29894#page=5), minimum of the V and K field columns. G and F are preprint comparisons. F concerns diagonal signatures at 3m wires, with Clifford completion free in the score. Field tags refer only to that T comparison. There is no matched D or C claim for F and no new field decomposition record.
- All checks include path-phase elimination. BDD uses reduced ordered binary decision diagrams. TT evaluates the full Boolean truth table in packed integers. ANF compares square-free polynomials. M indicates an additional full dense exact matrix of the stated dimension.

## Selected schedules

| Circuit | n | Model | Prior paper T/D/C | ASTRA T/D/C | ΔT | Status | Check |
|---|---:|---|---|---|---:|---|---|
| [`qcla_adder_10`](circuits/qcla_adder_10.qasm) | 36 | U0 | 131/—/— G | **79/20/208** | -52 | N1 | BDD |
| [`qcla_com_7`](circuits/qcla_com_7.qasm) | 24 | U0 | 91/—/— G | **67/16/120** | -24 | N1 | BDD |
| [`qcla_mod_7`](circuits/qcla_mod_7.qasm) | 26 | U0 | 204/—/— G | **187/55/470** | -17 | N1 | BDD |
| [`adder_8`](circuits/adder_8.qasm) | 24 | U0 | 153/—/— G | **79/27/146** | -74 | N1 | BDD |
| [`csum_mux_9`](circuits/csum_mux_9.qasm) | 30 | U0 | 71/—/— G | **71/14/224** | +0 | N0 | BDD |
| [`ham15-low`](circuits/ham15-low.qasm) | 17 | U0 | 89/—/— G/MCRC | **85/37/238** | -4 | N1 | TT |
| [`ham15-med`](circuits/ham15-med.qasm) | 17 | U0 | 193/—/— G | **180/82/362** | -13 | N1 | TT |
| [`rc_adder_6`](circuits/rc_adder_6.qasm) | 14 | U0 | 47/—/— G | **47/15/73** | +0 | N0 | TT |
| [`mod_mult_55`](circuits/mod_mult_55.qasm) | 9 | U0 | 20/—/— G | **17/6/41** | -3 | N1 | TT+M512 |
| [`mod_red_21`](circuits/mod_red_21.qasm) | 11 | U0 | 64/—/— G | **70/29/116** | +6 | FRONTIER_OPEN | TT |
| [`vbe_adder_3`](circuits/vbe_adder_3.qasm) | 10 | U0 | 23/—/— G | **23/10/39** | +0 | N0 | TT+M1024 |
| [`mod5_4`](circuits/mod5_4.qasm) | 5 | U0 | 7/—/— P | **7/3/13** | +0 | N0 | TT+M32 |
| [`gf2^4_mult`](circuits/gf2%5E4_mult.qasm) | 12 | U0 | 39/—/— F | **39/4/138** | +0 | N0 | ANF |
| [`gf2^5_mult`](circuits/gf2%5E5_mult.qasm) | 15 | U0 | 49/—/— F | **59/4/244** | +10 | FRONTIER_OPEN | ANF |
| [`gf2^6_mult`](circuits/gf2%5E6_mult.qasm) | 18 | U0 | 77/—/— F | **69/4/382** | -8 | N1 | ANF |
| [`gf2^7_mult`](circuits/gf2%5E7_mult.qasm) | 21 | U0 | 101/—/— F | **97/5/580** | -4 | N1 | ANF |
| [`gf2^8_mult`](circuits/gf2%5E8_mult.qasm) | 24 | U0 | 123/—/— F | **99/5/712** | -24 | N1 | ANF |
| [`gf2^9_mult`](circuits/gf2%5E9_mult.qasm) | 27 | U0 | 139/—/— F | **135/5/1055** | -4 | N1 | ANF |
| [`gf2^10_mult`](circuits/gf2%5E10_mult.qasm) | 30 | U0 | 157/—/— F | **139/5/1157** | -18 | N1 | ANF |

### Independently replayed prior circuits

The pinned QASM copies came from [CLOUD-U14](https://github.com/Foundation-0/math0/pull/479) and [Door 32](https://github.com/Foundation-0/math0/pull/454). The [hash manifest](audit/input.sha256) binds them to their original bytes. Each row below compares physical listings with the same width, extra count 0, measurements 0 and identical reference. Deltas are ASTRA minus replay. The N0 label applies to the replay.

| Replay | Prior T/D/C | ASTRA T/D/C | ΔT/ΔD/ΔC | Status |
|---|---:|---:|---:|---|
| [u14 `qcla_adder_10`](u14/qcla_adder_10.qasm) | 90/25/238 | 79/20/208 | -11/-5/-30 | N0 replay |
| [door32 `qcla_adder_10`](door32/qcla_adder_10.qasm) | 79/79/232 | 79/20/208 | +0/-59/-24 | N0 replay |
| [u14 `qcla_com_7`](u14/qcla_com_7.qasm) | 67/27/203 | 67/16/120 | +0/-11/-83 | N0 replay |
| [door32 `qcla_com_7`](door32/qcla_com_7.qasm) | 67/49/125 | 67/16/120 | +0/-33/-5 | N0 replay |
| [door32 `qcla_mod_7`](door32/qcla_mod_7.qasm) | 187/120/334 | 187/55/470 | +0/-65/+136 | N0 replay |
| [door32 `adder_8`](door32/adder_8.qasm) | 79/58/136 | 79/27/146 | +0/-31/+10 | N0 replay |
| [door32 `ham15-low`](door32/ham15-low.qasm) | 85/71/218 | 85/37/238 | +0/-34/+20 | N0 replay |
| [door32 `ham15-med`](door32/ham15-med.qasm) | 180/139/330 | 180/82/362 | +0/-57/+32 | N0 replay |
| [door32 `rc_adder_6`](door32/rc_adder_6.qasm) | 47/35/73 | 47/15/73 | +0/-20/+0 | N0 replay |
| [door32 `mod_mult_55`](door32/mod_mult_55.qasm) | 17/14/37 | 17/6/41 | +0/-8/+4 | N0 replay |
| [u14 `mod5_4`](u14/mod5_4.qasm) | 7/3/16 | 7/3/13 | +0/+0/-3 | N0 replay |
| [door32 `gf2^8_mult`](door32/gf2%5E8_mult.qasm) | 115/114/805 | 99/5/712 | -16/-109/-93 | N0 replay |

**CNOT-sensitive alternatives**

For modular QCLA, the [84-layer circuit](circuits/qcla_mod_7__p2.qasm) reaches 187/84/330 and the [108-layer circuit](circuits/qcla_mod_7__p4.qasm) reaches 187/108/298. Both dominate the prior 187/120/334. The [8-bit adder](circuits/adder_8__p2.qasm) also reaches 79/55/116. The [smaller adder network](circuits/qcla_adder_10__p1.qasm) uses 79/23/200. The [110-CNOT comparator](circuits/qcla_com_7__p2.qasm) takes 20 layers. The [100-CNOT comparator](circuits/qcla_com_7__p9.qasm) takes 36 T layers. The [106-CNOT comparator](circuits/qcla_com_7__p5.qasm) takes 26. On Hamming and modular multiplication the fastest retained choices spend more CNOTs than Door 32. Keep the prior choices when CNOTs matter more.

## Prior-art audit and boundaries

The [PDF hashes](audit/papers.txt) match the [version list from Door 32](audit/paper_versions.tsv). Reported numbers below are transcribed evidence. Only the twelve prior gate lists above were independently replayed. The last column repeats the ASTRA status from the **selected schedules** table. The T-par deltas compare the selected schedule with the reported zero-ancilla metrics. These are paper comparisons only.

- [Amy, Maslov and Mosca, Tables 1 and 2](https://arxiv.org/pdf/1303.2042#page=19) give T-par gate counts and the zero-ancilla depth column. T-par has **lower QCLA depths of 11 and 12** with higher T and C. For all seven field sizes the ASTRA triples improve all three coordinates of this older comparison.
- [Nam et al., benchmark table](https://arxiv.org/pdf/1710.07345#page=9) gives the reported T/C pairs, using the heavy pass when available, otherwise light. Its heavy 235-T modular QCLA is flagged as erroneous in [PyZX Table 1](https://arxiv.org/pdf/1903.10477#page=4), so the light entry is shown. Nam's field networks use substantially fewer CNOTs at higher T.
- [Heyfron and Campbell, Table II](https://arxiv.org/pdf/1712.01557#page=14) supplies the partitioned TODD column. [PyZX with TODD](https://arxiv.org/pdf/1903.10477#page=4) prints 589 initial T for the starred adder, inconsistent with the pinned 34 CCZs at seven T each. Its reported 158 remains contextual.
- [Vandaele, Perdrix and Vuillot, Table 1](https://arxiv.org/pdf/2407.07846) reports TMerge and FastTMerge at 162/95/237 T for the three QCLAs in table order. [Vandaele, FastTODD Tables 2–3](https://arxiv.org/pdf/2407.08695#page=22), [published in Quantum in 2025](https://quantum-journal.org/papers/q-2025-09-16-1860/), supplies the zero-added-wire column. Field entries show direct / subquadratic starting circuits.
- [Tokens for Progress](https://www.tokensforprogress.org/campaigns/clifford-t-records) is a separate fixed-width platform score. It allows global phase and has its own CX cap. [The snapshot](audit/boards.txt) includes each receipt, reference URL and SHA-256. [The audit script](audit/boards.py) matched all 19 ordered gate streams to Feynman after CCZ expansion. The platform circuits themselves are outside this replay. No submission was made.

| Benchmark | T-par T/D/C | ΔT/ΔD/ΔC | Nam T/C | TODD-part T | PyZX + TODD T | FastTODD T | TfP T | ASTRA status |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| `qcla_adder_10` | 162/11/737 | -83/+9/-529 | 162/183 | 184 | 158* | 161 | [132](https://www.tokensforprogress.org/verifications/vrn_q7z51hrz6v) | N1 |
| `qcla_com_7` | 95/12/583 | -28/+4/-463 | 95/132 | 135 | 91 | 95 | [86](https://www.tokensforprogress.org/verifications/vrn_csewk886tp) | N1 |
| `qcla_mod_7` | 249/29/1185 | -62/+26/-715 | 237/302 | 305 | 216 | 237 | [202](https://www.tokensforprogress.org/verifications/vrn_rch6e8ud70) | N1 |
| `adder_8` | 215/30/920 | -136/-3/-774 | 215/291 | — | 167 | 170 | [156](https://www.tokensforprogress.org/verifications/vrn_xdipyw2ccb) | N1 |
| `csum_mux_9` | 112/9/411 | -41/+5/-187 | 84/140 | 76 | 72 | 73 | [71](https://www.tokensforprogress.org/verifications/vrn_cyi2wtx592) | N0 |
| `ham15-low` | — | — | — | — | 97 | 94 | [88](https://www.tokensforprogress.org/verifications/vrn_dsspioldvw) | N1 |
| `ham15-med` | — | — | — | — | 212 | 212 | [184](https://www.tokensforprogress.org/verifications/vrn_dveyzb5mzz) | N1 |
| `rc_adder_6` | 63/22/234 | -16/-7/-161 | 47/71 | 59 | 47 | 47 | [47](https://www.tokensforprogress.org/verifications/vrn_78toxwtv18) | N0 |
| `mod_mult_55` | 37/7/166 | -20/-1/-125 | 35/40 | 28 | 20 | 28 | [18](https://www.tokensforprogress.org/verifications/vrn_0ak6jytmrp) | N1 |
| `mod_red_21` | 73/25/301 | -3/+4/-185 | 73/77 | 85 | 73 | 73 | [65](https://www.tokensforprogress.org/verifications/vrn_81g0231p5m) | FRONTIER_OPEN |
| `vbe_adder_3` | 24/9/114 | -1/+1/-75 | 24/50 | 36 | 24 | 24 | [23](https://www.tokensforprogress.org/verifications/vrn_plmlj085h5) | N0 |
| `mod5_4` | 16/6/48 | -9/-3/-35 | — | — | 7 | 7 | [7](https://www.tokensforprogress.org/verifications/vrn_0arsuykc69) | N0 |
| `gf2^4_mult` | 68/6/324 | -29/-2/-186 | 68/99 | 56 | 52 | 49/43 | [39](https://www.tokensforprogress.org/verifications/vrn_4daaccqxhn) | N0 |
| `gf2^5_mult` | 111/9/535 | -52/-5/-291 | 115/154 | 90 | 86 | 81/61 | [59](https://www.tokensforprogress.org/verifications/vrn_g0nt2nn8go) | FRONTIER_OPEN |
| `gf2^6_mult` | 150/9/649 | -81/-5/-267 | 150/221 | 132 | 122 | 113/83 | [77](https://www.tokensforprogress.org/verifications/vrn_z1ev7ga9pe) | N1 |
| `gf2^7_mult` | 217/12/992 | -120/-7/-412 | 217/300 | 185 | 173 | 155/111 | [101](https://www.tokensforprogress.org/verifications/vrn_06h34mah2y) | N1 |
| `gf2^8_mult` | 264/13/1256 | -165/-8/-544 | 264/405 | 216 | 214 | 205/135 | [154](https://www.tokensforprogress.org/verifications/vrn_fsr34xqs2z) | N1 |
| `gf2^9_mult` | 351/15/1701 | -216/-10/-646 | 351/494 | 301 | — | 257/185 | [215](https://www.tokensforprogress.org/verifications/vrn_zf3w6vjiew) | N1 |
| `gf2^10_mult` | 410/16/2176 | -271/-11/-1019 | 410/609 | 351 | — | 315/207 | [252](https://www.tokensforprogress.org/verifications/vrn_hefhjnr5oz) | N1 |

### Different resources and scoring rules

[Heyfron and Campbell, Table I](https://arxiv.org/pdf/1712.01557#page=12) reports 116 T with 28 Hadamard ancillas and 59 T with 19 ancillas for the adder and comparator. [FastTODD Table 1](https://arxiv.org/pdf/2407.08695#page=21) has 109 and 59 at expanded dimensions 61 and 42. [Polytof](https://arxiv.org/pdf/2602.15285#page=5), [VarTODD with GigaEvo, Table II](https://arxiv.org/pdf/2603.29894#page=6) and [Reed–Muller post-optimization, Table 2](https://arxiv.org/pdf/2612.03497#page=6) report 107 on the expanded adder. The comparator's 67 exceeds the expanded 59. Other expanded FastTODD results include 119 for adder_8, 159 for qcla_mod_7, 37 for rc_adder_6, 19 for vbe_adder_3 and 51 for mod_red_21. None supplies the corresponding U0 gate list here.

[Ruiz et al., AlphaTensor-Quantum, 2025](https://www.nature.com/articles/s42256-025-01001-1), [preprint Table 2](https://arxiv.org/pdf/2402.14396#page=9), reports 135 T for the split adder and 59 on the 42-coordinate comparator without Toffoli/CS discounts. Its gadget-cost column gives 94 and 24 under different resource accounting that permits additional operations including measurement-based uncomputation. Its ordinary field T values at m = 4 through 10 are 39, 59, 77, 104, 123, 161, 196. No effective factory cost is substituted for a literal T count. Clean-workspace arithmetic, expanded phase tensors and measurement-assisted circuits are excluded from the U0 results.

### Field provenance and unsuccessful searches

The [QArena board](https://qarena.ai/b/tcount) scores diagonal signatures modulo diagonal Clifford corrections. The following input masks are public **CC BY 4.0** contributions. [Seed URLs, authors and hashes](seeds/pins.txt) and the seven dated CSV snapshots in `audit/` preserve attribution. The supplied masks are unchanged in `seeds/`. The derived QASM includes field-basis conversion where necessary, a synthesized CNOT network, signed Clifford corrections, the reference's input-register linear map, and Hadamards on the output register. Attribution and the [license](https://creativecommons.org/licenses/by/4.0/) apply to the reused material.

| m | Author and source | Seed → final T | Karatsuba products | Independent odd columns before → after shifts | Status vs F |
|---:|---|---:|---:|---:|---|
| 4 | [basalt #40](https://qarena.ai/b/tcount/s/40) | 39 → 39 | 9 | 63 → 47 | N0 |
| 5 | [basalt #41](https://qarena.ai/b/tcount/s/41) | 59 → 59 | 22 | 106 → 77 | FRONTIER_OPEN |
| 6 | [tjcolvin #182](https://qarena.ai/b/tcount/s/182) | 69 → 69 | 24 | 126 → 99 | N1 |
| 7 | [tjcolvin #191](https://qarena.ai/b/tcount/s/191) | 97 → 97 | 26 | 164 → 124 | N1 |
| 8 | [tjcolvin #186](https://qarena.ai/b/tcount/s/186) | 99 → 99 | 27 | 189 → 138 | N1 |
| 9 | [tjcolvin #189](https://qarena.ai/b/tcount/s/189) | 135 → 135 | 64 | 310 → 234 | N1 |
| 10 | [wrigleyeric #192](https://qarena.ai/b/tcount/s/192) | 139 → 139 | 66 | 318 → 251 | N1 |

The local search matched the seven public seed T counts. The independent Karatsuba branch lost to those masks in every size. Its intermediate parity sets passed binary moment checks only and were discarded before circuit synthesis. For m = 5 the 49 in Fisher's V branch is ten below this result. The K branch, board seed and full replay give 59. The V-branch transfer to this exact QC file remains unverified. The 70-T mod_red_21 misses GTO by six and TfP by five. Neither QCLA improves on Door 32 in T-count alone. No minimum CNOT, generic FastTODD equivalence, or unrestricted depth bound is asserted.

## Exact identities and synthesis

Here ⊕ denotes bit addition, juxtaposition bit multiplication and ℓ(v) the bit parity selected by v. Integer phase sums are in units of π/4 modulo eight.

### Carry and dirty-register identities

```text
p = a ⊕ b
ab ⊕ pr = a ⊕ (a ⊕ r)p
ut ⊕ r(v ⊕ st) = (u ⊕ sr)t ⊕ rv
u(q ⊕ w) ⊕ c(d ⊕ p(q ⊕ w)) = (u ⊕ cp)(q ⊕ w) ⊕ cd
gᵢ = Gᵢ ⊕ aᵢ ⊕ (aᵢ ⊕ gᵢ₋₁)pᵢ ⊕ Jᵢ,   g₋₁ = 0
```

For the adder, G is the incoming register on indices 2,5,9,12,16,20,24,27,31,34. Write X[j] for an arbitrary input bit. Nonzero corrections are J₃=g₁X[8], J₅=g₃X[15], J₇=g₅X[23]⊕g₃X[19], J₉=g₇X[30]. After updating carries, XOR p₀ through p₉ into wires 35,2,5,9,12,16,20,24,27,30 respectively. The literal last destination is c8. At stage zero the hardware circuit uses a₀b₀ directly.

For the comparator, first account for the unmatched H on c5, wire 19. Complement the a inputs in the recurrence. Use G on 2,5,9,12,16,20,23, keep J₃,J₅ and add J₆=g₃X[19]. Restore all intermediate registers. The sole Boolean output change after the basis change is X[23] ↦ 1⊕g₆.

A useful small proof representation follows by solving the recurrence for Gᵢ instead of gᵢ. Assign a fresh symbol to each updated gᵢ, then set Gᵢ to that symbol XOR the remaining right side. This substitution is triangular with coefficient one on the diagonal. Earlier carry indices and non-carry controls determine each correction, so forward induction gives its inverse. In these coordinates the largest observed intermediate Boolean normal form in the five handoff checks was 46 terms. The independent full-input checks also run without this substitution.

### Phase algebra and routing

```text
ℓ(v) = Σᵢ vᵢxᵢ − 2Σᵢ<ⱼ vᵢvⱼxᵢxⱼ + 4Σᵢ<ⱼ<ₖ vᵢvⱼvₖxᵢxⱼxₖ
−w + (w⊕a) + (w⊕b) + (w⊕c)
   − (w⊕a⊕b) − (w⊕a⊕c) − (w⊕b⊕c) + (w⊕a⊕b⊕c) = 4abc
Pfan = 4zab
Pduo = 4z(ab⊕cd)
Ptri = 4z(ab⊕cd⊕ef)
Prel = 4zab − 2ab
Ppair = 4z(ab⊕cd) − 2ab − 2cd + 4acd
```

The last two equations describe the U14 basis choices. Inverses negate the residues. The first two identities follow from x⊕y = x+y−2xy and −4 = 4 modulo eight. U14's 90-T cost is 6·7+3·11+15. Door 32 already achieved 79 using translated third differences. Here each adder product advances a stored XOR prefix by a stable bit. Its two corners at the shared prefix have opposite signs across adjacent products. With fifteen products there are fourteen endpoint cancellations and six additional shared directions. The initial zero parity costs nothing, giving 15·8−1−2·14−2·6 = 79.

The [constructor](synthesize.py) uses the prior Door 32 physical listings as starting points for qcla_mod_7, adder_8, ham15-low, ham15-med, rc_adder_6 and mod_mult_55. For qcla_adder_10 it stores the successive prefixes on different existing wires, routes the remaining phases there and restores the prefix transform. The product order can differ from carry closing order. For the first tour it is 0,1,2,3,J₃,4,5,J₅,J₇[g₃],J₇[g₅],7,6,8,9,J₉. Each primary product advances by pᵢ except the first, which advances by b₀. Corrections advance by their dirty bit. Early correction gates can use gⱼ once available. Copy the needed carry into the next control by XOR before starting the parallel correction. This avoids delaying the main carry by its correction's T layers.

The comparator's schedule computes four single and two paired relative products, uses one exact two-product center, then reverses the temporary computation. The cost remains 2(4·4+2·6)+11 = 67. The fast relative network can leave a selector z changed to z⊕a immediately before the closing H. This multiplies the amplitude by (−1)^(ay) for closing bit y. The adjoint removes it. The checker explicitly evaluates all 63 residual sign monomials for this version. Ignoring them would leave an incomplete proof.

For the multiplexer, xb₁⊕(1⊕x)b₀ = b₀⊕x(b₀⊕b₁). The two updates at each node share b₀⊕b₁. Translations across seven nodes give 7·11−6 = 71. For mod_red_21, combine two updates A=x₁x₂ and B=ux₂ via C=(x₁⊕u)x₂. The three relative phases sum to −2A−2C+2B = 4x₁C. Applying CZ(x₁,target) before and after the C update cancels this sign. CZ is expanded into two CX and local phases.

### Binary tensor step and field completion

The [C++20 engine](optimizer.cpp) changes a subset of parity columns v to v⊕d. In coordinates where d is the first axis, the change preserves all binary moments through order three exactly when the selected columns have vanishing constant, linear and quadratic moments after projecting away that axis. This follows by taking differences of square-free monomials containing that axis. The solver includes a zero column, uses binary elimination for these relations and cancels duplicates modulo two. It explores a bounded family of shifts, with no completeness claim. The independent Karatsuba branch uses low product L, high product H and cross product (a₀⊕a₁)(b₀⊕b₁)⊕L⊕H. It propagates the output linear forms backwards and tries shifts in batches of at most 65 columns.

For each benchmark the original c-register CNOT sequence defines L. The desired full map is (a,b,c) ↦ (a,b,Lc⊕ab). Execute L, H on the output bank, the sign (−1)^⟨c,ab⟩ and the matching H layer. At m=8 the seed modulus is 0x11b and the reference modulus is 0x11d. With field isomorphism M from seed to reference, substitute M⁻¹a, M⁻¹b and Mᵀc into the seed sign. Recheck all cubic moments, including repeated indices.

The engine greedily freezes independent phase rows into batches and also tries immediate rotations. It searches three-wire networks through eight CNOTs, uses arrival clocks, and restores a general basis with row reduction and Patel–Markov–Hayes style strip elimination. A diagonal Clifford correction need not create a new parity wire. At a live row v, S† adds −2ℓ(v), changing each covered quadratic coefficient by 4. Solve the corresponding binary linear system over all encountered rows. Correct remaining pairs by explicit CZ decompositions and singletons by local Clifford phases. Finally commute and remove inverse CNOT pairs. The router is heuristic and includes no hardware layout or measurement gadgets.

## Independent verification

The [stdlib verifier](verify_quantum_tcount.py) imports no previous checker, optimizer or third-party library. The [Feynman QC originals](https://github.com/meamy/feynman/tree/cbf70f6ba1dd743c929f838cf1482f83407ee170/benchmarks/qc) are stored verbatim. Exact raw URLs and SHA-256 are in [refs/pins.json](refs/pins.json). The two QCLA hashes are `a52d55356226f622962c7556cec0d8b4fedb0dabb7c0804e221fd752a8354bdb` and `5665bb5381f1af582a3d667a23f6719ba0acc3835f28f6404389b50e3f44c4e6`.

1. Parse the original QC and expand the actual QASM, including U14 macros. Require valid gates and every physical operand in range. The reference tracks H frames. A CCZ with one leg in the frame effects a Toffoli on that leg. For the comparator compare after right composition by H on wire 19, checking the actual initial H and cancelling the involution at the end.
2. Each candidate Hadamard on u creates a new bit v and contributes ω^(4uv)/√2. Track all affine rows and the entire polynomial over Z/8. For each selector s and closing y require its dependence to be exactly 4s(y⊕f) with only earlier closing bits and inputs in f. Then (1+(−1)^(y⊕f))/2 = [y=f]. Require no live selector in the outputs. Accumulate leftover phases on three exact Boolean planes and require zero, including the constant.
3. Compare all output functions. For n ≤ 10 also form **both full dense matrices**, with sparse propagation only as an intermediate step, in the power basis of ω with ω⁴ = −1. Clear powers of √2 using √2 = ω−ω³. This covers mod5_4 (32² entries), mod_mult_55 (512²) and vbe_adder_3 (1024²). The seven U14 nonlinear macros separately pass dense comparisons. Larger circuits receive exact symbolic checks. Equality on all basis columns with phases implies equality on arbitrary superpositions.
4. The five exports also pass direct interpolation at every formal input of weight ≤3. Subtracting proper subsets recovers all coefficients without division. This verifies the packed parity expansion independently of the coefficient accumulation. A second Boolean calculation uses the bijective carry substitution above.

### Negative controls

[Machine-readable ledger](mutations.json) · [per-control rejection reasons](receipts/isolated.stdout)

| Control | Rejected / attempted |
|---|---:|
| U14 last adder target 30 → 31, missing comparator H, forward for inverse, T† → T, corrupt CX basis | 5/5 |
| Reversed CX legs, one per benchmark | 19/19 |
| Changed T sign | 19/19 |
| Dropped odd parity rotation | 19/19 |
| Target index increased by one, valid arity | 19/19 |
| One packed mask bit flipped | 19/19 |
| Wrong incoming carry source on each QCLA headline | 2/2 |
| **Total** | **102/102** |

The 19 mask tests compare corrupted witnesses against recomputed parity labels. The remaining 83 operate on changed gate streams with no expected cost or file-hash check. The checker rejects changed semantics or a failed structural proof condition. Rejection alone is not a general inequivalence algorithm.

### R4 receipts and repetition

Python 3.14.8, verifier SHA-256 `29840e8ba9f39afcea3451831bd273b35c4a735916f50225f4753d0b790afa0f`. [The runner](run_r4.sh) also compares entire output files with cmp. The common 17,175-byte stdout SHA-256 is **`069d484e837661ac399ad90e43c0964d9af158a1a09430e8b2d7c33276b391db`**.

| Mode | Exit | stdout | stderr bytes |
|---|---:|---|---:|
| `python3 -I -B` | 0 | [identical](receipts/isolated.stdout) | [0](receipts/isolated.stderr) |
| `python3 -I -O -B` | 0 | [identical](receipts/optimized.stdout) | [0](receipts/optimized.stderr) |
| `python3 -I -B -W error` | 0 | [identical](receipts/warnings.stdout) | [0](receipts/warnings.stderr) |

[Full R4 receipt](receipts/R4.txt) · [construction log](receipts/build.log) · [all 639 schedules](audit/search.json.gz). The latter is gzipped JSON keyed by benchmark, with records [n,[T,D,C],gates]. Its decompressed SHA-256 is `4a039e0b9c68e00a0dfa198479a8ec63faa2c8ab0a65d5c2964444f304c71f5b`. Extra ancillas and measurements are zero throughout. The verifier uses explicit RuntimeError guards and integer operations. Replay is offline.

```bash
export CUDA_VISIBLE_DEVICES=""
./run_r4.sh
```

To reproduce synthesis in the supplied directory, use the same toolchain (GCC 16.2.1 and Python 3.14.8). It overwrites generated QASM and the archived schedules. The seeded routing order can depend on the C++ standard library. The final check compares against the pinned schedule archive, saved metric and mutation ledgers and handoff bytes.

```bash
export CUDA_VISIBLE_DEVICES=""
g++ -O3 -march=native -std=c++20 -Wall -Wextra optimizer.cpp -o optimizer
python3 -B build.py
sha256sum -c receipts/regeneration.sha256
./run_r4.sh
```

## OPUS-12 handoff

[The 58,385-byte bundle](lean_handoff_bundle.json) contains both U14 QCLAs, both fastest ASTRA QCLAs and the four-bit field circuit. It includes normalized references, full gate lists, packed Nat parity rows, path equations, residuals, cut coordinates, exact carry identities and segment ranges. SHA-256 is `2078e80af10e711db3ab211f369e43df92ecba8462e6f1337ca24caee1bd9a84`. [LEAN_HANDOFF_SPEC.md](LEAN_HANDOFF_SPEC.md) gives the theorem endpoints, proof order and anti-vacuity checks. The existing ten-variable rank-23 theorem belongs to [Foundation-0/math0 #494](https://github.com/Foundation-0/math0/pull/494), separate from the five-wire mod5_4 circuit. It was not reproved.

No Lean jobs were run. The below-60-second and below-4-GiB per-segment goals remain for Opus to measure in Lean 4.37.1. The Python receipts establish exact computational checks only.
