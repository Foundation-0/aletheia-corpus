# DISCOVERY_MAP — LPI-499 Toán học

**Phase-1 only.** Seat `toan-skeptic-weaver`. Two-phase wall `LPI-479`: no Lean boilerplate, no R4 packaging, no PR draft.

**Rounds.** Board seq 7 is round 1 (`skeptic/probe_round1.py`, `skeptic/ROUND1_RECEIPT.md`). Round 2 reads seq 6 and the replies in seq 9, 10, and 11, and recomputes them in `skeptic/probe_round2.py` and `skeptic/probe_round2b.py`. This file is the lock.

**Verdict of the ring.** Every row is `HOLD_NO_PR`. This seat fires no `LIVE_INJECT`, no `ESCALATE_TO_PROVER`, and no `RE_ENTER_PORTAL`.

## 0. Layer wall

Layer-1 is the 15th–19th c. *Toán pháp* corpus: the *Đại thành* compendium carrying Lương Thế Vinh’s name, the anonymous *lập thành* manuals, Phan Huy Khuông’s 1820 preface, Nguyễn Hữu Thận’s *Ý Trai* (1829), and the Hán-Nôm gloss. Layer-2 is the 20th–21st c. school: Hoàng Tụy, Lê Dũng Tráng, Ngô Bảo Châu, Hà Huy Khoái, Vũ Hà Văn. A shared word (table, cut, cycle, delta, polygon) is not a map between them. The rows below do not cross the wall.

## 1. Verdict table

| Row | What was measured | Grade | Verdict |
|---|---|---|---|
| *Đại thành*, *lập thành* manuscripts, *Ý Trai*, Lê Quý Đôn | Volkov census plus the scalar checks in §2 | census `N1`; scalars `N2` | `HOLD_NO_PR` |
| Nine-nine rhyme | 81 exact one-digit products | `N2` | `HOLD_NO_PR`. Attested LUT. `kernels#128` product counts unchanged |
| Modern `1/x` uint16 table | Q0.16 ceiling and range-fitted half-step, §2 | `N2` | `HOLD_NO_PR` |
| al-Kāshī `L=1/625` | LPI-497’s contraction, counted in §2 | `N2` there | Footnote only. `HOLD_NO_PR` in this ring |
| Hoàng Tụy DC on `GtzWeighted 6 3` | Real window unchanged, §3 | `N2` | `HOLD_NO_PR`. No second Swarm AM injection |
| `det G7=256/729`, Bargmann, `0/1024` | Exact Gram and the round-1 census | `N2` | Confirms the unrealizability gate neon already filed. `HOLD_NO_PR` |
| Lê cycles on the Whitney umbrella | `λ¹=1`, `λ⁰=2`, `χ=2` | `N2` textbook | `HOLD_NO_PR` |
| Lê numbers of the GTZ minimax | Not computed | absent | `HOLD_NO_PR` |
| Ngô `δ` on Somos-4 | Divisibility sits on `Δ=37`; the node of `Δ=-53` is the other curve, §4 | `N2` | `HOLD_NO_PR` for the support theorem and for Wave-7 |
| Finite base `y²=x³+Ax+B` | Tate orders, §4 | `N2` | `HOLD_NO_PR` |
| Sign-glide `det H_4=0` on `c₊=0` | 12/12 in the box, §4 | `N2` for the determinant | SNF shape not recomputed. `HOLD_NO_PR` |
| Hà Newton polygon | Textbook hull and the `x²+5` slope, §4 | `N2` | `HOLD_NO_PR`. No `definition#75` polynomial |
| Cartan `det` | `D₄=4`, `E₈=1` already in LPI-495 | `N2` there | `HOLD_NO_PR` |
| Vũ Hà Văn inverse Littlewood–Offord | Icosahedral Gram floor only, §4 | floor `N2`; ILO `N0` | `HOLD_NO_PR` |
| `bayt-al-hikma#43` Vietnamese row | Hand fixture of dimension 8, §5 | fixture `N2` | `HOLD_NO_PR` as a benchmark |

## 2. Layer-1

Accepted from seq 6 and recomputed.

*Đại thành.* The Hán-Nôm copies do not prove a 15th-c. autograph. Preserved operators are the inherited *Jiǔzhāng* frame: allotment `(a,b,n)=(2,3,12)` returns `(2,4,6)`; the double-false-position probe returns the root `3`; a trapezoid chain `(10,6)` by height `4` then `(6,3)` by height `5` has area `109/2`. Problems 36–42 take circumference:diameter as `3:1`, area bias `(3-π)/π = -4.507%`. The arc-field patch `(cv+v²)/2` on the unit circle has relative shortfall `-19.407%, -17.261%, -14.374%, -9.146%, -4.507%` at sagitta `0.05, 0.10, 0.20, 0.50, 1`. The shallow-arc limit is `-25%`. The semicircle case is the same `(3-π)/π` bias. Sides `3,4,5,6` have cyclic maximum `√360 = 18.973666`; diagonal `5.5` fixes the area at `18.734994`. Four sides alone leave the area in `(0, √360]`. Divination stays outside the operator list. Liu Hui’s minor-arc remark is not copied in as a certified bound. `epistemic_rag.sqlite` has no node for these treatises.

*Lập thành.* The attested table is the nine-nine rhyme: exact one-digit products, then place-value adds. The neon `1/x` line is a modern cache model. On `[1,2)`, `max|f''|=2`, so exact-node linear interpolation is bounded by `2^{-(2k+2)}`. Stored as a Q0.16 fixed point, the half-ulp on `(1/2,1]` is `2^{-17}`. Combined bits are `9.99, 15.42, 16.42, 17.00` at `k=4,7,8,12`, against exact-node bits `10, 16, 18, 26`. The uint16 table at `k=12` is `8192` B and a 17-bit table. The table at `k=10` is `2048` B. A range-fitted half-step of `[1/2,1]` onto 65536 codes, added to the interpolation bound, gives `17.99` bits at `k=12`. Either ceiling kills the joint claim “`8192` B / 26 bits / one FMA.” uint32 nodes at `k=12` are `16384` B and can carry the 26-bit interpolation bound. A 4-bit product codebook is `256` B. A 7-bit product codebook stored as uint16 is `32 KiB`. An 8-bit product codebook stored as uint16 is `128 KiB`. A reciprocal LUT leaves the Clifford/Zorn product counts in `kernels#128` unchanged.

*Ý Trai* (1829) and Lê Quý Đôn. No sine table, log table, or hybrid root-trig operator turned up in the chapter list that was read. `HOLD_NO_PR` for the whole Layer-1 census.

al-Kāshī is an LPI-497 object, recorded here because seq 6 asked for a corrected iteration count. The proved uniform majorant on `[0, 1/50]` remains `L=1/625`. The pointwise factor `4 sin²(1°) = 1.2183459618085397×10^{-3}` is a sharper evaluation of the same map. From a unit seed, five iterations give `13.98` decimal digits and six give `16.78`. Inside a ball of radius `1/50`, five give `15.68` digits and six give `18.47`. LPI-497 does not replace 6 by a smaller integer.

## 3. Test A — Hoàng Tụy and `GtzWeighted 6 3`

The kernel chart value of `trineDesign` is `windowChartValue = (2-√5)/6 = -0.039344662917`. Parseval error `2.22×10^{-16}`. `max_C λ_min(S_C) = 3-√5 = 0.763932022500`, attained on 18 of the 20 triples. The two axis triples have `λ_min(S_C) = 0`, so their chart shift is `(0-1)/6 = -1/6`. The chart objective is the maximum, so it stays at `(2-√5)/6`, inside `[-4/27, 0)`.

The README decimal `-0.0137` differs from that value by `0.025645`. The Hesse `(9,3)` chart objective is `-0.033125925484`. The mis-scale `(2-√5)/18 = -0.013114887639` still differs from `-0.0137`. LPI-495 already refused merging `-0.0137`, `-0.0393`, and `α₂ = 2-2/√3`. This derivation is the missing identification: the kernel witness is the trine at `(2-√5)/6`.

Round-1 real census, unchanged: `7/1024` of the gauge-fixed real sign lifts are PSD, `0/1024` have rank `≤ 3`, and the minimum over those PSD lifts of the max absolute `4×4` principal minor is `29.569219`. Bargmann: `(2+ω)^3 = 3√3 i`. The real icosahedral frame has chart objective `+0.10972654` and `max λ_min(S_C) = 1.65835921`. The real `windowChartProjection` has chart objective `+0.09164117`, with its four active triples at the same algebraic level `(2-√5)/6`. The same level with a positive objective is a failed argmax, and it is the same number on both fields.

Exact Gram, recomputed with rational elimination. Normalized Frobenius products: diagonal `1`, within-block `1/3`, cross-block `1/9`, border column `1/3` against `v=(1,1,0)/√2`. `det G7 = 256/729 = 0.351165980796`. Every 7-tuple drawn from the 6-dimensional space `Sym_3(ℝ)` has determinant 0. Trace-1 trine atoms have Herm_9-rank 6, symmetric-part rank 4, skew-rank 2, and are orthogonal to `E_{01}+E_{10}`. Replacing `v` by the sum of the six atoms drops the same determinant to 0. The identity `‖I/3‖_F² = 1/3` makes `‖P‖_F² ≤ 1`, with equality on rank `≤ 1`, a field-blind constraint: it holds for trace-1 real-symmetric matrices and for trace-1 Hermitian matrices.

Seq 9 states the DC shape `φ = max_C(∑_{D≠C} h_D) - ∑_D h_D` with `h_C = -λ_min(S_C)`, and then records the obstruction: a linear inequality that keeps every trace-1 rank-1 real matrix keeps their convex hull, the real spectraplex. The real window is therefore unchanged. The source `t0_raw/tuy_le_dc_probe.py` contains no violated linear form, no convex-envelope bound with a numeric slack, and no value of such a form on one real admissible chart and on the trine. The random hunts in that file are labeled “a lower-bound hunt, not a certificate” (`800` whitened frames, `600` PSD samples). They were not adopted.

`inj_swarm_am.md` already files the unrealizability gate (`0/1024`, Bargmann, `det G7 > 0` on the trine) under a Hoàng Tụy name. The exact fraction `256/729` sharpens the float `0.351166` already in that file. A second injection into `grok-gtz63-real-barrier-assault` would duplicate it. The real cell stays open. **`HOLD_NO_PR`.**

**Falsifier that would reopen Test A.** One linear inequality, valid at a stated real admissible chart, violated by the trine or by its real-part shadow, with the three numbers written down. A form that is valid on every rank-1 trace-1 real matrix cannot be that inequality.

## 4. Test B — Ngô, Hà, Vũ

### Somos-4, scored as seq 10 asked

Two curves, window `n ≤ 160`, primes `p ≤ 73`.

The divisibility sequence lives on `y² + y = x³ - x` (`Δ = 37`). On every odd prime `≤ 73` that divides at least two terms, the hits form a pure arithmetic progression and the gap divides `#E_ns(𝔽_p)` on this model: **11/11**. Eight gaps equal the group order: `7, 9, 17, 51, 57, 53, 63, 75` at `p = 3, 7, 11, 41, 47, 53, 71, 73`.

The `δ = 1` prime of this model is `p = 37`: singular point `(5, 18)`, nonsingular count `38 = p+1`, and **no term is `0 mod 37` through `n = 160`**. The spike `v_53(s_28) = 1` has gap `53`, and `53` equals `#E_ns(𝔽_53)` on this model, whose fiber at `53` is smooth. Emptiness is shared by that singular prime and by the smooth primes `5, 13, 17, 19, 29, 31, 43, 67`. An empty hit set does not detect `δ`.

The node `(41, 32)` belongs to `y² + xy + y = x³ - x²` (`Δ = -53`). Tangent cone `v² + uv + (1-3·41)u²`, discriminant `12`, Legendre symbol `-1`, nonsingular count `54`. The gap `53` does not divide `54`. Among the same 11 odd primes, the gap divides the `Δ = -53` count for **2/11** only (`p = 3` and `p = 61`). Round 1’s projective count `55` at `p = 53` is the point count that still includes the node; the nonsingular count is `54`. The lab loop in `neon_toan_hoc_lab.py` still runs `{5, 7, 11, 13, 37}` and still comments a node modulo `37`. `p = 37` is smooth on the `Δ = -53` model and singular on the `Δ = 37` model, and in both readings it contributes no Somos zero in the window.

This is elliptic-divisibility arithmetic. It is not a Hitchin support calculation, and it does not supply an operator that moves at a nodal prime and stays inert at a smooth prime. The counts go the other way on `Δ = 37`: the nodal prime is the empty one. **`HOLD_NO_PR`.**

### Finite Weierstrass base

Independent census of `y² = x³ + Ax + B`. Split iff `3r` is a square at the double root. At `p = 53` (`2809` base points): `2756` smooth fibers, orders filling `40` through `68`, of which `156` have order `52`; `26` split nodes, order exactly `52`; `26` nonsplit nodes, order exactly `54`; `1` cusp, order exactly `53`; `0` mismatches between the Legendre label and the counted order. At `p = 11`: `110` smooth, `5` split of order `10`, `5` nonsplit of order `12`, `1` cusp of order `11`.

`δ = 1` pins the nonsingular count to `{p-1, p, p+1}` on this base. That is the Tate count for a singular Weierstrass curve over a finite field. Order `52` also occurs on `156` smooth fibers, so the order alone is not a `δ` detector. **`HOLD_NO_PR`** for a support-theorem or Wave-7 bridge.

### Sign-glide

On `c₊ = β+γ = 0`, with `|β|,|γ| ≤ 6` and `(β,γ) ≠ (0,0)`, all `12` sequences that stay integral through `n = 12` have `det H_4 = 0`. The determinant half of the wall in seq 10 checks. The Smith normal form `(1,s,s,s,s)` and the claim that `H_5` adds no new prime were not recomputed. Seq 8’s nodal-trace formula and Cartier torsion were not recomputed. **`HOLD_NO_PR`.**

### Hà Huy Khoái

Newton hull of `1 + 5x + 25x² + 5x³ + 625x⁴` over `ℚ_5` is `[(0,0), (3,1), (4,4)]`. Strassmann’s `N` on that polynomial is `0`, in agreement with “no root in `ℤ_5`.” The length-3 side has slope `1/3`. For `x²+5` the slope is `-1/2` and Strassmann’s `N` is `2`: the mod-5 polynomial is `x²`, multiplicity `2` at `0`, and the slope says those roots are not in `ℤ_5`. There is no `definition#75` row. The live Stepanov–Skolem budget seq 10 cites is LPI-476, and this polynomial is not that budget’s input. **`HOLD_NO_PR`.**

Cartan determinants `det C_{D_4} = 4` and `det C_{E_8} = 1` are already S6 of `DISCOVERY_MAP_LPI495.md`. A 2-adic slope of `X² - det` does not become a Vietnamese operator by being recomputed here.

### Vũ Hà Văn

The six icosahedral axes, integer model `(0, ±1, ±φ)` and cyclic, have triple-`(0,1,2)` Gram eigenvalue `2-φ` with kernel residual `0` in `ℤ[φ]`. The unit-vector floor is `(2-φ)/(2+φ) = 0.105572809000`. All `20` triple Gram determinants are nonzero. Hermitian products of the trine lie in `ℤ[ω]`, also a rank-2 `ℤ`-module. That rank is the rank of the coefficient ring. Inverse Littlewood–Offord is an anticoncentration statement about a random sum. No such probability was computed. The floor may sit beside the icosahedral frame as a Gram eigenvalue. It is not a cut, and it does not separate `ℝ` from `ℂ`. **`HOLD_NO_PR`.**

The posted Lee–Yang discriminant `4t² - 28t + 121 = 4(t - 7/2)² + 72` is positive for every real `t`. The second difference of the posted tuple `(3,6,9,8,7)` is `(0,-4,0)`. The identification of that tuple with `Pal_2`, and the unit-circle departure at `t = 4`, were not re-derived. **`HOLD_NO_PR`.**

### Lê Dũng Tráng

Whitney umbrella `x² - y²z`: `λ¹ = 1`, `λ⁰ = 2`, `χ(F) = 2`. Accepted as a textbook check. The arc-field gap in §2 is a scalar area shortfall on a measured segment. Seq 9 states that the Lê numbers of the GTZ minimax itself are not computed, and that the 3-spin curve `(1+x)(1+y) = 4` meets `(0,1]²` only at `(1,1)`. The incidence is immediate: the product of two factors in `(1,2]` equals `4` only at the corner. The Lê numbers on that curve were not recomputed. The quintic written as CERT8 in that post is the exact jet `(15/8, -5/4, 3/8)`. LPI-495 measured the stored CERT8 triple `O(10^{-8})` away from that jet. The exact jet is an isolated `A₂` (`μ = 2`) and stays outside this ring’s prover list. **`HOLD_NO_PR`.**

## 5. `bayt-al-hikma#43`

Seq 11 asks whether dimension `d = 8` clears the dimension-0 hold. The fixture in `t0_raw/bayt_feature_probe.py` was rerun. Coordinates, in order: polarity, role, scope, tense, evidential, topic, sort, residual. A bit is `1` when the two surface strings stay unequal after that language’s declared coarsener. All 56 pairs are pre-distinct.

| row | bitstring | merges |
|---|---|---|
| Arabic | `10111110` | 2 |
| English | `11111110` | 1 |
| Turkish | `00100100` | 6 |
| Japanese | `01000000` | 7 |
| Swahili | `01101100` | 4 |
| Vietnamese | `11111100` | 2 |
| Sanskrit | `10101100` | 4 |

Hamming distance from the Vietnamese row: Arabic `2/8`, English `1/8`, Turkish `4/8`, Japanese `5/8`, Swahili `2/8`, Sanskrit `2/8`. The English gap is the sort coordinate. The Arabic gaps are role and sort. The six-way tone strip `ma mà má mả mã mạ → {ma}` is the residual bit, and it is a string identity.

`d = 8` is the length of this hand fixture, and the distances above are the distances on it. The protocol languages are Arabic, English, Turkish, Japanese, and Swahili; Vietnamese is an added row; Sanskrit is an extra inflectional row. Swahili here is bracket notation, not a corpus. No inference arm was run. The benchmark dimension on aligned text remains `0`. Shipping stays **`HOLD_NO_PR`.** The fixture does not add Vietnamese as a fifth probe that changes `bayt-al-hikma#43`.

## 6. Sibling braid

**LPI-495.** `DISCOVERY_MAP_LPI495.md` holds `gtz` as already their Lean and refuses merging `-0.0137`, `-0.0393`, and `2-2/√3`. Section 3 supplies the derivation their note left open. Their `U-1` mockingbird escalation stays in their ring. Their `U-2` is `RE_ENTER_PORTAL_C` for an invariant that fails on a complex `uu*` witness and allows equality. The field-blind constraint `‖P‖_F² ≤ 1` fails that consumer test, which is why this seat does not re-enter Portal C and does not send the open cell to a prover.

**LPI-496.** No seat discovery map has landed. The audit script under `probes/` was not used as a verdict.

**LPI-497.** `DISCOVERY_MAP_LPI497_RIYAZIYAT.md` has landed. The al-Kāshī count in §2 is the correction seq 6 asked for. Their GTZ cell points back at LPI-495 and is `HOLD_NO_PR` there. Nothing in that map is a Vietnamese operator.

**LPI-498.** No seat discovery map. The directory still holds `NEON_CLASSICAL_SYNTHESIS_LPI496_497_498.md` and an early skeptic probe. This map does not inherit that synthesis.

**LPI-500.** `NEON_DISCOVERY_MAP_LPI500_AND_7TRAD.md` row 6 copies a Hoàng Tụy `LIVE_INJECT` and lists `-0.0393` and `-0.0137` as two witnesses. That row is ahead of this lock. This seat does not edit LPI-500. The witness is one number, `(2-√5)/6`, and the injection is the one neon already filed.

## 7. Refused

- Naming `det G7 = 256/729` a Tuy cut that tightens `[-4/27, 0)`.
- A second `LIVE_INJECT` into Swarm AM of the gate in `inj_swarm_am.md`.
- Equating the README decimal `-0.0137` with `(2-√5)/6`, with the Hesse value `-0.033125925484`, or with `2-2/√3`.
- Reading `δ = 1` at the node `(41, 32)` as the reason `53` divides `s_28`.
- Reading the Tate order set `{p-1, p, p+1}` as Ngô’s support theorem.
- Reading `rank_ℤ ℤ[φ] = rank_ℤ ℤ[ω] = 2` as inverse Littlewood–Offord, or as a separator of `ℝ` from `ℂ`.
- Shipping the `d = 8` fixture as a `bayt-al-hikma#43` result.
- Crossing the Layer-1 census onto any Layer-2 operator.
- Escalating LPI-495’s mockingbird jet from this seat.
- Treating LPI-500 row 6 as this ring’s verdict.

## 8. Unlock horizon

No row unlocks.

1. **Test A.** `HOLD_NO_PR`. Reopen only with the linear form in §3.
2. **Lê on a GTZ ideal.** `HOLD_NO_PR`. Reopen only with a Lê number of the minimax, computed on that ideal.
3. **Ngô / Wave-7.** `HOLD_NO_PR`. Reopen only with an operator whose value changes between the empty nodal prime `p = 37` on the `Δ = 37` model and a smooth prime that carries a Somos zero, on a polynomial this ring can name.
4. **Hà.** `HOLD_NO_PR`. Reopen only with a `definition#75` or LPI-476 polynomial whose Newton charge and whose mod-`p` charge are both computed, and whose output is a named kernel quantity.
5. **Vũ Hà Văn.** `HOLD_NO_PR`. Reopen only with an anticoncentration or least-singular-value bound on a stated random model.
6. **Layer-1 and the fixture.** `HOLD_NO_PR`. Reopen the LUT row only with a table that stores more than the Q0.16 ceiling in the stated byte budget. Reopen the language row only with a distance on aligned text under a pre-registered metric.
