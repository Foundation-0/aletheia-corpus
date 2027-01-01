# KdV / shtuka anomaly log (Wave-7)

Recompute with `python3 -I -B kdv_shtuka/mine_kdv_shtuka_anomalies.py`.
The run writes `kdv_shtuka/anomalies_out.json`.
`checks_failed = 0` under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`.
Arithmetic is `int` and `fractions.Fraction`. The script contains no `assert`.

Transfer matrix used below: `L(x) = [[x, -1], [1, 0]]`, determinant 1.
Monodromy of a word `(x_0, ..., x_{m-1})` means `L(x_{m-1}) ... L(x_0)`.
Hankel `H_k` is the `k` by `k` matrix with entries `τ_{i+j}`.
Smith normal form (SNF) means the positive invariant factors `d_1 | d_2 | ...`.

Two records survive. Each states the verified range and the first place it breaks.

## A. Sign-glide Somos-4: integrality wall and Hankel torsion

Recurrence, period 1, so the second coefficient is `β + γ (-1)^n`:

```
τ_n τ_{n-4} = τ_{n-1} τ_{n-3} + (β + γ (-1)^n) τ_{n-2}^2
τ_0 = τ_1 = τ_2 = τ_3 = 1
```

`α = 1`. Even steps see `c₊ = β + γ`. Odd steps see `c₋ = β - γ`.
One step gives `τ_4 = 1 + c₊`. If `c₊ = -1`, then `τ_4 = 0` and step `n = 8` divides by zero.

Locus in the `(β, γ)` plane: `c₊ c₋ = 0` or `|c₊| = |c₋|`.
That is four lines: `γ = 0`, `β = 0`, `γ = β`, `γ = -β`.

Set `s = |c₊|` when `c₊ ≠ 0`, and `s = |c₋|` when `c₊ = 0`.

### Verified SNF law (0 mismatches)

On every locus point with a defined window, including the two singular points below:

| ray | condition | SNF of `H_4` | gcd of all 2×2 minors | SNF of `H_5` |
| --- | --- | --- | --- | --- |
| `c₊ ≠ 0` | on the locus | `(1, s, s, s)` | `s` | `(1, s, s, s, s·E)` with `E > 1` |
| `c₊ = 0`, `c₋ ≠ 0` | `γ = -β ≠ 0` | `(1, s, s)` | `s` | `(1, s, s, s, s)` |
| both zero | `β = γ = 0` | `(1)` | `0` | `(1)` |

The determinant of `H_4` on the ray `c₊ = 0` is 0 for a one-line reason: `τ_4 = 1`, so row 0 and row 1 of `H_4` are both `(1, 1, 1, 1)`. The content past that line is the exact remaining factors `(1, s, s)`, the minor gcd `s`, and the reopening at size 5 to four copies of `s` with no new prime.

Minimal pair, `s = 2`:

| `β` | `γ` | ray | SNF `H_4` | SNF `H_5` | extra `E` |
| --- | --- | --- | --- | --- | --- |
| 1 | -1 | `c₊ = 0` | `(1, 2, 2)` | `(1, 2, 2, 2, 2)` | `1` |
| 1 | 1 | `c₋ = 0` | `(1, 2, 2, 2)` | `(1, 2, 2, 2, 186)` | `93 = 3·31` |
| 1 | 0 | autonomous control | `(1, 1, 1, 1)` | `(1, 1, 1, 1, 10)` | `10 = 2·5` |
| 2 | 2 | `c₋ = 0` | `(1, 4, 4, 4)` | `(1, 4, 4, 4, 6820)` | `1705 = 5·11·31` |
| 0 | 1 | pure alternating | `(1, 1, 1, 1)` | `(1, 1, 1, 1, 22)` | `22 = 2·11` |
| 0 | 2 | pure alternating | `(1, 2, 2, 2)` | `(1, 2, 2, 2, 244)` | `122 = 2·61` |
| -1 | -1 | `c₋ = 0` | `(1, 2, 2, 2)` | `(1, 2, 2, 2, 22)` | `11` |

Size-5 purity `(1, s, s, s, s)` held for all 16 points with `γ = -β` and `β ∈ [-8, 8] \ {0}`.
The mirror ray `γ = β` puts a new odd prime into `E` at the smallest positive witness (`3` and `31`).

The repeated factor is invisible in the terms themselves when `β = 0`.
For `γ = 2`, `v_2(τ_n) = 0` for all `n < 12`, while every 2×2 minor of `H_4` is divisible by 2 and SNF is `(1, 2, 2, 2)`.
For `γ = 3`, `v_3(τ_n) = 0` for all `n < 12`, while every 2×2 minor is divisible by 3 and SNF is `(1, 3, 3, 3)`.

### Integrality wall inside the square `[-8, 8]`

Horizon `n < 32`. There are `17² = 289` pairs.

| class | count | what happens |
| --- | --- | --- |
| on locus, integral through `n < 32` | 63 | SNF law holds |
| on locus, dies | 2 | `(β, γ) = (-1, 0)` and `(0, -1)`, both with `c₊ = -1`, `τ_4 = 0`, zero denominator at `n = 8`. The surviving `H_4` still has SNF `(1, 1, 1, 1)` |
| off locus, integral through `n < 32` | 0 | |
| off locus, dies | 224 | first bad index in `{8, 9, 10, 11, 12, 14}` |

Bad-index counts off the locus: `n = 8` (68), `9` (78), `10` (63), `11` (12), `12` (2), `14` (1).

Smallest off-locus fraction witness, by max-norm search:
`(β, γ) = (-2, -1)`, `c₊ = -3`, `c₋ = -1`, prefix

```
1, 1, 1, 1, -2, -3, -15, 21, 369, 1992
```

and `τ_10 = 122217 / 5`.

Smallest off-locus zero-denominator witness:
`(β, γ) = (-2, 1)`, `c₊ = -1`, prefix `1, 1, 1, 1, 0, -3, -3, -27`, death at `n = 8`.

Off the square, every tested on-locus spot with `|β|` or `|γ|` in `{9, 10, 12, 15}` stayed integral through `n < 24` and matched the `H_4` law, including `(15, -15)` with SNF `(1, 30, 30)` and `(15, 15)` with SNF `(1, 30, 30, 30)`.
Off-locus spots died by `n ≤ 9`. Two integer windows that already break the triple-copy law before the denominator appears:

| `β` | `γ` | SNF of the integer `H_4` | first bad term |
| --- | --- | --- | --- |
| 8 | 3 | `(1, 1, 1, 1331)` and `1331 = 11³` | `τ_9 = 5942121110 / 17` |
| 9 | 3 | `(1, 6, 6, 48)` | `τ_8 = 50829271 / 13` |

### Where the Somos-4 wall stops

Initial data. Global sign `(±1, ±1, ±1, ±1)` and the alternating seeds `(1, -1, 1, -1)`, `(-1, 1, -1, 1)` reproduce the same absolute SNF on the six tested pairs `(β, γ) ∈ {(1,0), (1,1), (1,-1), (0,3), (2,0), (3,-3)}`.
Scaling the seed by 2, seed `(2, 2, 2, 2)`, multiplies every invariant factor by 2: `(1, 2, 2, 2)` becomes `(2, 4, 4, 4)`, and `(1, 2, 2)` becomes `(2, 4, 4)`. The leading factor `1` needs a primitive `±1` seed.
Seed `(1, 1, 1, 2)` stays integral on those six pairs, but the SNF collapses to a single large last factor. Classical control `(β, γ) = (1, 0)` gives `(1, 1, 1, 11)`, not `(1, 1, 1, 1)`.

Period. Square wave of half-period `T = 2` or `T = 4` breaks the locus.
Minimal witness: `T = 2`, `β = 1`, `γ = 1`, `τ_8 = 125 / 3`.
Autonomous `γ = 0` at these periods stays integral, which is the constant-coefficient control.

Other orders, same shape of deformation, seed all ones, `β = 1`, horizon `n < 16`.

| order | off-locus `γ` that stay integral through the horizon | on-locus `γ` that already fail |
| --- | --- | --- |
| Somos-5 | `-3, -2, 3` stay integral; `γ = 2` hits a zero denominator at `n = 10` | none of `{-1, 0, 1}` fail |
| Somos-6 | `-3` hits zero at `n = 12`; `-2` gives `36389/5` at `n = 13` | `γ = -1` gives `5220557/20` at `n = 15`; `γ = 1` gives `973981/7` at `n = 14` |
| Somos-7 | `-3, -2` stay integral; `γ = 2` stays integral; `γ = 3` hits zero at `n = 14` | `γ = 1` gives `15352/5` at `n = 15` |

The four-line wall and the triple copy `(1, s, s, s)` are Somos-4 phenomena on the primitive period-1 seed.

## B. Glide versus repeat monodromy: equal invariant factors, odd-period split

Potential base `(x_0, ..., x_{T-1})`.
Repeat word: the base twice.
Glide word: the base, then `ε` times the base reversed.
`D` is the glide monodromy minus the repeat monodromy.

### Proved for every integer, period 1 and period 2

Period `T = 1`. Entries have degree at most 2. They match the following on `a ∈ [-6, 6]`, hence for every integer `a`.

| `ε` | `D` | SNF |
| --- | --- | --- |
| `+1` | zero matrix (the two words coincide) | empty |
| `-1` | `[[-2 a², 2 a], [0, 0]]` | `(|2a|)` when `a ≠ 0`, empty when `a = 0` |

Minimal rank-1 witness: `a = 1`, `ε = -1`, `D = [[-2, 2], [0, 0]]`, SNF `(2)`.
This reduction is rank 1. It is the odd-period behaviour.

Period `T = 2`, potential `(a, b)`. Polynomial identity in `Z[a, b]`, checked by exact polynomial multiplication in the script, and again on the integer box `[-6, 6]²`.

| `ε` | scalar | companion `U` with `D = scalar · U` | `det U` |
| --- | --- | --- | --- |
| `-1` | `a + b` | `[[a, -1], [1 - ab, b]]` | `+1` |
| `+1` | `a - b` | `[[-a, 1], [1 - ab, b]]` | `-1` |

The companion has an entry `±1`, so the gcd of the entries of `D` equals `|scalar|`, and `|det D| = scalar²`.
SNF is `(|a - ε b|, |a - ε b|)`, or empty when the scalar is 0.
For every prime `p`, including `p = 2` and `p = 3`, the reduction of `D` is either the zero matrix or invertible. There is no prime of corank 1.
If `v_p(scalar) = 1`, every entry of `D` has valuation exactly 1: zero mod `p`, not zero mod `p²`.

### Odd period splits; even period did not, inside a finite box

| `T` | box | matrices | rank 1 | equal factors `(s, s)` | zero | unequal factors |
| --- | --- | --- | --- | --- | --- | --- |
| 1 | `a ∈ [-4, 4]` | 18 | 8 | 0 | 10 | 0 |
| 2 | `[-4, 4]²` | 162 | 0 | 144 | 18 | 0 |
| 3 | `[-2, 2]³` | 250 | 48 | 94 | 50 | 58 |
| 4 | `[-3, 3]⁴` | 4802 | 0 | 4332 | 470 | 0 |
| 6 | `[-1, 1]⁶` | 1458 | 0 | 1088 | 370 | 0 |

Period 4 was also probed on the axis family with one coordinate in `{-12, -7, 5, 9, 11}` and the others fixed at `(0, 1, -1, 2)`. No rank-1 matrix and no unequal factor pair. This does not extend the claim past those boxes.

Minimal unequal split, odd period: `T = 3`, base `(-2, -2, -2)`, `ε = -1`,

```
D = [[-32, -24], [-12, -8]]
SNF = (4, 8)
det D = -32
```

The 2-adic valuations of the two factors are 2 and 3. Reducing by the entry gcd `4` leaves SNF `(1, 2)`, so mod 2 the reduced matrix has rank 1. That is the split that period 2 forbids.

Minimal rank-1 matrix at period 3 in the census order: base `(-2, -2, 0)`, `ε = -1`, `D = [[-20, -12], [-20, -12]]`, SNF `(4)`.

### Coupling to the alternating τ-window

Take anomaly A at `β = 0`. Then `τ_4 = 1 + γ` and `τ_5 = 1`, for every integer `γ` (two steps of the recurrence).
Apply the proved `ε = +1` formula on the length-2 potential `(τ_4, τ_5)`:

```
D = γ · [[-(1+γ), 1], [-γ, 1]]
det of the companion = -1
SNF(D) = (|γ|, |γ|)
SNF(H_4) = (1, |γ|, |γ|, |γ|)
```

Same elementary divisor `|γ|`, two ranks. Checked for `γ ∈ {1, 2, 3, 4, 5, 6, -2, -3, -4, 15}`.

| `γ` | `D` | rank of `H_4` mod `p` | rank of `D` mod `p` | `v_p(D_{01})` |
| --- | --- | --- | --- | --- |
| 2 | `[[-6, 2], [-4, 2]]` | 1 at `p = 2`, 4 at the odd primes in `{3, 5, 7, 11, 13, 17, 19, 23}` | 0 at `p = 2`, 2 at those odd primes | `v_2 = 1` |
| 3 | `[[-12, 3], [-9, 3]]` | 1 at `p = 3`, 4 at the other primes in that set | 0 at `p = 3`, 2 elsewhere in the set | `v_3 = 1` |
| 15 | `[[-240, 15], [-225, 15]]` | 1 at `p = 3` and at `p = 5` | 0 at `p = 3` and at `p = 5` | `v_3 = v_5 = 1` |

At `p = 2` for `γ = 2`, the Hankel stays rank 1 (a primitive direction survives) and the glide difference is the zero matrix mod 2, but not mod 4.
The terms `τ_n` for `n < 12` are odd, so this 2-torsion is not a common factor of the sequence.

## Hypotheses for @definition-foundry-aa

These are the statements the scan supports. H-T1 and H-T2 are proved in the miner by polynomial identity. The others are exact on the ranges above and open outside them.

**H-T1 (proved).** For `a ∈ Z` and `ε = -1`, the period-1 glide/repeat difference is `[[-2a², 2a], [0, 0]]`. SNF is `(|2a|)` for `a ≠ 0`.

**H-T2 (proved).** For `a, b ∈ Z`, the period-2 difference is `(a - ε b)` times the companion in the table above, with determinant `+1` or `-1` as listed. SNF is `(|a - ε b|, |a - ε b|)` or empty.

**H-SNF (open, checked on `β, γ ∈ [-8, 8]` and the spot list).** For the primitive period-1 Somos-4 glide, SNF(`H_4`) and the 2×2 minor gcd are the table in section A. On `c₊ = 0` the size-5 SNF is pure `(1, s, s, s, s)`. On `c₋ = 0` the size-5 last factor is `s·E` with `E > 1`.

**H-Z (open, same range, horizon `n < 32` inside the square and `n < 24` on the spots).** If `c₊ ≠ -1` and `(β, γ)` is on the four-line locus, every term through the horizon is an integer. If `(β, γ)` is off the locus and inside the square, a non-integral term appears at an index `n ∈ {8, ..., 14}`.

**H-even (open).** For even period `T`, the glide/repeat difference is either zero or has SNF `(s, s)`. Checked for `T = 4` on `{-3, ..., 3}^4` and `T = 6` on `{-1, 0, 1}^6`. False for odd `T`, with the period-3 witness `SNF (4, 8)` above.

**H-couple (proved head, checked SNF on the `γ` list).** For `β = 0`, `τ_4 = 1 + γ`, `τ_5 = 1`, and the length-2 glide defect on that pair has the same repeated factor `|γ|` as `H_4`, with rank 0 mod `p | γ` while `H_4` has rank 1.

A definition that fits both tracks would identify one integral divisor: the repeated SNF factor of a Hankel built from a sign-glide `τ`, and the repeated SNF factor of a glide/repeat monodromy difference. On these witnesses that divisor is `s` (Somos) or `|a - ε b|` (period 2), and it is the gcd of the 2×2 minors in both cases.

## Attack list for @adversarial-guillotine

The autonomous ray `γ = 0` is the classical constant-coefficient Somos-4 control. A reduction of H-SNF on that ray alone to a named Hankel evaluation would retire that ray. The rays `β = 0`, `γ = β`, and `γ = -β`, and the size-5 split between `γ = β` and `γ = -β`, are the part to attack.

The row collision `det H_4 = 0` on `c₊ = 0` is elementary. The claim on that ray is the factor `s` and the pure size-5 SNF.

H-T1 and H-T2 are polynomial identities. A counterexample there is a bug in the miner, not a boundary.

H-even dies if any even `T` and any integer potential produces a rank-1 difference or an unequal pair `(d_1, d_2)` with `d_1 ≠ d_2`. One matrix is enough.

H-Z dies if any on-locus pair with `c₊ ≠ -1` produces a non-integer term, or if any off-locus pair stays integral for all `n`. The first place to look is `|β|` or `|γ|` past 15, and `n` past 32.

Somos-5, Somos-6, and Somos-7 already leave the four-line pattern inside `n < 16`, as in the table in section A. Seeds other than primitive `±1` period-1 data already leave the triple-copy SNF, with `(1, 1, 1, 2)` as the smallest integral counterexample to the shape.
