# LPI-500 weaver notes — smooth radix vs dyadic, four lineages

Script: `weaver/smooth_radix_pareto.py`. Every assert in that file passed.
Quantities below are exact `Fraction` identities unless the line says Decimal or float64.
RAG (read-only): `tradition:T5_ancient_egypt_unit_fractions_frustum` already indexes standalone RMP `2/n` and MMP #14; `tradition:T1_islamicate_golden_age` indexes al-Kashi and al-Tusi; `tradition:T4_east_asian_fangcheng_crt_dougong` indexes fangcheng and Qin non-coprime CRT; `tradition:T3_south_asian_prosody_grammar_kerala` indexes Madhava. Re-proving those alone is `N0`.

## Exact question

Does inserting the factors 3 and 5 into a `2^k` scale (the Babylonian scales `60 = 2^2·3·5` and `240 = 2^4·3·5`, and generally `2^k·3^a·5^b`) strictly improve quantization error, or exactness per bit, for a uniform LUT, a 2-slice E4M3 split, or a rational Givens rotation?

Three different objects got conflated in the ring brief. They have three different answers.

## 1. Uniform LUT

Model: `B` register bits address `k = 0 .. D-1`, `B = ceil(log2 D)`, reconstruction `k/D` on `[0,1]`, `L_∞ = 1/(2D)`. The dyadic scale that fills the same register is `2^B`.

Because `2^{a+3} < 2^a·15 < 2^{a+4}`, a scale `2^a·15` always sits in a register of `a+4` bits whose full dyadic fill is `2^{a+4}`. The `L_∞` ratio is exactly

```
2^{ceil(log2 m)} / m
```

for odd part `m`:

| odd part m | examples | L_∞ penalty vs full dyadic register |
|---|---|---|
| 1 | 64, 256, 1024 | 1 |
| 3 | 48, 96, 192 | 4/3 = 1.3333 |
| 5 | 40, 80, 160 | 8/5 = 1.6000 |
| 15 | 60, 240, 960 | 16/15 = 1.0667 |

Measured anchors:

- `D=60` vs `2^6=64`: ratio `64/60 = 16/15`. Error at `1/3` is `0` on 60 and `|21/64 - 1/3| = 1/192` on 64.
- `D=240` vs `2^8=256`: ratio `256/240 = 16/15`. Error at `1/3` is `0` vs `1/768`.
- `D=960` vs `2^{10}=1024`: ratio `1024/960 = 16/15`. Error at `1/3` is `0` vs `1/3072`.

Smooth target list (15 fractions: thirds, fifths, and products through `1/60`): every `2^a·15` hits `15/15`. Every pure `2^B` hits `0/15`, because those targets are not in `Z[1/2]`.

Dyadic target list `{1/2,1/4,3/4,1/8,3/8,5/8,7/8}`: `D=60` hits only `{1/2,1/4,3/4}` (`3/7`), since `8` does not divide `60`. `D=240` hits `7/7`.

Ring split, necessary and observed: `2^k·3` hits thirds and misses fifths; `2^k·5` hits fifths and misses thirds; `2^k·15` hits both. Uniform error depends only on the size of `D`, and the largest `D` a `B`-bit register can hold is `2^B`.

## 2. Unstructured S_5 Farey codebook

This is the object in `neon_lpi500_lab.py`: every `k/s` with `s ∈ S_5`, `s ≤ cap`, inside `[1/2,1]`. It is not the uniform grid `1/60`.

Exact half-gaps (worst gap listed):

| cap | N | S_5 L_∞ | worst gap | vs matched-N uniform | vs `2^{floor(log2 N)}` bins |
|---|---|---|---|---|---|
| 12 | 16 | 1/24 | [11/12, 1] | 2.5000× | 2.6667× |
| 24 | 35 | 1/48 | [23/24, 1] | 2.8333× | 2.6667× |
| 30 | 58 | 1/60 | [29/30, 1] | 3.8000× | 2.1333× |
| 60 | 127 | 1/120 | [59/60, 1] | 4.2000× | 2.1333× |

The matched-N column reproduces the ring's `2.50× … 4.20×`. The `2.50×` at cap 12 is that column. Against the power-of-two bin model the cap-12 ratio is `2.6667×` (`(1/24) / (1/64) = 8/3`).

The worst gap is the last step before `1`, for every cap tested. The second gap at cap 60 is `[1/2, 23/45] = 1/90`. A gap next to `1/2` is real. It is not the maximum, and `[5/8, 2/3]` is not the maximum either.

## 3. Two-slice E4M3

Operational encoder `X = round_E4M3(x) + round_E4M3(S·(x-Xh))/S` on `[1/2, 1]`. Codebook: 253 finite OCP E4M3 values, all dyadic, NaN excluded. `L_∞` from the exact step-function critical points (a `2^{-16}` grid only underestimates it).

The measured `L_∞` is independent of the power of two in `S` once `S ≥ 16`, and it repeats the LUT penalties against the dyadic value `1/1024`:

| odd part of S | L_∞ | ratio to `1/1024` | exact hits on the 10-target list in `[1/2,1]` |
|---|---|---|---|
| 1 (16, 64, 256) | 1/1024 = 9.765625e-4 | 1 | 5/10: `1/2, 3/4, 5/8, 7/8, 1` |
| 3 (48, 192) | 1/768 | 4/3 | 7/10, adds `2/3, 5/6` |
| 5 (80, 320) | 1/640 | 8/5 | 8/10, adds `3/5, 4/5, 7/10` |
| 15 (60, 240, 960) | 1/960 | 16/15 | 10/10, adds all of the above |

Existence over all E4M3 pairs agrees with the operational encoder on `{2/3, 3/5, 4/5, 5/6}`: `S=64` misses all four, `S=192` hits only the thirds, `S=320` hits only the fifths, `S=60` and `S=240` hit all four. Reason: both slices are dyadic, so the representable set lies in `S^{-1} Z[1/2]`. A prime absent from `S` cannot appear in a denominator.

`1/1024` is the mockingbird 2-slice figure (the ring text's `9.75e-4` is this constant, printed short). Raising the dyadic scale from `2^4` to `2^8` does not beat it: E4M3 has three mantissa bits, and a larger residual scale moves into a coarser binade whose ulp cancels the division. Inserting 3 or 5 makes the constant strictly worse by `4/3`, `8/5`, or `16/15`.

## 4. Rational Givens

Mod 3, complete: squares mod 3 are `{0,1}`, so `p^2+q^2 ≡ 0 (mod 3)` forces `p ≡ q ≡ 0`. If `3` divides the hypotenuse of `p^2+q^2 = h^2`, then `3` divides both legs. A lowest-terms rational cosine never has `3` in the denominator. `SO(2) ∩ Z[1/3]^2 = SO(2) ∩ Z[1/6]^2 = C_4`.

Powers of two, exhaustive for `m = 0..20` and closed by the mod-4 descent (squares mod 4 are `{0,1}`, so a sum divisible by 4 has both legs even): the only nonnegative solutions of `x^2+y^2 = 2^m` are `(0, 2^{m/2})` for `m` even and `(2^{(m-1)/2}, 2^{(m-1)/2})` for `m` odd. Rational points with denominator `2^a` need an even exponent, so only the axis solutions. `SO(2, Z[1/2]) = C_4`.

Prime 5: the igi pair `t=2`, `t̄=1/2` gives `(t-t^{-1})/2 = 3/4`, `(t+t^{-1})/2 = 5/4`, hence the rotation `(3/5, 4/5)` with defect `0`. `cos = 3/5` is outside `{0, ±1/2, ±1}`, so Niven's theorem says the angle over `π` is irrational and the cyclic group is infinite. That density is an infinite-bit statement.

Finite net of `{ i^m ρ^k : |k| ≤ N }`, denominator of `ρ^k` exactly `5^k` (checked through `k=12`):

| N | denom bits | angles | max gap |
|---|---|---|---|
| 1 | 3 | 12 | 36.8699° |
| 6 | 14 | 52 | 11.9107° |
| 10 | 24 | 84 | 7.5612° |

Coprime parameter pairs `p>q` both in `S_5` whose hypotenuse `p^2+q^2` is also in `S_5`: `3/61` up to 30, `3/92` up to 60, `3/141` up to 120, `3/218` up to 240. The three seeds are `(2,1,5)`, `(3,1,10)`, `(4,3,25)`. The first two are the same reduced rotation `(3/5,4/5)`; the third is its square `(-7/25, 24/25)`. A generic regular reciprocal pair does not terminate. The identity `(t ∓ t^{-1})/2` is algebraic for every `t ≠ 0`. Sexagesimal termination is the Gaussian subfamily.

Dyadic truncation of this same rotation, then an 8-fold product:

| bits B | one-step defect | orth. bits | 8-fold `max |QᵀQ-I|` |
|---|---|---|---|
| 8 | 205/65536 | 8.32 | 2.530e-2 |
| 16 | 52429/4294967296 | 16.32 | 9.766e-5 |
| exact `(3/5,4/5)` | 0 | ∞ | 0 |

`SO(3)` product of two coupled planes: defect `0`, max denominator `25`. `SO(6)` on two disjoint planes: defect `0`, max denominator `5` (disjoint planes do not multiply the denominators). The prime that does the work is 5. The `2` in `Z[1/10]` is not the unlock.

Primitive triples with `m<400`: hypotenuses divisible by 3: `0`. Primitive hypotenuses that are powers of 5: 7, starting `(3,4,5), (7,24,25), (117,44,125), (527,336,625)`.

## 5. Where 60 meets the CRT lane

`gcd(256,240) = 16`, `lcm = 3840`. Qin recovery of `1000` from residues mod 256 and mod 240 returns `(1000, 3840)`.

Non-coprime pool `[256, 192, 240, 251, 257]`: computed LCM `247706880 = 256·3·5·251·257`. This matches the discovery-map figure. A comment in the sibling classical lab says `247699200`; that comment is an arithmetic slip, the computed value is the one above.

Kernels-shaped pool `256 · {65521,65519,65497,65479,65449,65447,65437,65423}`: `M` has 136 bits. Garner/valli digit stage stays inside a 32-bit bound. Horner peak is 136 bits. Reproduced.

A factor of 240 next to a 256-lane is a non-coprime CRT instance Qin already handles. It is a coarser uniform quantizer than 256. The two operators should not be swapped.

## 6. Lineage 2 — normal forms, recomputed

- RMP 24: `x + x/7 = 19`, false position 7, `x = 133/8`. One linear probe.
- Two-probe excess/deficit on `f(x)=(3/2)x`, target 7, guesses 4 and 6: `x = 14/3`, `f(x)=7`. Same linearity.
- BM 13901 #1 algebra: `x^2 + x = 3/4`, `(x+1/2)^2 = 1`, `x=1/2`. Quadratic cut-and-paste.
- Cubic scaling: `x = (b/a) y` sends `a x^3 + b x^2` to `(b^3/a^2)(y^3+y^2)`. Checked at `(a,b,y)=(2,4,1/2)`. This is not the BM 13901 quadratic. Tablet number for the cubic is left to the Babylon seat.
- al-Tusi: `x^2(a-x)` has maximum `4a^3/27` at `x=2a/3`. For `a=3` the maximum is 4 at `x=2`. The shift `x = 2a/3 + u` kills the linear term: value `= 4a^3/27 - a u^2 - u^3`. A positive real root of `x^2(a-x)=c` exists exactly for `0 ≤ c ≤ 4a^3/27`. Over `C` a cubic still has a root. The rational `4/27` is the critical value of `x^2(1-x)` and is the same rational that ends the GTZ chart window `[-4/27, 0)`. Same constant. The operator that transfers is the real sign, which a field-blind resultant does not see.
- Hermite minors: roots `(1,2,3)` give `(3, 6, 4)`, all positive. Roots `(1, 1±i)` give `(3, -6, -4)`, discriminant `-4`.
- `K_4` Lee–Yang at `u=1/2`, Möbius `z=(1+w)/(1-w)`: `Q(w) = 27/8 + (45/4) w^2 + (11/8) w^4`, odd coefficients 0, discriminant `108 > 0`.

## 7. Lineage 3 — contraction ladder

YBC 7289: `1;24,51,10 = 30547/21600`, error `5.994101e-7` against `sqrt(2)` (~20.67 bits).

Heron bracket from `3/2`, one variable division per step, exact widths:

| step | width | bits | denom bits |
|---|---|---|---|
| 1 | 1/6 | 2.58 | 2 |
| 2 | 1/204 | 7.67 | 4 |
| 3 | 1/235416 | 17.84 | 9 |
| 4 | 1/313506783024 | 38.19 | 19 |
| 5 | (see script) | 78.88 | 40 |

This matches the ring's `2.6 → 7.7 → 17.8 → 38.2` and denom bits `2→4→9→19`.

Newton–Schulz quintic `p(x) = (15/8)x - (10/8)x^3 + (3/8)x^5`. Coefficients lie in `Z[1/2]`. Exact check: `p(1)=1`, `p'(1)=0`, `p''(1)=0`. From `9/10`, exact error bits:

| step | bits | denom bits |
|---|---|---|
| 1 | 8.75 | 20 |
| 2 | 24.94 | 102 |
| 3 | 73.51 | 509 |
| 4 | 219.20 | 2545 |

Float64 on the same recurrence: step 3 residual `1.110223e-16` (one ulp of 1), and step 4 stays there. The ring's `53.0` bits is that ulp. The mathematical step-3 error is `7.457e-23`.

al-Kashi `/3`: nearest `B`-bit dyadic to `1/3` differs by exactly `1/(3·2^B)`. In base 60 the division by 3 is exact (`3|60`). In base 2 it is an infinite series.

80-digit Decimal iteration of `x ← (sin 3° + 4x^3)/3`, true `sin 1°` from Machin `π` and Taylor sine:

| step | Decimal error | float64 error |
|---|---|---|
| 1 | 8.631752e-9 | 8.631752e-9 |
| 3 | 1.281268e-14 | 1.281267e-14 |
| 4 | 1.561028e-17 | 1.387779e-17 |
| 5 | 1.901872e-20 | 3.469447e-18 |
| 6 | 2.317138e-23 | 3.469447e-18 |

`4 sin(1°)^2 = 1.218346e-3` (~9.68 bits/step). `1/625 = 1.6e-3` is an upper bound on a rational ball, not this value. The ring's `1.39e-17` is the float64 step-4 print. The Decimal value is `1.561e-17`.

Replacing `/3` by `round(2^{16}/3)/2^{16} = 21845/65536` on the exact ball map `g(x)=(1/20+4x^3)/3` freezes an orbit gap of `2.547e-7` (~21.9 bits) by step 4, and step 8 does not shrink it. The dyadic constant moves the fixed point; further iteration does not come back.

MMP #14 with `(h,a,b)=(6,2,4)`: both the frustum formula and 3-point Simpson return `56`. Degree of `A(z)` is 2. Already in `T5`.

## 8. Lineage 4 — ledgers

The integer 3-period balance in the ring lab (`opening+in-out-closing = 0`, telescope `0`) is a structural identity. Those particular integers are an illustration, not a transliteration I collated. A real tablet balance is a question for the Babylon seat.

Symmetric Carnot witness, exact in `Z`: the `3-4-5` triangle has inradius `(3+4-5)/2 = 1`. The `3×4` rectangle, either diagonal, has inradius sum `2 = 2`. This is the symmetric case. The general Japanese theorem measurement stays with `LPI-498`.

`QᵀQ - I = 0` for the `(3/5,4/5)` frame is the multiplicative defect-zero balance. It is the same shape of certificate as the additive ledger. It is not, by itself, an Energy–Casimir foliation. Arnold's second-variation inertia remains the `LPI-495` operator.

## Verdict I will hand the skeptic

- Uniform LUT and 2-slice E4M3 with an inserted 3 or 5: `HOLD_NO_PR`. Penalty is exactly `4/3`, `8/5`, or `16/15`. Exactness on the primes you included is real and is not a general quantizer win.
- `Z[1/5]` Givens orthogonality: `ESCALATE_TO_PROVER` as `N2`, scoped to exact frames at the group angles (defect 0 in `SO(2)`, `SO(3)` denominator 25, `SO(6)` denominator 5 on disjoint planes). The finite net still has a `7.56°` hole at 24 denominator bits. "Dense" belongs to the infinite-bit group.
- Prime 3 for rotations: killed, by the mod-3 argument, at every bit budget.
- Standalone RMP, MMP #14, and a historical Heron narration: already indexed, `N0` if packaged alone.
- al-Kashi on binary silicon: keep the exact-`/3` contraction as a base-60 fact. A dyadic approximation of `1/3` stalls. Do not certify the float64 print `1.39e-17`.
