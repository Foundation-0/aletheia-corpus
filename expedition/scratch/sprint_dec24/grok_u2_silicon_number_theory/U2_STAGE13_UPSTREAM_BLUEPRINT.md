# Stage-13 upstream blueprint

Executable certificate: `stage13_complete_u2_toolkit.py`.
Julia companion: `SymmetricOzakiSchur.jl` (stdlib `LinearAlgebra` only).
Both files use the language standard library and raise on failure. The Python
receipt is integer lines and ends with `ALL_STAGE13_U2_CHECKS_PASS`.

Three isolated runs print the same bytes, sha256

```
116892648dc60ff1bafe57becb86501ae218cdb4e4929cc800199ff32be64077
```

```
python3 -I -B stage13_complete_u2_toolkit.py
python3 -I -O -B stage13_complete_u2_toolkit.py
python3 -I -B -W error stage13_complete_u2_toolkit.py
```

Each run returns exit code 0 and an empty standard error stream.

## 1. The 24 bound lines

`CUDA.md` lines 209–213 name 24 bound-forming products, in three groups of
6 + 9 + 9, plus one proposal that is not a bound.

| Group | Count | Sites |
| --- | ---: | --- |
| `bounds_second_model` | 6 | `bounds/cell_polynomials.py:337` (J=100, real); `bounds/second_model_suprema.py:349` (J=100, real); `:350` (J=100, real); `:366` (J=5000, complex); `:496` (J=2400, complex); `:500` (J=10, real) |
| `holds` | 9 | `holds/enclosures.py:58` (J=49, real); `:304-305` (J=98, mixed); `:330-331` (J=98, complex); `:332` (J=49, real); `:496` (J=2401, real); `:509` (J=2401, real); `:692` (J=169, real); `:709-711` (J=2401, real); `:741` (J=432000, diagonal) |
| `cell_models` bound | 9 | `models/cell_models.py:223` (J=2500); `:229` (J=4); `:231` (J=4); `:488` (J=2500); `:514` (J=10201); `:573` (J=10201); `:723` (J=1200); `:724` (J=1200); `:729` (J=1200) |
| proposal | 1 | `models/cell_models.py:362` |

The heaviest row is J = 432000. A signed dot of that length on binary64
significands needs a modulus strictly above

```
2 * 432000 * (2^53 - 1)^2 + 1.
```

`choose_moduli(131)` meets that inequality for every row in the table,
including the diagonal row, which then tiles into 4 blocks of step 130944.

## 2. Exponent-aligned `choose_moduli`

Digits are 38 bits with 9 redundant bits. For a requested bit width B in
[11, 248] the product P of the selected moduli must satisfy

```
P >= 2^{B+9} + 2^{B-11}.
```

The deletion entry `deletion_dot` refuses B < 131 before any residue is formed.

Real kind-0 moduli are the first coprime descending prefix of

```
256, 255, 253, 251, 247, 241, 239, 233, 229, 227, ...
```

Complex plans take `a` odd split moduli (a square root of −1 exists) and `b`
inert moduli coprime to that split set, and keep the pair that minimises the
channel count `2a + 3b`.

Measured plans:

| Request | Moduli | Channels | What was checked |
| --- | ---: | ---: | --- |
| real B = 131 | 18 | 18 | `floor(log2 P) = 140`, and P meets the redundant-bit need. Moduli: 256, 255, 253, 251, 247, 241, 239, 233, 229, 227, 223, 217, 211, 199, 197, 193, 191, 181 |
| real B = 180 | 25 | 25 | same prefix through 149 |
| complex B = 180 | 20 split + 6 inert | 58 | split: 241, 233, 229, 221, 205, 197, 193, 181, 173, 157, 149, 137, 113, 109, 101, 97, 89, 73, 61, 53. inert: 256, 253, 251, 249, 239, 227 |

`2*20 + 3*6 = 58`.

That 58-channel figure is the composite-packed Gaussian plan at 180 bits
(20 split + 6 inert). The bitmask result on odd split packings at most 255
locks this count as optimal for Gaussian residues at that width. This
certificate does not claim a Gaussian repack below 58 channels. Eisenstein
`Z[ω]` is a different order and is the plan that improves on 58; it is not a
repacking of these Gaussian moduli.

## 3. Theorem C dropped-bit enclosure

Write each summand `s = q G + ρ` with grain `G >= 1`. Python integer division
puts `ρ` in `[0, G)`. For `J` summands the dropped part therefore lies in
`[0, J(G-1)]`, which is contained in the symmetric interval

```
[-J(G-1), J(G-1)].
```

The true sum is `G * Σ q + Σ ρ`, so it lies in the centre interval
`centre + [-J(G-1), J(G-1)]`. The radius stored by `theorem_c` is exactly
`J(G-1)`. The sample `G = 256`, five inputs, checks both containment and
`radius = 5 * 255`.

## 4. Cauchy norm gate

`rns_dot` reconstructs the balanced Chinese-remainder value and then requires

```
||x||_2 ||y||_2 < P/2.
```

If the gate fails it raises `ValueError`. If the gate passes, the reconstructed
integer is compared with the exact integer dot and the run stops on a mismatch.
`deletion_dot(..., 131)` accepts `(100, -4, 20) · (3, 5, -6)`. The same entry
rejects the saturated length-2 row of `2^80`, and it rejects `B = 130`.

A 122-bit plan (product below `2^131`) does not reconstruct `2^800 + 1`. The
balanced residue differs from the integer. Alignment is what makes `B = 131`
a deletion of the bound lines. An unaligned window of the same width is not.

## 5. Why unaligned binary64 needs a Kulisch modulus `P >= 2^4221`

The largest finite binary64 value is `(2^53 - 1) 2^971`. The largest product of
two finite values, and the smallest positive product of two subnormals, span

```
2^1942  down to  2^{-2148}.
```

The gap is `1942 - (-2148) = 4090` bits. Clearing the bottom bit `2^{-2148}`
turns the largest product into the integer

```
(2^53 - 1)^2 * 2^4090 = 2^4196 - 2^4144 + 2^4090.
```

A sum of `J = 2^24` copies of that integer is

```
2^4220 - 2^4168 + 2^4114.
```

That sum is strictly above `2^4219` and strictly below `2^4220`. A signed
modulus must exceed twice the sum. `2^4220` does not (`2 * sum > 2^4220`), and
`2^4221` does (`2 * sum < 2^4221`). The least power-of-two signed modulus is
therefore `P >= 2^4221`.

Folding the same integer into a 131-bit window loses the unit. With

```
shift = bit_length(max_product) - 131 = 4065,
```

`max_product >> 4065` equals `(max_product + 1) >> 4065`. A 131-bit unaligned
accumulator cannot tell those two products apart. `P >= 2^131` reconstructs an
exponent-aligned dot. It does not reconstruct an unaligned binary64 dot.

## 6. Why `rns62` and `rns84` miss the Stage-13 floor

The Stage-13 integer is

```
152642 * 10^21.
```

Its bit length is 87, and the value is at least `2^86`. The separate ceilings
are `bit_length(152642) = 18` and `bit_length(10^21) = 70`, which add to 88.
That 88-bit sum of ceilings is the aligned floor quoted for this stage. The
tighter joint length is 87. Either number sits above 84.

`rns62` means a modulus `2^62 - 1`. `rns84` means `2^84 - 1`. The balanced
representative of `152642 * 10^21` modulo either of those is a different
integer. Both reconstructions fail. A channel whose product is below `2^84`
cannot be the Stage-13 accumulator.

## 7. Symmetric Ozaki `AA^T` versus a general `AB`

At order `n = 152642`,

```
ceil(log2 n) = 18,
β = floor((53 - 18) / 2) = 17.
```

Six sign-magnitude slices of 17 bits cover 102 bits. Each digit lies in
`[-(2^17 - 1), 2^17 - 1]`. The largest one-slice dot is

```
n * (2^17 - 1)^2 = 2622329577952322 < 2^52 < 2^53.
```

Every subset of signed one-slice products is bounded by that positive
saturation, so a classical binary64 `dgemm` on one slice is an exact integer.
Strassen is excluded. The wide accumulator then rescales by `2^{β(i+j)}`.

Summing two saturated slices before the multiply does not fit:

```
n * (2^18 - 2)^2 = 10489318311809288 = 2^53 + 1482119057068296.
```

The largest `n` for which that paired square still fits in the 53-bit integer
range is

```
(2^53 - 1) // (2^18 - 2)^2 = 131074.
```

Symmetric schedule. Only pairs `i <= j` are formed: `6 * 7 / 2 = 21` products,
each of inner length `n`. The diagonal is added once. For `i < j` the wide
integer accumulator adds `2^{β(i+j)} (M + M^T)`. A 3-by-4 Gram whose entries
carry a `2^85` column bias matches the integer product, and the same Gram with
the slice products evaluated in binary64 matches it again. The binary64
evaluation runs after the slice. `2^85 + 3` is not a binary64 value, and
`round` through a 64-bit integer overflows past `2^63`, so the raw Stage-13
entry is never the `dgemm` input. Each 17-bit digit is an exact binary64
integer, and every classical partial sum of those digits stays below `2^52`.

General schedule. An `AB` product forms all `6 * 6 = 36` width-K products.

Concatenated schedule. Diagonal blocks stay width K. Off-diagonal blocks use

```
concat(L_i, L_j) * stack(R_j, R_i) = L_i R_j + L_j R_i,
```

which is one width-2K product. At `β = 17` that is 6 + 15 = 21 launches and
the arithmetic volume of 36 width-K products. A 2-by-3 times 3-by-2 integer
matrix matches both schedules. At `β = 16` the same 102 bits need 7 slices, and
the symmetric-style concat launch count is `7 * 8 / 2 = 28`.

## 8. Xeon AMX-INT8 `tdpbssd`

The instruction tile is 16×64 by 64×16, int8 inputs, int32 accumulator.
`TILE_K = 128` is two of those K-tiles. The contract is

```
K_BLOCK_MAX = 131056,
TILE_STEP   = (131056 // 128) * 128 = 130944.
```

`130944` is a multiple of 64. The signed corner is `(-128) * (-128) = 16384`.

| Span | Corner product | Slack to `2^31 - 1` |
| --- | ---: | ---: |
| 130944 | 2145386496 | 2097151 |
| 131056 | 2147221504 | 262143 |
| 131072 | 2147483648 | does not fit in signed int32 |

`131072 * 16384 = 2^31`. The interior corner `127 * 127 * 131056` is stricter
still and also fits. The scheduler pads each piece up to a multiple of 64,
refuses a padded length above the step, and refuses a corner product above
`2^31 - 1`. The row `J = 432000` is covered by 4 tiles whose raw lengths sum
to 432000. A length-200 alternating int8 dot matches the integer sum.

## 9. Shifted LDL panels at `δ = 10^{-21}`

Eight products, with `L = 2^27` so each large product is `2^54`:

```
2^54, 2^54, -1, -1, -1, -2^54, -2^54, +1.
```

The integer sum is −2. Left-to-right binary64 evaluates to +1.0, because each
unit is below the ulp of `2^54` and `2^55`.

Six products:

```
2^54, 2^54, +3, -2^54, -2^54, -1.
```

The integer sum is +2. Left-to-right binary64 evaluates to −1.0.

Adding `δ = 1/10^21` in exact arithmetic (`exact * 10^21 + 1`) keeps the signs
`[-1, +1]`. Adding the binary64 rounding of `δ` keeps the floating signs
`[+1, -1]`. The certified signs therefore do not flip relative to the unshifted
integers (0 flips). The floating signs disagree in both panels (2 disagreements).

The same eight-term dot, repaired by two Ozaki slices of 17 bits, returns −2.
The six-term repair returns +2. `choose_moduli(64)` also returns −2 for the
eight-term dot.

## 10. Certified `exp` (`theoremE`)

Domain `|x| <= 746`. The function returns `(k, m_hi, m_lo, err_bound)` with

```
|1 + m_hi + m_lo - exp(x) 2^{-k}| <= err_bound <= 2^{-96}.
```

Reduction uses an integer enclosure of `ln 2` from `Σ 1/(n 2^n)`, overlapped
with the independent series `2 artanh(1/3)`. The argument is split as
`x = k ln 2 + r` with `|r| <= (ln 2)/2 < 7/20`. The exponential on that disk
is a degree-32 Horner form in fixed point at scale `2^220`, plus a Lagrange
remainder bounded by `exp(|r|) < 3/2`. Fourteen samples from 0 through ±746
stay inside the oracle enclosure. On `|x| <= 10` the reconstructed value also
lies within four binary64 ulps of `math.exp`; the rational significand is
tighter than a correctly rounded binary64, so the comparison is in ulps.

## 11. `sin` / `cos`, and Payne–Hanek past `2^20`

`theoremSC` accepts `|x| <= 2^20` and returns a double-double sine and cosine.
On the fourteen samples the absolute error is at most `2^{-96}`. Whenever the
enclosure stays one-signed, the same error is at most `2^{-68}` times the
lower magnitude.

`o_sin` and `o_cos` accept every finite binary64 with `|x| <= 2^1000` and
return a double-double. They do not return an open sentinel. The upstream
fallback past `|x| > 2^20` (`Kernel.lean` lines 336 and 347) is the path this
reduction replaces.

Payne–Hanek, integer form.

1. Build an integer enclosure of `π * 2^{prec}` by Machin’s formula
   `16 atan(1/5) - 4 atan(1/239)`. An independent enclosure
   `4 (atan(1/2) + atan(1/3))` must overlap it. A 15-digit prefix anchor
   `3141592653589793 / 10^15` must meet the Machin interval.
2. The working integer is `(2/π) * 2^{prec}`. Because `π` is already stored in
   units of `2^{prec}`, that integer is `2 * 2^{2 prec} / π_int`. Dividing by
   only one factor of `2^{prec}` yields `floor(2/π) = 0` and collapses every
   quadrant. Both endpoints are multiplied, in 32-bit limbs, by the 53-bit
   significand. The limb product is required to equal the schoolbook integer
   product, and those limb products are the numbers that enter the interval.
3. The exponent of the binary64 input shifts the product. The resulting
   interval isolates an integer `q` only when it lies strictly inside
   `(q - 1/2, q + 1/2)`. Then `ρ = x - q π/2` satisfies `|ρ| <= π/4`, and the
   returned quadrant is `q mod 4` in `{0,1,2,3}`.
4. The public entry starts at `prec = 1024 + exponent + 128` and doubles up to
   16384 until the `ρ` enclosure sits inside `[-π_hi/4, π_hi/4]`. It returns
   `(quadrant, r_hi, r_lo, err_bound)`.

The checker evaluates

```
±2^20, ±2^25, ±2^100, ±2^500, 2^1000,
±float.fromhex("0x1.25133ca3904dfp+20").
```

All ten reductions isolate, the reduced enclosure is inside `π/4`, the
double-double error is at most `2^{-80}`, and the quadrant agrees with a second
reduction that uses only the two-atan enclosure of `π`. Sine and cosine of the
reduced angle are degree-24 Taylor forms (Lipschitz constant 1 on the
enclosure) plus the quadrant map

```
sin: (sin, cos, -sin, -cos),
cos: (cos, -sin, -cos, sin).
```

Both transformed values meet the independent Taylor oracle. The open-fallback
count on this set is 0.

## 12. Certified complex quotient

Numerator and denominator are scaled into `[1/2, 1)` by `frexp`. Smith’s
rotation is evaluated in double-double: if `|c| >= |d|`, set `r = d/c` and

```
den = c + r d,
re  = (a + b r) / den,
im  = (b - a r) / den,
```

and the swapped form otherwise. The exponent difference is restored with
`ldexp`. The error of each part is the exact distance, as a power of two,
from that double-double to the rational quotient

```
(ac + bd) / (c^2 + d^2),   (bc - ad) / (c^2 + d^2).
```

On the ten samples, including a `2^{-60}` perturbation, a `2^{120}` numerator,
and a near-tied denominator, the largest error is 1 milli-ulp. That is under
2 binary64 ulps and under the 2.1 ulp allowance. The previous tight margin was
2.00 ulp against a 2.1 ulp budget. The measured gap is three orders smaller.

## 13. Julia companion

`SymmetricOzakiSchur.jl` exports `BETA = 17`, `SLICES = 6`,
`STAGE_ORDER = 152642`, `K_BLOCK_MAX = 131056`, `TILE_STEP = 130944`.
`symmetric_gram` counts the 21 upper-triangle products and applies the wide
`M + M'` update. `symmetric_gram_float64` takes `AbstractMatrix{<:Integer}`,
slices that integer matrix, and only then builds the binary64 factors for
`mul!(buffer, left, transpose(right))`. The buffer is converted with
`BigInt.(round.(Int64, buffer))`. `selfcheck` feeds a Gram whose entries exceed
`typemax(Int64)` (`2^85` column bias), requires 21 float launches, and matches
the integer product. It also checks the saturated dot
`2622329577952322 < 2^52`, the paired overflow of `2^53`, and

```
130944 * 128^2 <= typemax(Int32),
131056 * 128^2 <= typemax(Int32),
(1 << 17) * 128^2 == (1 << 31).
```

File sha256:

```
0870215efa3b6cb57601796d7d221c836427ff21507f29b586d0327054d1af11
```

The Python receipt hashes this file and does not execute it. A Julia binary
was not available in the environment that produced the receipt, so
`SymmetricOzakiSchur.selfcheck()` has not been run here. The expected return
is the string `SYMMETRIC_OZAKI_SCHUR_OK`.

## 14. What the receipt records

`choose_moduli(131)` has 18 moduli and product floor-log 140.
`choose_moduli(180)` has 25 real channels and 58 complex channels.
Kulisch signed width 4221, window shift 4065.
Stage-13 product bits 87, separate ceilings 88, and both `rns62` and `rns84`
fail to reconstruct.
Ozaki `β = 17`, 6 slices, `n = 152642`, 21 symmetric products, 36 general
products, 21 concat launches at this `β`, 28 launches at `β = 16`.
Slice dot `2622329577952322`. Paired product `10489318311809288`.
Paired `n` limit 131074.
AMX step 130944, corner product 2145386496, slack 2097151, four tiles on
J = 432000.
Inertia exact values −2 and +2 against binary64 values +1 and −1. Certified
sign flips 0. Binary64 disagreements 2.
`theoremE` on 14 samples, `theoremSC` on 14 samples, Payne–Hanek on 10 samples,
open fallbacks 0, complex-quotient max milli-ulp 1.
