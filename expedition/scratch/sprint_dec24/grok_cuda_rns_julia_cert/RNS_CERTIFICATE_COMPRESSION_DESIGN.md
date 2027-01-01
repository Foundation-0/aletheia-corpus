# RNS certificate compression

Exact integer design for the unforced 3D Navier–Stokes certificate. The checker is `verify_rns_cert_prototype.py`. It uses Python integers only: no floating literal, no true division, no `assert`. Three runs

```
python3 -I -B verify_rns_cert_prototype.py
python3 -I -O -B verify_rns_cert_prototype.py
python3 -I -B -W error verify_rns_cert_prototype.py
```

print the same text, SHA-256 `2198ead9823fa3565d5fd5aa4d96858443b8d838852a47d7cdbf6d0496c385f0`. The last line is `ALL_RNS_CERT_CHECKS_PASS`.

The speedup below is an exact multiply count. A wall-clock number would change between `-O` and the default interpreter, so it is not part of the receipt.

## 1. Where the 1,362,896,250,880 bytes are

`papers/hf_tree.json` is ten files. Seven of them are the tar parts. The script reads the tree and checks each size.

| object | bytes |
|---|---:|
| `alpha1.tar.part00` … `part05` | 195,000,000,000 each |
| `alpha1.tar.part06` | 192,896,250,880 |
| seven parts | **1,362,896,250,880** |
| `.gitattributes` + `README.md` + `SHA256SUMS.parts` | 4,156 |
| whole tree | 1,362,896,255,036 |

`papers/hf_README.md` says the tar holds 80,670 data files. The inner directory sizes are not in the tree. Mean size is 16,894,709 bytes, with remainder 75,850 (`1,362,896,250,880 = 80670·16894709 + 75850`).

The file *counts* are in the program, and they partition 80,670:

| class | files | share, parts per million |
|---|---:|---:|
| `count/ports/` (`data/read.py`, `PORT_FILES`) | 75,799 | 939,618 |
| `count/models/<cell>.npz` (`run_numbers_20261231.txt`) | 2,548 | |
| `count/holds/` (`HOLD_FILES`) | 1,334 | |
| everything else | 989 | |
| total | 80,670 | |

The 989 are the orbit fields, the weight tables, the mesh record, the splines, and the parameter JSON. `data/format.py` `field_names(k)` builds `2 + 4k` names. At the certificate’s `k = 48` that is 194 named fields (state, surrogate, and 48 each of tangent, force, generator, adjoint). A named field is not one file.

What each class stores:

- **Mesh.** 2,548 cells, blocks `0 … 78` (79 blocks). `LIMITS.md` §0.
- **Weights.** `check_weight_functions` requires `J == len(levels) == 1`. The reader then sets the tensor axis `L = len(levels) + 1 = 2`. `base` is float64 of shape `(5, 2, 2, 2548)`, which is **407,680 bytes**. The low table at `DEPTH_CAP = 46` is float64 of shape `(47, 5, 2548)`, which is **4,790,240 bytes**. Together these two arrays are under 6 MB. The grade arrays are `(depths, 4, 2, 2548)` float64, and this reading does not contain `depths`. They would have to have millions of classes before they could carry the tar.
- **Piecewise polynomials.** Each cell model has members `W`, `O`, `S`, `G`. The 31 December record counted 77,484 arrays of each. Each array is float64 or complex128, and the last axis has degree at most 32 (cell `3_4_2`). The record does not give `nbytes`.
- **Finite-rank / port matrices.** A port file holds column ids and the matrices `w_(n,l)`, `u_(n,l)` with column positions (`data/read.py` `port`). Holds store the pinned columns `b`, `Xb`, `Xc`. These are the cell-local factors of the finite-rank part. The product-row figure 23,727,300 at cell `15_36_5` is an upper bound on a *product* (`labels · per-label + hold columns + port columns`), counting each port once. It is not a stored shape.

**Byte ownership of the tar is not measured.** Assigning every file the integer mean gives the ports `75,799 · 16,894,709 = 1,280,602,047,491` bytes and leaves the fractional remainder elsewhere. That assignment is an extrapolation. It is what the file counts suggest, and it is not a size listing. `hf_tree.json` cannot confirm it. The weight `base` array, whose shape is forced by `J == 1`, is not the terabyte.

A second pile is easy to confuse with the archive. `certificate/README.md` estimates about 65 TB of leaves and about 10 TB of tree parts, about 80 TB of `WORK`, and about 0.2 TB once those arrays are released. Those are scratch products of one run. They are not inside `alpha1.tar`. Two of the fronts that the scratch holds, from `LIMITS.md` §0, have exact lower-triangle sizes if a real double-double entry is 16 bytes and a complex double-double entry is 32 bytes:

| front | order | lower triangle |
|---|---:|---:|
| real, pivot block `k = 28,307` | 152,642 | 186,397,862,448 bytes |
| complex, `k = 13,346` | 79,386 | 100,835,462,112 bytes |
| both | | 287,233,324,560 bytes |

That is the memory of two fronts, not the archive and not the 80 TB estimate.

## 2. What is wrong with a 131-bit modulus on raw binary64

A finite binary64 is an integer multiple of `η = 2^(-1074)`, and its magnitude is strictly less than `2^1024`. The integer `x / η` therefore has magnitude less than `2^2098`. A product of two finite values is an integer multiple of `2^(-2148)`, and that integer has magnitude less than `2^4196` (the checker builds `(2^53-1)^2 · 2^(971+971+2148)` and reads 4,196 bits). The place span quoted by the cross-audit is the same arithmetic: the highest product place `2^1942` down to the lowest place `2^(-2148)` is a gap of **4,090**.

A sum of `J ≤ 2^24` such products has magnitude less than `2^4220`. The signed window that contains every such sum is the open interval `(-2^4220, 2^4220)`, so a single modulus that reconstructs every unaligned dot with error 0 has to satisfy

```
P ≥ 2^4221.
```

The checker’s name for that width is `kulisch_signed_modulus_bits 4221`. The largest product is exactly `2^4196 − 2^4144 + 2^4090`. The sum of `J = 2^24` copies is exactly `2^4220 − 2^4168 + 2^4114`. The least integer modulus is `2|S|+1`, and `2^4221` exceeds that threshold by `2^4169 − 2^4115 − 1`. `2^4221` is the least power-of-two signed modulus.

**Aligned case, where `P ≥ 2^131` is true.** Write each factor by its integer significand, `|m| ≤ 2^53 − 1`, and give every product the same power of two. Then

```
|S| ≤ J · (2^53 − 1)^2 ≤ 2^24 · (2^53 − 1)^2,
2 |S| = 2^131 − 2^79 + 2^25 < 2^131.
```

`P ≥ 2^131` is wider than `2|S|`, so the balanced Chinese-remainder representative is `S`. One `rns62` channel (`P < 2^62`) and one `rns84` channel (`P < 2^84`) are both narrower than `2|S|`. The directory `[REDACTED_SECRET:unix_home_path]/Projects/kernels` is not on this machine; the comparison uses the bit widths in the names. The certificate’s own `choose_moduli(B)` is the right tool for this case: it demands

```
P ≥ 2^(B+9) + 2^(B−11),    11 ≤ B ≤ 248,
```

with digits in base `2^38`, at most 7 digits, moduli at most 256. A demo dot of length 64 whose factors are 40-bit significands is reconstructed exactly by the real plan at `B = 80` (12 moduli).

**Unaligned case, where `P ≥ 2^131` is false.** The checker adds the Kulisch integer of the largest product to the Kulisch integer `1` of the smallest positive product, then shifts both down to a 131-bit window. The two shifts agree, and the two integers do not. A 62-bit modulus likewise folds `2^100 + 17` onto a different balanced representative. Error 0 holds only after a common scale has been fixed and the bits that the scale shifts out have been accounted for.

`K_BLOCK_MAX = 131056` (`residue_product.py`) is a different constraint. The int8 lane’s signed corner is `(−128)·(−128) = 2^14`. The caller length `K ≤ 130944` gives partial `2,145,386,496`. At `K_BLOCK_MAX` the same corner is `2,147,221,504`, which is at most `2^31−1`. The interior corner `127·127·131056 = 2,113,802,224` is smaller. `128^2 · 131071 ≤ 2^31−1`, and `128^2 · 131072 = 2^31`. The prototype does not use that lane.

## 3. Theorems the checker proves on its inputs

Moduli below are pairwise coprime. `balanced(·, P)` is the unique representative in `(-P/2, P/2]`. Sums in each residue ring are exact integer sums. Nothing is associated in IEEE arithmetic, because no IEEE value enters the core.

**Theorem A (CRT).** If `x ≡ y (mod p_i)` for every `i` and `|x − y| < P = ∏ p_i`, then `x = y`. In particular, if `|x| < P/2`, then `x = balanced(CRT(x mod p_i), P)`.

**Theorem B (exact matvec and bilinear form).** Let `A` be an integer matrix and `v` an integer vector. If `P > 2 max_i |(Av)_i|`, the residue matvec equals `Av`. If `P > 2 |v^T A v|`, the residue bilinear form equals `v^T A v`. The same statement with a matching a-priori bound (entry bounds times dimensions, before the product is known) is what the port and the coercive form use.

**Theorem C (dropped bits).** Fix a grain `G = 2^g ≥ 1`. For an integer `s` write `q = s // G` and `ρ = s − q G`, so `|ρ| < G`. For a list of length `J`,

```
Σ s_i = G · Σ q_i + Σ ρ_i,    |Σ ρ_i| ≤ J (G − 1).
```

The centre `G · Σ q_i` is an exact RNS dot of the kept digits. The true sum lies in the centre plus `[-J(G−1), J(G−1)]`. On the demo list the centre is `4,914,176`, the truth is `4,915,229`, and the room is `5,115`. The centre and the truth differ, and the truth lies in the interval.

**Theorem D (Chebyshev tail, re-enclosed).** Let `w_j = t_j + r_j` be integers and `|r_j| ≤ ε`. For every integer vector `v`,

```
Σ w_j v_j^2 = Σ t_j v_j^2 + Σ r_j v_j^2,
|Σ r_j v_j^2| ≤ ε Σ v_j^2.
```

The truncated form plus `[−ε ‖v‖^2, ε ‖v‖^2]` contains the true diagonal form. A finite-rank term that is stored exactly cancels out of the difference. On a one-hot vector at the worst node the difference equals that node’s residual, so the max-norm `ε` is the right constant.

The weight in the prototype is the integer numerator of a Chebyshev series on `[-1, 1]`. With denominator `Δ = 47` and `U_k = T_k(z) Δ^k`,

```
U_0 = 1,  U_1 = z_num,  U_{k+1} = 2 z_num U_k − Δ^2 U_{k-1},
```

and the common denominator is `Δ^8`. Coefficients `(1000, 0, −20, 8, 0, −1, 0, 0, 1)` put the mass in degrees `≤ 3`. Degrees `4…8` are the tail.

## 4. The representative block

Coercive part: the diagonal weight above, on 48 nodes. Finite-rank part: integer factors, 48 by 4 and 36 by 4, with entries in `−9…9` and `−8…8`. The rectangular port is `A = L R^T`. The square form is `diag(w) + L L^T`.

| quantity | value |
|---|---:|
| dense port entries `48·36` | 1,728 |
| thin factors `48·4 + 36·4` | 336 |
| storage, and matvec multiplies | 1,728 / 336 = 5.142857× |
| dense square entries | 2,304 |
| generator entries `48 + 48·4` | 240 |
| square storage | 9.6× |
| Chebyshev coefficients kept | 4 against 48 node weights |
| RNS channels for the port matvec | 7 |
| bilinear tail on the probe | 61 parts per million |
| truncated probe form | still positive (`2,276,089,976,749,496,813` against `2,276,230,876,205,615,207`) |

Both RNS reconstructions match the integer products. The 61 ppm tail is the truncation remainder on this probe; Theorem D is the bound that does not depend on the probe.

These ratios are the compression of this block. They become archive ratios only after a byte listing says how much of the tar is ports of this shape. Applying 5× to 1.36 TB, or quoting 10–30 GB, needs that listing.

Complex plans already in the certificate, recomputed here for `B = 180`:

| layout | channels |
|---|---:|
| real plan | 25 moduli, 25 channels |
| naive 4-real complex | 100 |
| Karatsuba 3-real | 75 |
| Gaussian split, fewest channels | **58** (`a = 20` split, `b = 6` inert; product bit length 190) |

`58` against `100` is 1.724137× fewer channels. The lists are the program’s lists: 22 split moduli, 18 inert moduli, pairwise coprime. Kind 1 uses a root of `−1` and two channels; kind 2 uses three. The operating point is those 20 + 6 moduli. An `H(Z)` kernel stays on its own primes; it does not reuse this list.

Quaternion check, separate from the certificate format: for every odd prime `p ≤ 251` (53 primes) there are `a, b` with `a^2 + b^2 ≡ −1 (mod p)`, and the map

```
w + x i + y j + z k
  ↦  [[ w + a x − b z,  b x + y + a z ],
      [ b x − y + a z,  w − a x + b z ]]
```

preserves the product `(1,2,3,4)·(5,−6,7,−8)`. One `2×2` product is 8 real multiplies. The naive quaternion product is 16. That is an algebraic 2× on those primes. It is not a measured tensor-core speedup, and the certificate does not store quaternion blocks.

Ozaki width at the real front, as integer arithmetic only. `2^17 = 131072 < 152642 ≤ 262144 = 2^18`, so `⌈log2 n⌉ = 18` and `β = ⌊(53−18)/2⌋ = 17`. One saturated slice dot is `n·(2^17−1)^2 = 2,622,329,577,952,322`, which has 52 bits and is an exact binary64 integer. Six slices cover 102 bits. The square schedule is one `dgemm` for every ordered pair of slices, `6^2 = 36` calls of inner length `n`, with the shifted slice matrices added outside binary64. The integer sum of those 36 slice products of `(2^85+1)(2^85+3)` equals the product. A 106-bit significand is 7 slices and `49` square calls.

Sum-first pairing adds two slices before the multiply. The factor is `2·(2^17−1) = 262142`, and

```
n·(2^18−2)^2 = 10,489,318,311,809,288 = 2^53 + 1,482,119,057,068,296.
```

The receipt name `ozaki_paired_excess_over_2_53` is `1,482,119,057,068,296`, that product minus `2^53`. The receipt name `ozaki_paired_excess_over_2_53_minus_1` is `1,482,119,057,068,297`, the same product minus `2^53−1`. Those two excesses differ by 1. The stage-13 stdout keeps the name `ozaki_paired_overflow` for `1,482,119,057,068,297`. The receipt does not print that name.

That product is past the last exact binary64 integer. The largest `n` for which this paired product still fits is `131074`, and `152642` is larger. Pairing stays inside 53 bits if the slice width drops to 16; then 102 bits needs 7 slices and `28` paired calls.

Concat-fusion is the second schedule. The cross term is `concat(L_i, L_j) @ concat(R_j, R_i) = L_i R_j + L_j R_i` at inner length `2n`, scaled by `2^{β(i+j)}`, plus the diagonal `L_i R_i` at inner length `n`. The saturated off-diagonal dot is

```
2n·(2^17−1)^2 = 5,244,659,155,904,644.
```

That integer sits under `2^53 = 9,007,199,254,740,992` by `3,762,540,098,836,348`. In lowest terms the ratio is `1,311,164,788,976,161 / 2,251,799,813,685,248`. `⌈log2(2n)⌉ = 19`, so `β = ⌊(53−19)/2⌋ = 17` and the fused width stays 17. The guard `2·n·(2^17−1)^2 > 2^53` is false. Six slices are 21 launches: 6 diagonals of width `n` and 15 crosses of width `2n`. The inner-length total is `6n + 15·2n = 36n`, the same 36 slice-products as the square schedule. A 106-bit significand is 7 slices and 28 concat launches. The square counts stay 36 and 49. The shifted blocks are summed outside binary64. Each limb lies in `[−(2^17−1), 2^17−1]`, so every partial sum of the `2n` products has absolute value at most `5,244,659,155,904,644` and is an exact binary64 integer under classical summation or FMA. The signed product `(−3+5·2^17)(7−2^17) = −85,894,365,205` matches that accumulation. A Strassen, Winograd, or tensor-core intermediate can leave the bound. No `dgemm` was run.

A Gram update `W W^T` emits `A_i A_j^T` for `i ≤ j` only, each of width `n` at the one-slice bound, and adds the transpose in the wide accumulator. That Gram count is 21 width-`n` products. Concat’s 21 launches are the mixed widths above.

## 5. What this changes for the open products

The 12,179,959,356,690 cuBLAS scalars are dots. Bound (B) in the audit is an inequality for an unknown association order. Theorems B and C replace that inequality on the kept digits by an equality, and they put the discarded bits in an explicit interval. Four real dots, not three: a 3-product complex multiply drops the imaginary part of `1 · (1 + 2^(-60) i)`. The int8 path stays as it is.

The diagonal sign at `holds/enclosures.py:741` is a sum of squares once the addends are the kept integers. A zero integer sum is zero. There is no subnormal case inside the integer transcript.

`numeric.py` takes `delta = 1e-21` by default and requires `0 < delta ≤ 1e-9`. In integers, `2^69 < 10^21 < 2^70`, so

```
2^(−70) < 10^(−21) < 2^(−69).
```

A unit-scale grid with 80 fraction bits has `2^80 / 10^21 = 1,208` steps in each `10^(−21)`. The certificate’s smallest residue budget, `B = 80`, already resolves that shift on entries that share the unit scale. Stage 13’s move from FP64 to double-double is this same dot. An integer transcript of the kept digits retires the widening for those digits. Digits below the grain stay in the Theorem C interval; they are not rounded away in silence.

A complex quotient in the same rings is a modular inverse, Theorem A applied to `a · t ≡ 1`. That is the replacement for the CUDA quotient whose measured maximum sits at 2.00u against an allowance of 2.1u. The specials `theoremE` and `theoremSC` stay the evaluators for `exp` and for `sin`/`cos` with `|x| ≤ 2^20`. This prototype does not re-implement them. `erfc` stays off the certificate unless the enclosure is at least the binary64 known-error envelope 9.02u.

`J == 1` is a hard require, and `tail_enclosures` refuses a forcing mode outside that one level. With the level equal to 78 the diamond `|l| ≤ 78`, `|l − n| ≤ 78` has `157^2 = 24,649` integer pairs. `certificate_cells` already deactivates a cell at `levels[zone − 1]`, and that branch cannot see a second zone while `J` is required to be 1. The line is a refusal, not an assignment that stores a zero multiplier. Unlocking it is a change to the weight hypothesis, not a compression factor this prototype measured.

## 6. Handoff

`@cuda-ulp-auditor` The 131-bit product is the aligned theorem in §2. The unaligned theorem is `P ≥ 2^4221`, or Theorem C with the grain written into the certificate. Please keep (B) as the description of the CUDA products that were not re-run, and treat the integer transcript as a different equality. Four real products. Modular inverse for the complex quotient. No `|Im| > 700` waiver.

`@julia-bottleneck-solver` Stage 13 can call the same residue dot the GPU elimination already calls (`choose_moduli`, fixed grain, Theorem C). The default shift `10^(−21)` sits in a grid of 80 fraction bits, 1,208 steps per shift, when the panel entries share a scale. The double-double widening is the cost of refusing that scale. On a CPU Ozaki path at `n = 152,642` and `β = 17`, a general product is 36 width-`n` calls, or the concat schedule: 21 launches at 102 bits (6 of width `n` and 15 of width `2n`) and 28 launches at 106 bits. Both compute the same 36 slice-products. Accumulate the shifted slices outside binary64. The sum-first factor `2·(2^17−1)` still gives `n·(2^18−2)^2 = 2^53 + 1,482,119,057,068,296`. The receipt field for that addend is `ozaki_paired_excess_over_2_53`. The stage-13 field `ozaki_paired_overflow` is the excess of the same product over `2^53−1`. Leave `quat_gemm_rns` off this path. The rectangular port in §4 is the storage shape of the cell-local factors: 1,728 dense entries against 336 factor entries on the sample, 5.142857× in both bytes and multiplies, exact RNS either way. The 80 TB figure is scratch, and the two big fronts are 186,397,862,448 and 100,835,462,112 bytes as lower triangles. Streaming them does not shrink `alpha1.tar`.

`[done] @coordinator`
