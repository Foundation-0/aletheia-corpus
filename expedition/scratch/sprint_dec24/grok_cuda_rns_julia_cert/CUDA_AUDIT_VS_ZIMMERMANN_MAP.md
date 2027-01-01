# CUDA audit vs Zimmermann (`glibc244.pdf`) — operator map

Primary sources, read for this note:

- `navier-stokes-certificate-audit/CUDA.md` (certified run: 8× NVIDIA H200, CUDA 13.0.1, PyTorch 2.9.1+cu130, Python 3.13.5, NumPy 2.5.5, FLINT 3.6.0 / python-flint 0.9.0, Triton 3.5.1, glibc 2.39).
- `ASSUMPTIONS.md`, `LIMITS.md`, `Audit/Common/Assumptions.md` §3 and §5, `Audit/Common/CheckedProduct.lean`, `Audit/Common/HandModulus.lean`, `Audit/Common/FunctionCheck/Statements.md`, `checks/cublas/README.md`, `Audit/arith/residue_product.md`.
- Paul Zimmermann, *Accuracy of Mathematical Functions in Single, Double, Double Extended, and Quadruple Precision* (`papers/glibc244.pdf`, 29 pages, pdfTeX 2026-08-24). CUDA column is **CUDA 13.3.1 on an NVIDIA T4** (Turing), hosted on an AMD EPYC 9754. ROCm 7.2.4 is a neighbour column and is not the certificate.

`u = 2^{-53}`. `η = 2^{-1074}` (`etaMin` in the Lean model). A “double” is binary64.

## 0. Two different error units

Buckmaster’s published allowances and the H200 measurements are **relative** errors in units of `u`:

```
r_u = |ŷ − y| / (|y| · u)
```

`CUDA.md` says the recorded “largest error” is this quotient (for `log`, `|δ| / |y|` with `δ = e^y / x − 1`). `Hand.ulp_of_rounded` then converts NVIDIA’s ulp-from-correctly-rounded table into the same unit.

Zimmermann’s `e` is an **ulp of the mathematical value**, definition from the paper (his [27]): for `2^{e−1} ≤ |z| < 2^e` and precision `p`, `ulp(z) = 2^{e−p}`. For binary64, `p = 53`, so

```
r_u = e_ulp · 2^e / |z|  ∈  (e_ulp,  2 · e_ulp]
```

The comparison column `≤ 2 × e_ulp` below is the **safe envelope** of a reported ulp figure: the relative error implied by that ulp error is at most twice the ulp count, and equals that only at the bottom of a binade. It is not a second measurement.

Table status, from the paper’s own words:

- **Table 1, univariate, binary32:** exhaustive. The entry is the true maximum, printed with 3 decimals **rounded up**. `1.94` means the max is in `(1.93, 1.94]`.
- **Table 1, bivariate** (`atan2`, `hypot`, `pow`) and **all of Table 3 (binary64):** largest error **found** by a search. Not a proved maximum. The same rounding-up rule applies. A blank cell means the function is absent from that library.

Column identity was taken from word bounding boxes (`pdftotext -bbox-layout`), not from a whitespace-aligned dump. On the Table 1 page the CUDA word sits at x ≈ 519 and its numbers at x ∈ [510, 545). On the Table 3 page CUDA sits at x ≈ 504 and its numbers at x ∈ [495, 530). The neighbour at higher x is ROCm. A plain `pdftotext -layout` shifts blank cells left; the famous misread `CUDA hypot = 1.21`, `CUDA cosh = 0.563` is that neighbour (ROCm binary64 hypot 1.21, cosh 0.563). Coordinate read gives CUDA binary64 **hypot = 1.89**, **cosh = 1.40**.

The certificate’s bounds are binary64. Table 1 is exhaustive and is the float32 libdevice, which this program does not use for a bound. It is recorded so a float kernel cannot inherit the double budget.

## 1. How a special-function bound is actually obtained

Three layers. Only the third is a statement about the certified arrays. None of the three is a theorem about libdevice.

### 1.1 NVIDIA’s table, converted, and not trusted

`Assumptions.md` §3 (table opened 29 Dec 2026, CUDA guide “Standard Functions”). NVIDIA counts ulps from the **correctly rounded** value and says the table is from tests. `Hand.ulp_of_rounded` (`Audit/Common/HandModulus.lean`): if the returned value is within `c` ulps of `RN(x)` and `x` is normal, then

```
|r − x| ≤ (2c + 1) · u · x
```

| NVIDIA class | functions | `c` | exact-value bound | figure the pages use |
|---|---|---:|---|---|
| 1 ulp | `exp`, `log`, `log2`, `log1p`, `cosh` | 1 | `3u` | **3.1u** (`3u + 4u²` style pad; modulus uses `5u + 4u² ≤ 5.1u`) |
| 2 ulp | `sin`, `cos`, `tan`, `asin`, `acos`, `atan`, `atan2`, `sinh`, `pow`; `hypot` for a complex modulus | 2 | `5u` | **5.1u** |
| 3 ulp | `asinh` | 3 | `7u` | no page uses it |

Below `2^{-1022}` the unit is `η`, and the bound is `(c+1) η` (`ulp_of_rounded_small`). `log2` on the card is only the range monitor (`arith/range_monitor_torch.py:385`): absolute error `1 + 2^{-20}`, and `log2(+∞) = +∞`. That absolute allowance is unrelated to the 1 ulp class.

### 1.2 The reference that tests one value

`CUDA.md` (b) and `Audit/Common/FunctionCheck`. The checker does not call libdevice again. It uses `+ − * / sqrt fma`, each rounded once, on pairs of doubles (~106 bits).

| reference | statement | proved as |
|---|---|---|
| `exp` | `x = k ln 2 + r`, `|r| ≤ 0.35`, Taylor of `e^r − 1` degree 20. `\|1 + m − e^x 2^{-k}\| ≤ 2^{-96}` for `\|x\| ≤ 746` | `theoremE` |
| `sin`, `cos` | reduction by `π/2` to a rest ≤ 0.79. Relative error `≤ 2^{-68}` (and `≤ 2^{-100}` plus an absolute `2^{-130}`). **Arguments with `\|x\| > 2^{20}` are refused** | `theoremSC` |
| `log` | `δ = e^y / x − 1`, then `\|y − log x\| ≤ \|δ\|(1 + 2\|δ\|)` | `row_log` |
| `log1p` | same, with `1+x` kept as a pair | `row_log1p` |
| `pow` | a library guess for `log x` is **corrected** to relative `2^{-84}`; then `exp`. A non-finite guess, or one beyond ~`10^9`, is not accepted | `row_pow` |
| `hypot`, modulus | `y² − (a²+b²)` over `2(a²+b²)` | `row_modulus` |
| `tan` | `(y cos x − sin x) / sin x` | `row_tan` |
| `atan2`, `acos`, `asin`, angle | sine of the difference, from `sin y`, `cos y` and the point | `row_angle`, `row_acos`, `row_asin` |
| complex `exp`, `sin`/`cos`, `sqrt`, product, quotient, reciprocal | the real formulas | `row_cexp`, `row_csin`, `row_csqrt`, `row_cmul`, `row_cdiv` |

An accepted value with limit `k u` (`k ≥ 1`) has relative error `≤ k u`. The script demands the quotient sit below `k u` by **one part in 1024**, which pays for the reference. Eighteen row theorems, joined in `FunctionCheck/All.lean`. Not in the proof: that the Lean model matches the C kernel (established by reading), IEEE-754 of the basic operations and `-fmad=false` on that kernel, one `pow` exceptional case handled by rejection, and the claim that the waived values at `holds/covers.py:211` are unused (one step is Lean: `param_map.cos_sin_unused`).

Near 0 the test allows a fixed loss where the page does: `3 · 2^{-1074}` for a modulus below `2^{-1022}` (`16 · 2^{-1074}` at one line; **none** in `holds/covers.py`), `2^{-1074}` in each part of a complex product, half of that in each part of a complex quotient by a real.

### 1.3 What the certified run showed

Nine stages, 222 work units, the eight in which a PyTorch/CUDA special value enters a bound, plus `ranges`. **23,130,175,184,996** values at bound-entering lines. Every finite value was inside its line’s allowance. Recomputed arrays matched the stored run bit for bit. 1,043,436 entries were redone in Arb on the CPU; card and Arb differed by at most `2.1 · 10^{-12} u`.

| stage | units | values at bound lines | outside allowance | non-finite, accepted with no comparison |
|---|---:|---:|---:|---:|
| `bounds_second_model` | 11/11 | 2,505,462,596,058 | 0 | 0 |
| `holds` | 6/6 | 2,730,357,359,538 | 0 | 0 |
| `cell_models` | 91/91 | 1,387,108,818,553 | 0 | 1,479,624 |
| `defect_projected` | 8/8 | 148,212,343,518 | 0 | 0 |
| `norms` | 16/16 | 1,793,297,648,838 | 0 | 0 |
| `defect` | 72/72 | 634,074,662,320 | 0 | 0 |
| `ranges` | 1/1 | 0 | 0 | 0 |
| `adjoint` | 16/16 | 13,916,692,704,267 | 0 | 0 |
| `second_model` | 1/1 | 14,969,051,904 | 0 | 0 |
| all | 222/222 | 23,130,175,184,996 | 0 | 1,479,624 |

`second_model` is only moduli at `orbit/suprema.py:107` (largest error 2.2u; about 900,000u allowed). `ranges` and 24 of the 72 `defect` units call no such function; the test there is the bit match.

Largest observed `r_u` over those nine stages, rounded up, against the **strictest** line allowance (`CUDA.md`):

| function | values | max `r_u` | strictest allowance `r_u` |
|---|---:|---:|---:|
| `exp` | 275,033,339,324 | 1.27 | 3.1 |
| `log` | 1,676,535,456 | 1.05 | 3.1 |
| `log1p` | 262,706,511 | 2.17 | 4 |
| `cosh` | 865,656,136 | 1.99 | 4 |
| `sin` | 190,411,559 | 1.96 | 5.1 |
| `cos` | 449,065,675,353 | 1.97 | 5.1 |
| `tan` | 90,776 | 2.28 | 8 |
| `asin` | 656,508,232 | 2.99 | 5.1 |
| `acos` | 224,437,631,897 | 2.39 | 5.1 |
| `pow` | 1,083,551,175 | 2.00 | 5.1 |
| `hypot` | 90,776 | 1.43 | 8 |
| complex modulus | 10,175,583,054,843 | 2.23 | 5.1 |
| complex angle | 1,074,804,040 | 2.59 | 16 |
| complex `exp` | 19,731,784,403 | 1.51 | 16 |
| complex `sin` (error / `cosh b`) | 865,656,136 | 3.28 | `9 + 20 \|value\|/cosh b` at one line, 16 at the other (5.1 if `b = 0`) |
| complex `cos` | 865,656,136 | 3.24 | same |
| complex `sqrt` | 1,969,524,696 | 3.31 | 16 |
| complex product | 11,943,817,658,700 | 2.00 | 3 (1.01 if one factor is real; that max is **not** recorded separately) |
| complex quotient | 27,770,139,909 | 2.00 | **2.1** |
| complex reciprocal | 5,223,001,336 | 1.98 | 16 (8 if the argument is real) |

A random/edge trial of the script, before the run, on 94,372,713 arguments (not a bound): `log` 1.01, `exp` 1.23, `log1p` **2.55**, `sin` 1.93, `tan` 2.34, `asin` **3.07**, `pow` 1.99, `hypot` 2.05. The `log1p` and `asin` trials already beat the certificate’s own maxima.

### 1.4 The waiver at `holds/covers.py:211`

`Disc.cos_sin`. A non-finite complex sine or cosine is accepted **with no comparison** when `|Im(argument)| > 700`. Count: **739,812 cosine and 739,812 sine**. Of each: 40,100 truly overflow a double, 699,616 have an argument outside the reference, **96 have a true value inside the double range and should have been finite**. The page’s reason they do no harm: the values are formed for every piece and used only for polar pieces, where `|Im| < 5.5`, and the waiver starts at 700; a non-finite value would be the centre of a non-finite disc, which asserts nothing. That “callers use them only for polar pieces” was read in the program, not proved as a general CUDA fact. Another 6,867,119 non-finites were accepted by the ordinary rule (non-finite argument, pole, or true overflow): 6,854,878 in `cell_models`, 12,011 in `holds`, 230 in `defect_projected`.

Not tested, and claimed exact from PyTorch’s source: complex products by a factor in `{0, 1/2, 1, 2, i}` in `cell_suprema` (`cells/suprema.py:242, 279`) and `leaves` (`cells/columns.py:344`, `cells/cell_form.py:1078`). Inside the program’s own `.cu` files, `acos` and `cos` (`sampled_bound.cu`) and `rsqrt` (`front_kernels.cuh`) only make proposals.

## 2. How a GEMM bound is obtained

cuBLAS publishes no error bound and no algorithm. The proofs do not assume an algorithm. They assume statement **(B)** on each real number `C` of a product (`CUDA.md` (c), `CheckedProduct.lean`).

Let the entry be the sum of `J` real products `x_k y_k`, `Σ` their exact sum, `S` the sum of the moduli. For complex factors, `J` is **twice** the inner dimension (four real products, split as two real dots of length `2K`). Then, for finite `C` with finite factors,

```
|C − Σ| ≤ (J + 1/20) · u · S + A
C = 0  if  S = 0
```

`A = J · η / 2` on lines where the check’s `RULES` allow a subnormal loss, else `0`. Lean’s `Checked` weakens the loss to `(1+u)^J · J · η / 2` so a tree of rounded products (NumPy, examples) satisfies the same predicate. Also:

- `C = −∞` only if some product is negative by the signs of its factors;
- a non-finite `C` requires a non-finite factor or `S ≥ (1 − 2^{-28}) · 2^{1022}`;
- `J ≤ 2^{24}` or the check is not settled;
- empty product (`J = 0`) is skipped by the check; PyTorch’s empty sum is 0.

**Why `J + 1/20`.** A sum of `J` rounded products in any order obeys Higham’s `γ_J = J u / (1 − J u)`, i.e. a multiplier `J / (1 − J u) = J + J²u/(1−Ju)`. At the check’s limit `J = 2^{24}`, `J u = 2^{-29}` and the extra term is about `0.031`. The allowance extra is `0.05`. The bound is a little slack against classical dot-product rounding and is **not** slack against a Strassen-style or mixed-radix algorithm. FMA (one rounding instead of two) makes the classical error smaller; it does not break (B). Directed-rounding kernels are compiled `-fmad=false` and refuse an `NVCC_*` environment variable. PyTorch and cuBLAS may still contract inside a closed call; the audit says its own error counts hold with or without that merging, because (B) is an entrywise statement, not a statement of the written order.

**Three-product complex multiply is excluded from (B).** cuBLAS documents `gemm3m`. For `a = 1`, `b = 1 + 2^{-60} i`, the imaginary part comes out 0. The audit records the weaker bounds, proved by hand and again in Lean (`Hand.c1`, `Hand.c2`, `Hand.c3`, `n ≤ 2^{50}`), with `γ_m = (1+u)^m − 1` and `E = Σ |a_j| |b_j|`:

- **(C1)** three real products, any of the 12 sign patterns: `|X′−X| ≤ √10 · γ_m · E`, each part `≤ 3 γ_m E`, with `m = n+4` for three whole products and `m = 3n+2` in any order.
- **(C2)** one factor real but stored complex: `|X′−X| ≤ 3 γ_m E`, `m = n′+2` or `2n′+1`.
- **(C3)** both factors real but stored complex: real part is the usual sum; imaginary part is 0 or a difference of two copies, so `≤ 2 γ_{2n} E`.
- Subnormal addendum: `3n · 2^{-1075} · (1+γ_m)` per part (Lean uses `3n · 2^{-1074}`).

`holds/enclosures` and `bounds_second_model_suprema` assume **(B) and four real products**. `defect/projected` and `bounds/bernstein` have room for three. Four further patterns that insert factors `1/2` and `2` are **left out**: they would need `1164u` where `holds/enclosures` allows `828u`, and (4.1) of `second_model_suprema` would fail. PyTorch 2.9.1 calls plain `gemm`, not `gemm3m` (`aten/src/ATen/cuda/CUDABlas.cpp:606, 1058, 2415, 2522`). The program does not ask for pedantic compute types.

**Where (B) is a hypothesis of a bound.** Only three stages:

| stage | lines that are products | role |
|---|---|---|
| `bounds_second_model` | 6 | bound |
| `cell_models` | 10, of which `models/cell_models.py:362` is only a proposal | bound, except that one line |
| `holds` | 9, including `holds/enclosures.py:741` (matrix times its adjoint) | bound; diagonal must be `≥ 0` |

Five further stages do not call cuBLAS for these products; they use the program’s own FMA kernel (`driver/stages.py:70-75`). Its contract (`batched_product`): for inner length `K`, `|z − Σ| ≤ K u / (1 − K u) · S + 2 K η`. Triton int8×int32 products are exact while no partial sum leaves int32: at most `1023 · 128 = 130,944` terms of modulus `≤ 2^{14}`, so every partial sum is `≤ 2,145,386,496 < 2^{31}` (`Assumptions.md` §8 L13). Solvers (`cholesky`, `solve_triangular`, `eigh`) and cuBLAS outside those three stages are **proposals**; the program encloses them afterwards.

**Diagonal sign at line 741.** On the diagonal every `x_k y_k` is a square, so `Σ = S` and `(B)` gives `C ≥ (1 − (J+1/20)u) S ≥ 0`, except when the subnormal term `~ J · 2^{-1075}` can flip the sign. The GPU replay tests the sign directly. Units `X_0`, `X_1`, `X_2` ran with that test (5,081, 4,827, 4,940 calls). Other units ran with an earlier script that did not contain it. The Arb replay does **not** settle this sign when `S` is that small.

### 2.1 The two checks, and what they do not say

Certified run, products not stored. Both checks recompute the three stages and require a bit match of everything those stages store.

1. GPU replay (`checks/cublas/`, script SHA-256 of the code body `cb0b0f98741f575edb365b9c772e25d18b2791195cfc8cba24fcc36382ba16da`). Reference is Dekker/Knuth for `J ≤ 32` and the program’s own FMA kernel in pieces for `J > 32`. All **108** units passed. Independent of cuBLAS. Not independent of the card, nor, for long sums, of the program’s own kernel.
2. CPU Arb replay (`checks/cublas_arb/`, Arblib 1.7.0, Julia 1.12.6, 30–31 Dec 2026, ~1,080 processor-hours, 128 bits then 4400 bits). All 108 units passed. **12,179,959,356,690** real numbers (a complex entry counts as two), **1,636,127** products, 0 failed, 0 undecided, 0 accepted for being non-finite.

| stage | units | products | real numbers |
|---|---:|---:|---:|
| `bounds_second_model` | 11 | 442,225 | 8,507,446,086,618 |
| `holds` | 6 | 790,561 | 2,471,333,260,560 |
| `cell_models` | 91 | 403,341 | 1,201,180,009,512 |
| all | 108 | 1,636,127 | 12,179,959,356,690 |

`CUDA.md` (d) lists what this does **not** show. These are the holes an exact-RNS bypass has to close, not footnotes:

- Nothing about cuBLAS on another matrix, another size, another card, or another library version.
- The original products were not kept. Bit-identical stored arrays do not identify intermediate products.
- Factors are exported on the card. **Places where every product vanishes are omitted**, and the CPU checker cannot see a wrongful omission.
- The line-741 sign for `S ≲ J · 2^{-1075}` is GPU-replay only.
- `models/cell_models.py:362` is reported, not required.
- Both checks share the script that reruns the stages.
- Arb and FLINT are assumed, including any double-precision matrix routine FLINT may call when the integers are small enough to add exactly.
- P4 (no Strassen-like method) has **no document**. A four-shape trial on H200 and a 121-product trial on a T4, same PyTorch and CUDA versions, found four real products and no bad entry. The full-run check does not rest on those trials. If P4 is false on another run, the bounds of the three stages and everything downstream fall.

Tensor cores do not implement binary64 `gemm`. A TF32 or FP16 tensor-core path would blow past `(J+1/20) u` immediately; the 12.18×10^12 passes say **this** double run did not take that path. The vulnerability across architectures is a change of **algorithm** (split accumulation that is still a dot product is already allowed; `gemm3m`, Ozaki, Strassen, or a mixed-precision accumulator is not).

## 3. Full CUDA 13.3.1 columns

`e` rounded up to 3 decimals. `≤ 2e` is the relative-`u` envelope of §0. “exh.” = exhaustive (Table 1 univariate). “known” = search (Table 1 bivariate, all of Table 3).

### 3.1 Binary32, Table 1, CUDA 13.3.1

| function | `e` ulp | `≤ 2e` in `u` | status |
|---|---:|---:|---|
| acos | 1.34 | 2.68 | exh. |
| acosh | 2.10 | 4.20 | exh. |
| asin | 1.36 | 2.72 | exh. |
| asinh | 1.74 | 3.48 | exh. |
| atan | 1.21 | 2.42 | exh. |
| atanh | 3.16 | 6.32 | exh. |
| cbrt | 0.99 | 1.98 | exh. |
| cos | 1.52 | 3.04 | exh. |
| cosh | 2.34 | 4.68 | exh. |
| erf | 1.02 | 2.04 | exh. |
| erfc | 4.49 | 8.98 | exh. |
| exp | 1.94 | 3.88 | exh. |
| exp10 | 2.07 | 4.14 | exh. |
| exp2 | 2.39 | 4.78 | exh. |
| expm1 | 1.36 | 2.72 | exh. |
| j0 | 3.78×10^10 | — | exh., unusable |
| j1 | 7.48×10^9 | — | exh., unusable |
| lgamma | 1.35×10^7 | — | exh., unusable |
| log | 0.865 | 1.73 | exh. |
| log10 | 2.09 | 4.18 | exh. |
| log1p | 0.887 | 1.774 | exh. |
| log2 | 0.919 | 1.838 | exh. |
| sin | 1.50 | 3.00 | exh. |
| sinh | 2.94 | 5.88 | exh. |
| sqrt | 0.500 | 1.00 | exh., IEEE correctly rounded |
| tan | 3.10 | 6.20 | exh. |
| tanh | 1.82 | 3.64 | exh. |
| tgamma | 4.34 | 8.68 | exh. |
| y0 | 2.36×10^10 | — | exh., unusable |
| y1 | 4.96×10^10 | — | exh., unusable |
| cospi | 0.966 | 1.932 | exh. |
| sinpi | 0.967 | 1.934 | exh. |
| rsqrt | 1.52 | 3.04 | exh. |
| atan2 | 1.86 | 3.72 | known |
| hypot | 1.03 | 2.06 | known |
| pow | 2.60 | 5.20 | known |

Absent from CUDA binary32 in this table: `acospi`, `asinpi`, `atanpi`, `exp10m1`, `exp2m1`, `log10p1`, `log2p1`, `tanpi`, `atan2pi`, `compoundn`, `pown`, `rootn`.

### 3.2 Binary64, Table 3, CUDA 13.3.1

| function | `e` ulp | `≤ 2e` in `u` | status |
|---|---:|---:|---|
| acos | 1.53 | 3.06 | known |
| acosh | 2.52 | 5.04 | known |
| asin | 1.99 | 3.98 | known |
| asinh | 2.29 | 4.58 | known |
| atan | 1.77 | 3.54 | known |
| atanh | 2.50 | 5.00 | known |
| cbrt | 0.501 | 1.002 | known |
| cos | 1.52 | 3.04 | known |
| cosh | 1.40 | 2.80 | known |
| erf | 1.50 | 3.00 | known |
| erfc | 4.51 | 9.02 | known |
| exp | 0.928 | 1.856 | known |
| exp10 | 1.11 | 2.22 | known |
| exp2 | 0.948 | 1.896 | known |
| expm1 | 1.18 | 2.36 | known |
| j0 | 3.08×10^20 | — | known, unusable |
| j1 | 1.73×10^21 | — | known, unusable |
| lgamma | 5.11×10^15 | — | known, unusable |
| log | 0.564 | 1.128 | known |
| log10 | 1.43 | 2.86 | known |
| log1p | 1.50 | 3.00 | known |
| log2 | 1.31 | 2.62 | known |
| sin | 1.52 | 3.04 | known |
| sinh | 1.51 | 3.02 | known |
| sqrt | 0.500 | 1.00 | known, consistent with IEEE |
| tan | 2.09 | 4.18 | known |
| tanh | 1.48 | 2.96 | known |
| tgamma | 10.1 | 20.2 | known |
| y0 | 1.18×10^21 | — | known, unusable |
| y1 | 1.17×10^21 | — | known, unusable |
| cospi | 1.52 | 3.04 | known |
| sinpi | 1.52 | 3.04 | known |
| rsqrt | 0.510 | 1.02 | known |
| atan2 | 1.77 | 3.54 | known |
| hypot | 1.89 | 3.78 | known |
| pow | 1.84 | 3.68 | known |

Worst-case **inputs** for the CUDA binary64 column are Table 11 (hex), not repeated here except where the audit’s reference domain matters:

- `exp`: `−0x1.625f1b359729ep+9`
- `log`: `0x1.69e7aa6da2df5p−1`
- `log1p`: `−0x1.ffffffbaefe27p−2`
- `sin`: `−0x1.1c49ad613ff3bp+19` (about `2^{19}`, inside `|x| ≤ 2^{20}`)
- `cos`: `0x1.25133ca3904dfp+20` which is **greater than `2^{20}`**. `theoremSC` refuses it. The audit’s proved sine/cosine reference does not cover Zimmermann’s worst known binary64 cosine.
- `pow`: `x = 0x1.6b2d4fdb85ba1p−1`, `y = −0x1.f0d1d713b0262p+10`
- `hypot`: `−0x1.41fcfeeb2e246p+420`, `−0x1.8d4d41eacdeccp+420`
- `erfc`: `0x1.8659a03b35abcp−7`

Binary32 `pow` worst pair (Table 2): `0x1.6794b6p+0`, `0x1.f9f1bap+7`.

## 4. Bound against measurement, function by function

Verdicts use the binary64 envelope, because the certificate is binary64. “Slack” means the allowance sits strictly above `2 × e_ulp` with margin, on a **known** error, on a **different** CUDA version and a **different** architecture. It is not a portable proof. Table 3 can only grow.

| function | NVIDIA class the audit cites | strictest page allowance | H200 max `r_u` on the run | b64 `e` | b64 envelope `2e` | b32 `e` (do not mix in) | verdict on the double allowance |
|---|---|---:|---:|---:|---:|---:|---|
| `exp` | 1 ulp → 3.1u | 3.1 | 1.27 | 0.928 known | 1.856 | 1.94 exh. → 3.88u | **SLACK** vs known b64 (3.1/1.856 ≈ 1.67). Observed 1.27 is under the envelope. Float32 exhaustive envelope **3.88u exceeds 3.1u**. |
| `log` | 1 ulp → 3.1u | 3.1 (page budget at `cell_models.py:466-502` spends 847,720u of 900,719u; N11 says **5u is already too much** near the top of the double range) | 1.05 | 0.564 known | 1.128 | 0.865 exh. | **SLACK** as a libdevice allowance (3.1/1.128 ≈ 2.75). Observed 1.05 is close to the known envelope 1.128. The **page’s own margin is tight** (94% of 900,719u used). |
| `log1p` | grouped with 3.1u in the standing sentence; N11 and `CUDA.md` allow **4u** at the strictest line (`cell_models.py:284`) | 4 | 2.17 (script trial 2.55) | 1.50 known | 3.00 | 0.887 exh. | **NEAR-TIGHT** if anyone uses the 3.1u sentence: 3.1 − 3.00 = 0.1u, and only if the worst result sits at a binade floor. The page’s 4u is moderate slack. Binary64 is worse than binary32 here. |
| `cosh` | 1 ulp → 3.1u standing; strictest line **4u** | 4 | 1.99 | 1.40 known | 2.80 | 2.34 exh. → 4.68u | **NEAR-TIGHT** on the 3.1u sentence (margin 0.3u over 2.80). Page 4u is slack. Float32 envelope 4.68u exceeds both. |
| `sin` | 2 ulp → 5.1u | 5.1 | 1.96 | 1.52 known | 3.04 | 1.50 exh. | **SLACK** (5.1/3.04 ≈ 1.68). Worst known input is inside `|x| ≤ 2^{20}`. |
| `cos` | 2 ulp → 5.1u | 5.1 | 1.97 | 1.52 known | 3.04 | 1.52 exh. | **SLACK** on the number. **Domain hole:** worst known input is `> 2^{20}`, outside `theoremSC`. 449×10^9 certificate values still peaked at 1.97u. |
| `tan` | 2 ulp → 5.1u standing; strictest line **8**; `defect/projected.py:387-389` allows 1% | 8 | 2.28 | 2.09 known | 4.18 | 3.10 exh. → 6.20u | Page 8 covers the b64 envelope and the b32 exhaustive envelope. The standing **5.1u does not cover binary32 tan** (6.20u). |
| `asin` | 2 ulp → 5.1u; `holds/enclosures.py:468` needs ≤ 5u (10^{-13} would do there) | 5.1 | 2.99 (trial 3.07) | 1.99 known | 3.98 | 1.36 exh. | Moderate slack (5.1/3.98 ≈ 1.28). Closest inverse to its allowance on the run. |
| `acos` | 2 ulp; `second_model_suprema.py:211` | 5.1 | 2.39 | 1.53 known | 3.06 | 1.34 exh. | **SLACK**. |
| `pow` | 2 ulp → 5.1u. One-sided weaker form for `x ** y` with `y > 0`: result `≥ (1−6u) x^y − 2^{-1000}` (`adjoint` `l3_bound`, power 1/3) | 5.1 | 2.00 | 1.84 known | 3.68 | 2.60 known → 5.20u | **SLACK** vs known b64 (5.1/3.68 ≈ 1.39). Search is incomplete, so the true b64 max may exceed 1.84. Binary32 known envelope **5.20u already exceeds 5.1u**. |
| `hypot` | 2 ulp → 5u, pages 5.1u for a modulus and **8** for this line | 8 (modulus 5.1) | 1.43 (modulus 2.23) | 1.89 known | 3.78 | 1.03 known | **SLACK**. 5.1u still covers 3.78. |
| `atan2` | 2 ulp → 5.1u; angle line allows 16 | 16 (class 5.1) | angle 2.59 | 1.77 known | 3.54 | 1.86 known | **SLACK**. |
| `log2` | monitor: absolute `1 + 2^{-20}` | absolute | 1,707,602 values, absolute test | 1.31 known | 2.62 | 0.919 exh. | **SLACK** by construction. Do not read the absolute allowance as 1.31 ulp. |
| `exp2` | not on a bound path | — | — | 0.948 known | 1.896 | 2.39 exh. → 4.78u | **ABSENT**. A borrowed 3.1u budget fails binary32. |
| `erfc` | not on a bound path | — | — | 4.51 known | **9.02** | 4.49 exh. → 8.98u | **ABSENT, and the dangerous one.** 3.1u and 5.1u are both false for this function on both formats. |
| `sinh` | cited as 2 ulp → 5u; no H200 row | — | — | 1.51 known | 3.02 | 2.94 exh. → **5.88u** | Binary64 known fits 5.1u. Binary32 exhaustive does **not**. |
| `sqrt` | IEEE, one rounding, directed in the kernels (`__dmul_ru` style) | 0.5 ulp | — | 0.500 | 1.00 | 0.500 exh. | **TIGHT** to the standard. Not a libdevice hole. |
| `rsqrt` | proposals only | — | — | 0.510 known | 1.02 | 1.52 exh. | Not a bound. |
| complex quotient | derived, L1 quotes ≤ 6.5u measured, pages need 16u in general and **2.1u** at the strictest tested line | 2.1 | **2.00** | not in the paper | — | — | **TIGHT.** Five percent of headroom on 27.8×10^9 values. This is the line most likely to fail on another PyTorch or another card. |
| complex product | L1: ≤ 2.83u times the product of the moduli; pages 3u, and 1.01u if one factor is real | 3 (1.01 real) | 2.00 overall | not in the paper | — | — | Overall slack against 3. The real-factor sub-allowance is **unseparated**. Exact factors `{0, 1/2, 1, 2, i}` were not tested. |
| complex `sin`/`cos` at line 211 | `9u cosh b + 20u \|value\|` for a finite accepted value; **no bound** for a non-finite accepted value | see §1.4 | 3.28 and 3.24 over `cosh b` | composed | — | — | **VULNERABLE** as a waiver: 96+96 values should have been finite and were not compared. Safe only if the polar-piece reading stays true. |
| `j0`, `j1`, `y0`, `y1`, `lgamma` | unused | — | — | 10^{15}–10^{21} | — | 10^6–10^{10} | **Do not enclose.** |
| `tgamma` | unused | — | — | 10.1 | 20.2 | 4.34 | Off the path. 5.1u would be false. |

Processor-side libm is a **different** library (glibc 2.39, and NumPy’s SVML for some vector calls). `ASSUMPTIONS.md` gives it sin/cos/tan/inverses/pow ≤ 3u and log/log2/cosh ≤ 5u, measured, not guaranteed. Zimmermann’s GNU libc **2.44** column is not 2.39 and is not CUDA. Do not substitute one for the other. `math.hypot` is claimed < 1 ulp from Python’s own code and was not tested.

## 5. Portability: where a bound breaks

1. **Version and architecture.** Certified numbers are CUDA 13.0.1 on H200. Zimmermann is CUDA 13.3.1 on T4. libdevice is per toolkit and the PTX is per architecture. A pass on the certificate inputs (even 23×10^12 of them) says nothing about the worst-case inputs in Table 11, which the run is not claimed to have hit. `exp`’s observed 1.27u is allowed by the 1.856u envelope and does not locate that observation inside a binade, so it neither confirms nor beats 0.928 ulp.
2. **FMA contraction.** Own kernels: `-fmad=false`, rounding named in the op (`__dmul_ru`). Closed cuBLAS and libdevice: unknown, and allowed, because (B) and the ulp tables are about the returned value. A Julia port that contracts `a*b+c` under `@simd` / LLVM fast-math changes which dot product was computed. It does not automatically satisfy `Checked`.
3. **Tensor-core accumulation.** Not the binary64 algorithm. It becomes the algorithm if a port drops to TF32/FP16/BF16, or if a later cuBLAS selects a mixed-precision `gemm` for a type the audit called “plain double”. (B) is then the wrong model. Ozaki or a 3-product complex `gemm` is the same failure with a different constant: use (C1)–(C3), and remember the four uncounted `1/2`,`2` patterns.
4. **Subnormals.** Relative `u` is false below `2^{-1022}`. The GEMM loss term and the line-741 sign gap live there (`S ≲ J · 2^{-1075}`). The special-function fixed losses live there too (§1.2).
5. **`exp` / `pow` / `erfc`.** `exp` is the slack double case and a failing float32 case against 3.1u. `pow` is slack on known double data, already over 5.1u on known binary32 data, and the double search is incomplete; the reference also **rejects** a huge log guess rather than proving it. `erfc` is the function whose known error (4.51 ulp, envelope 9.02u, and 4.49 ulp exhaustive in binary32) is several times the audit’s 1 ulp and 2 ulp classes. It is safe only because no bound calls it.
6. **Argument domain of the sine reference.** `|x| > 2^{20}` is outside `theoremSC`. Large-argument radian reduction is exactly where libdevice historically spends its ulps. The worst known binary64 `cos` is in that region.
7. **Association and omission.** 12.18×10^12 checked scalars were not stored. Zero-product sites are omitted on export. Bit-matched stage outputs are not a transcript of the products.
8. **The tight composed operations.** Complex quotient 2.00u vs 2.1u. `log` page budget 847,720 / 900,719. Those two are where a “slightly looser libm” breaks a proof that the raw ulp table still satisfies.

## 6. Operator spec for an exact bypass

This is the contract `@rns-compressor` and `@julia-bottleneck-solver` can implement against. It replaces (B) and the libdevice table. It does not restate them as theorems.

### 6.1 Exact dot and complex product (replaces cuBLAS)

Two widths. They are not interchangeable.

**Aligned.** Write every factor as an integer significand `|m| ≤ 2^{53}−1` on one common power of two, subnormals included (`m · 2^{-1074}`). One product then has at most **106** significant bits. A sum of `J ≤ 2^{24}` such products satisfies `|S| ≤ 2^{24}(2^{53}−1)^2`. That bound is attained, and `2|S|_{max} = 2^{131} − 2^{79} + 2^{25} < 2^{131}`. A modulus `P ≥ 2^{131}` reconstructs `S` as the balanced representative. One 62-bit channel and one 84-bit channel are both narrower than `2|S|`.

**Unaligned.** Every finite binary64 is an integer multiple of `η = 2^{-1074}` and is strictly below `2^{1024}` in magnitude. A product is an integer multiple of `2^{-2148}`. The largest finite product, `(2^{53}−1)^2 · 2^{1942}`, has Kulisch integer `(2^{53}−1)^2 · 2^{4090}`, which is `2^{4196} − 2^{4144} + 2^{4090}` (4,196 bits, strictly below `2^{4196}`). The scale gap from the place `2^{1942}` down to `2^{-2148}` is **4,090**; that gap is not the accumulator width. A sum of `J ≤ 2^{24}` maximum products has magnitude `2^{4220} − 2^{4168} + 2^{4114} < 2^{4220}`, so the minimal power-of-two signed modulus is `P ≥ 2^{4221}`. The exact threshold is `2|S|_{max}+1`, which is smaller than `2^{4221}` by `2^{4169} − 2^{4115} − 1` and still 4,221 bits long. Shifting that integer into a 131-bit window identifies the maximum product with the maximum product plus one unit in the last place. `P ≥ 2^{131}` does not reconstruct an unaligned dot.

A fixed grain `G = 2^g` is the third exact statement: `Σ s_i = G·Σ q_i + Σ ρ_i` with `|Σ ρ_i| ≤ J(G−1)`. The kept digits are an error-0 residue dot. The discarded digits stay in that interval. Dropping them without the interval is not error 0.

- The certificate’s `choose_moduli(B)` (`11 ≤ B ≤ 248`, digits in base `2^{38}`, kinds 0/1/2) is the aligned tool. It demands `P ≥ 2^{B+9} + 2^{B−11}`. At `B = 80` the real plan is 12 moduli. `checks/moduli_plans.py` checked all 1,428 plans with 0 failures. Reconstruct in integer arithmetic. An FP64-limb CRT puts (B) back under the product.
- Exactness target: the integer dot equals `Σ` with **error 0**, so `C = 0` when `S = 0` is free, the line-741 diagonal is a sum of squares and is `≥ 0` with no subnormal exception, and omitted all-zero sites cannot change the sum.
- Complex entry: **four** real dots (`reLeft`/`reRight`/`imLeft`/`imRight` in `CheckedProduct.lean`). Do not emit a 3-product form. If a legacy library value must still be admitted, admit it only under (C1)–(C3), never under (B), and keep the four `1/2`,`2` patterns out.
- The Triton int8 path is already exact inside int32 (partial sum `< 2^{31}`). Leave it. Do not mix it with the 130-bit FP64 image.
- Stages whose bounds actually consume cuBLAS: `bounds_second_model`, `cell_models` (except the proposal at `models/cell_models.py:362`), `holds` (plus the sign at `enclosures.py:741`). Everywhere else a library product is a proposal and an exact residual enclosure already replaces it. Own FMA kernel contract to match or retire: `|z − Σ| ≤ K u/(1 − K u) · S + 2 K η`.

### 6.2 Special functions (replace libdevice, or enclose it)

Preferred: do not call CUDA `exp` / `log` / `sin` / `cos`. Evaluate the audit’s own references, which are already theorems about IEEE operations only:

- `exp`: `|1 + m − exp(x) 2^{-k}| ≤ 2^{-96}` for `|x| ≤ 746`, reduced remainder `|r| ≤ 0.35`, degree 20.
- `sin`/`cos`: relative `≤ 2^{-68}` for `|x| ≤ 2^{20}`. **Stop at `2^{20}`.** Past that, use an exact range reduction (integer multiple of `π/2` with a proved constant), not libdevice.
- `log`, `log1p`, `pow`, `hypot`, `tan`, `asin`, `acos`, `atan2`: the reductions in §1.2. `pow` must not trust an uncorrected log guess.

If a legacy CUDA 13.3.1 double value on a T4 must be enclosed, the **known**-error envelopes (not proved maxima) are the `2e` column of §3.2. Minimum allowances that cover those envelopes, and that match a page that is tighter than the standing 3.1/5.1 sentence:

| op | do not budget below | certificate page that is tighter than the standing class |
|---|---:|---|
| `exp` | 1.856u known; pages use 3.1u | `holds/enclosures.py:523` counts 3u (10^{-10} would do) |
| `log` | 1.128u known; pages use 3.1u, and **4u** at the narrow line | `cell_models.py:466-502`: 5u breaks the proof near `2^{1024}` |
| `log1p` | 3.00u known | `cell_models.py:284` allows 4u. The sentence “3.1u” has 0.1u of cover |
| `cosh` | 2.80u known | strictest line 4u; standing sentence 3.1u |
| `sin`, `cos` | 3.04u known, and only for `\|x\| ≤ 2^{20}` inside the reference | `piece_moments` (`defect/projected.py:685-748`) uses 5u; about 7u would still do |
| `tan` | 4.18u known (6.20u if the value is binary32) | strictest double line is 8 |
| `asin` | 3.98u known | `holds/enclosures.py:468` uses 5u |
| `acos` | 3.06u known | 5.1u |
| `pow` | 3.68u known, search incomplete (5.20u if binary32) | 5.1u; the one-sided `(1−6u)` form is a different predicate |
| `hypot` / modulus | 3.78u known | modulus line 5.1u |
| `atan2` | 3.54u known | angle line 16u |
| `erfc` | **9.02u** known, 8.98u exhaustive in binary32 | **not covered by 3.1u or 5.1u. Keep it off the certificate** |
| `exp2` | 1.896u known, 4.78u exhaustive in binary32 | not on the path |
| `log2` monitor | absolute `1 + 2^{-20}`, not 1.31 ulp | `range_monitor_torch.py:385` |
| complex quotient | no Zimmermann number; observed 2.00u against 2.1u | replace by a modular inverse. Do not replay PyTorch `cdiv` |
| line 211 `csin`/`ccos` | finite accepted: `9u cosh b + 20u \|value\|`. Non-finite accepted: **no bound** | evaluate polar angles only for `\|Im\| < 5.5`. Do not copy the `\|Im\| > 700` waiver. The 96+96 finite misses stay misses |

Subnormal enclosure, if the reference is not used: errors in units of `η = 2^{-1074}`, with the fixed losses of §1.2, not in units of `u`.

### 6.3 What the Julia CPU verifier should stop redoing

Stage 13’s FP64 → double-double switch is the same accumulation that (B) bounds and that the Arb replay spent ~1,080 CPU-hours rechecking. An integer dot with error 0, under one of the three widths in §6.1, removes both the double-double widening and the replay. Interval evaluation of `exp`/`log`/`sin` should call the §1.2 reference or Arb, not CUDA and not a Julia `libm` built with contraction. glibc 2.39 on the Xeon is the processor assumption (≤ 3u or ≤ 5u as in `ASSUMPTIONS.md`); it is not Table 3’s CUDA column and not Table 3’s GNU libc 2.44 column.

The 12.18×10^12 scalars do not need to be stored again if the integer transcript is the certificate. Until that transcript exists, those scalars remain unchecked as a reusable object: bit-match only, zero-product omission open, line-741 tiny-sign open.

## 7. Bottom line

On the certified H200 / CUDA 13.0.1 run, every finite special value at a bound line met its page allowance, and every checked cuBLAS scalar met (B). Those are facts about one computation. Set next to Zimmermann’s CUDA 13.3.1 tables:

- The numbers `exp = 1.94`, `exp2 = 2.39`, `erfc = 4.49`, `pow = 2.60` are **binary32 Table 1**. Quoting them as the double budget is the wrong table. In binary64 the known figures are `exp = 0.928`, `exp2 = 0.948`, `erfc = 4.51`, `pow = 1.84`.
- Converted to Buckmaster’s relative unit, the known double errors sit under the page allowances, with slack for `exp`, `log`, `sin`, `cos`, `acos`, `pow`, `hypot`, and with little room on the **standing** 3.1u sentence for `log1p` (envelope 3.00u) and `cosh` (envelope 2.80u).
- The allowances that are actually tight are not the NVIDIA class constants. They are the complex quotient (2.00u vs 2.1u), the `log` budget at `cell_models.py:466-502`, the `|x| ≤ 2^{20}` cutoff against the worst known `cos`, the 96+96 uncompared finite complex sines and cosines, and the unstored 12.18×10^12 GEMM scalars.
- `erfc` at 4.51 ulp (envelope 9.02u) falsifies any habit of writing “1 ulp or 2 ulp” for every CUDA special. It is simply not on this certificate’s bound path.
- An exact residue dot retires (B), the line-741 sign gap, and the double-double stage when the factors share a scale and `P ≥ 2^{131}`, or when the modulus meets the unaligned window `P ≥ 2^{4221}`, or when a stated grain carries the shifted-out bits in an interval. Four real products. One 62-bit channel and one 84-bit channel are too narrow for the aligned dot.
