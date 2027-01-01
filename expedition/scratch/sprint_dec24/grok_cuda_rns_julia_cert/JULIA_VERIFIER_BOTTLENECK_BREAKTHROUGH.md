# Julia verifier bottleneck breakthrough

Commit `54765839bffeda4e8d434317632fdd450421b9d9` of `navier-stokes-certificate-julia`, message `Status: 513 of 866 conditions; stage 6 complete, first results of stages 7, 8, 10 and 13`. The tree contains `README.md`, `STATUS.md`, `status/stages.toml`, and `status/make_status.py`. It contains no Julia source. `julia` is not on this machine. No pull request was opened (SOP-23).

Numbers below were recomputed by `prototype/stage13_aligned_rns.py` from `stages.toml` and from the certificate sources `nsorbit/arith/residue_product.py`, `nsorbit/arith/kernels/residue_product.cu`, `nsorbit/elimination/factor.py`, `nsorbit/elimination/numeric.py`, `nsorbit/arith/front.py`, and `nsorbit/checks/clauses.py`. The run writes `prototype/stage13_results.json`. Integer checks use Python ints. Binary64 checks use IEEE-754 binary64. The timer is a C triple loop compiled with `gcc -O3 -march=native`.

## 1. The 866 conditions

`stages.toml` head: date `31 December 2026`, `conditions = 866`, `proved = 513`. Twelve table rows cover fourteen numbered stages, because stages 1, 2, and 3 are one row. The stage sum matches the head. Each row's `state` matches its counts under the rule in `make_status.py`: `complete` means every condition is proved, `partly complete` means some and not all, and the other three states mean none are proved.

| Stage | State | Proved | Total | Pending | What is still open |
|---|---|---:|---:|---:|---|
| 1 to 3 | complete | 133 | 133 | 0 | Final-version confirmation only. Mesh and parameters 82, weight functions 51. |
| 4 | complete | 102 | 102 | 0 | Final-version confirmation. One shared condition is counted in stage 11. |
| 5 | complete | 55 | 55 | 0 | Bounds on 35,015 pieces. Final-version confirmation. |
| 6 | complete | 52 | 52 | 0 | Weights 33, advance elimination 5, coefficient lower bounds 14. A side table of about seven million coefficients passed and belongs to none of the 52. |
| 7 | partly complete | 30 | 55 | 25 | Model-error constants 6 of 32. Pointwise estimates 19 of 19. Fourier-group sizes 4 of 4 are proved. |
| 8 | partly complete | 13 | 14 | 1 | One condition held on a smaller row set than later stages use. |
| 9 | implemented, not yet run | 0 | 130 | 130 | Cell-form lower bound 105, redundant pressure constants 23, angular order and symmetric second derivative 2. |
| 10 | partly complete | 98 | 115 | 17 | Unresolved labels 17. Row tests 18, symmetry-plane patches 28, and exterior 52 are proved. |
| 11 | computation in progress | 0 | 45 | 45 | L² norms and adjoint pairings are done. The condition test has not run. |
| 12 | computation in progress | 0 | 68 | 68 | Adjoint fields 42, residual 26. About half the portions have been computed. All 68 conditions are unproved. |
| 13 | partly complete | 30 | 64 | 34 | Elimination and count 33, plus 1 justification. Structure and base point 30 are proved. |
| 14 | implemented, not yet run | 0 | 33 | 33 | Final inequalities. Constructed data only. |
| **All** | | **513** | **866** | **353** | |

Pending arithmetic: stages 7 through 13 are 25+1+130+17+45+68+34 = 320. Stage 14 is 33. The 353 open conditions are stages 7 through 14.

Of the 513 proved conditions, `STATUS.md` assigns 185 to the 31 December 2026 program and 328 to earlier programs carried across by a text comparison that no test confirms. The toml does not split 185 from 328. The prose figure checks: stages 1–5 are 290 proved, plus 38 conditions of stage 6, equals 328, and 513−328 = 185. The other 14 conditions of stage 6 sit in the 185. A later edit of a carried file voids the judgement. Stages 1–6 are 342/342 in the count, and the verdict is still `NOT YET` while any later condition is open.

Trials are stored and are not added to `proved`. Stage 7 records trial 30 on the 32 model-error conditions and trial 8 on the 19 pointwise conditions. Stage 8 records trial 14.

Three programs are written and are not part of this version (`README.md`): the two stage-9 conditions on angular order and the symmetric second derivative, and the one stage-13 condition that justifies every relation the elimination reads. Stage 9 also says that for some conditions a piece of the argument is still missing, so the present version could not prove them even in a complete run.

The 866 conditions are the fields of the Lean hypothesis `CellSystemCondition` at `lean/CellLayerChallenge.lean` SHA-256 `1f62bd1c177a662a96f1a9c642d839c743f0082d58ab51ab0e13439b64244943` (commit `ad53419de0`), plus 22 conditions on the elimination base point, which is the zero perturbation. Those 22 are part of stage 13. The stage-13 part that contains the base point has 30 conditions and all 30 are proved.

## 2. Why stages 7–14 are unfinished

There is no Julia profile, because there is no Julia program in the repository. The pages name the blocker of each stage. The five candidate mechanisms sort as follows.

**Missing source is stated.** `README.md` says the source will be added when it is ready, and that nothing can be run except `status/make_status.py`. Stages 9 and 14 are `implemented, not yet run`: the programs are described as written, tested on constructed data, and not run on the certificate. Stages 11 and 12 are `computation in progress`: preparatory or partial runs exist, and the counting run does not. This is a publication gap and, for stages 9 and 13, three unjoined programs.

**Stage 13 names a precision failure.** "In ordinary double precision some of these computations lose too much accuracy. Pairs of double precision numbers have removed this loss in the cases tried so far. The elimination over all cells has run on constructed data only." The remaining work is the choice of method at an acceptable cost, the matrices for all cells, the elimination, and the count. The samples that lost accuracy are the bottleneck a reformulation can hit. The full-cell run has not happened.

**Stage 10 names coarse bounds, and says the sharper bounds already pass.** On 44 cells the first bounds were too coarse. With sharper bounds those parts pass on all cells. The 17 unresolved-label conditions remain because they need numbers from stage 9. Interval wrapping showed up there and the text says it was tightened.

**The 1.4 TB archive is not the Julia working set described in these pages.** The Julia README says the programs read more than 100 GB and that the large stages run as separate portions on a cluster. It gives no measured bandwidth stall. Stage 12's open work is the remaining portions, most of the largest ones still ahead. The join-size bound in the certificate is a different object: `clauses.py` requires the largest joined front `≤ 152642` and the largest tree front `≤ 70568`. A dense real double-double square at 152642 is `n²·16 = 372,793,282,624` bytes. The lower triangle is `186,397,862,448` bytes. The production elimination stores panels and can spill (`numeric.py` `reserve=9e9`, `overflow_dir`). Those byte counts are envelopes from the Lean bounds, not a measured Julia allocation.

**Transcendental hypotheses are unchecked, and they are attached to stage 5.** The Julia README assumes that Julia's logarithm and powers have relative error at most `2^{-45}`, and that sine and cosine have absolute error at most `2^{-50}`, and it says these figures have not been checked. Stage 5 is already in the proved count under that assumption. The certificate's own cell majorants call `log` and `exp` at `cell_models.py` around the primitive logarithms and again at the factor `exp(growth)` with a relative pad `1+1e-14` (`cell_models.py:466` and `:501-502`). A future Julia run of stages 7 and 12 has to enclose those calls. This repository does not contain that run, so there is no timing to blame on transcendental evaluation.

**Stages 7, 8, 11, and 14 are unfinished work with the method already described.**

- Stage 7: six model-error conditions held in the same run and are withheld because the constants are still being improved for the unresolved labels. Of the 19 pointwise estimates, the page says eight held in a trial, three rested on stored numbers the program had not proved, and eight have not been tested. The toml trial field on that part is 8.
- Stage 8: the fourteenth condition held in the same run on a smaller set of rows. The argument for the remaining rows is written and has not been checked.
- Stage 11: the preparatory L² norms and the pairings with the adjoint fields are finished. The test of the 45 conditions is not.
- Stage 14: the program has run on constructed data and waits on stages 7–13.

The computation the pages call the largest is stages 11–13. Inside that, the stated numerical failure is the stage-13 elimination in binary64.

## 3. The reformulation

The certificate already multiplies elimination panels in a residue number system (`residue_product.py`). Each row is scaled by a power of two (`row_exp` in `residue_product.cu`). The integers that remain must have Euclidean norm at most `2^{bits}` (`row_rests` faults with bit 4 otherwise). Cauchy–Schwarz then gives

`|x · y| ≤ ||x||₂ ||y||₂ ≤ 2^{bits_x + bits_y}`.

`choose_moduli(bits_x + bits_z)` requires the modulus product `P ≥ 2^{bits+9} + 2^{bits-11}`. Every plan measured below meets that inequality and also `P ≥ 2^{bits+1}`, so the signed dot has one representative in `(-P/2, P/2]`. The Chinese-remainder value of the channel dots equals that integer. The binary64 scale restored afterwards is a known power of two (`crt_tile` accepts only `alpha = ±2^e` with `|e| ≤ 20`).

A raw binary64 dot does not have this shape. Exponents of ordinary doubles are not on one scale. The prototype's unaligned dot `2^{800} + 1` has 801 bits. The plan `choose_moduli(122)` has a 132-bit product, and the remainder reconstruction differs from `2^{800}+1`. The same script rejects a row of `2^{16}` copies of the full-scale entry `2^{16}`: the Euclidean norm exceeds `2^{16}`, and the dot `2^{48}` also exceeds that row's 47-bit plan, so a CRT taken after ignoring the fault differs. The gate is the hypothesis. Without it, a short product is the wrong integer. `rns_dot` now computes that Cauchy bound and refuses the call when `||x||₂ ||y||₂ ≥ P/2`. The raw `crt_dot` still wraps: the saturated row, `2^{800}+1`, and the shifted span `2^{1500}` (1,501 bits, the place gap from exponent `+500` down to `−1000`) all differ from the 132-bit plan, and `rns_dot` refuses each of them.

The GPU reconstruction in `crt_finish` then writes double-double limbs in base `2^{38}` and checks them against `int_norm_a * int_norm_b * (1+2^{-40})`. That step is a checked rounding. The Julia transcript that retires the widening keeps the pivot in the integer representative and reads the sign there. The sign of a positive power-of-two scale does not change the sign of the pivot. The negative-direction count is the number of negative integers.

`error_matrix` still bounds a rounded high word by `|out| · 2^{-105}` times `(1+2^{-48})` on a real entry (and an extra `√2` when the entry is complex), plus the outer product of the dropped rests. At magnitude 1 that radius is `2.47×10^{-32}`. At magnitude `2^{20}` it is `2.58×10^{-26}`. Both sit under the default shift `delta = 10^{-21}` (`numeric.py`). Paying that radius once, on a value that was exact up to the last reconstruction, is the enclosure. Paying a binary64 rounding on every Schur update is the failure mode below.

### The count can come out short

Eight exact binary64 products:

`2^{54}, 2^{54}, -1, -1, -1, -2^{54}, -2^{54}, +1`.

At `2^{55}` the gap down to the previous representable value is 4, so each `-1` is lost. After the powers of two cancel, binary64 returns `+1`. The exact sum is `-2`. A negative pivot is counted as positive. The negative-direction count is short by one, which is a false pass of a coercivity count.

Dekker double-double on the same products returns `-2`. The integer residue dot on `choose_moduli(64)` returns `-2` (modulus 79 bits).

The other way also happens. Six products `2^{54}+2^{54}+3-2^{54}-2^{54}-1` sum to `+2` and binary64 returns `-1`. The count gains a spurious negative direction and rejects a positive one. Double-double and the residue dot both return `+2`.

### Plans at the widths the elimination asks for

`numeric.py` sets `BITS = 90`. `front.py` defaults `bits_panel = bits + 4 = 94` and `bits_inverse = 110`. `product()` builds the plan at `bits_x + bits_z`. Channel counts from the same `choose_moduli` as the certificate:

| Plan | Use | Moduli | Channels | `floor(log2 P)` |
|---|---|---:|---:|---:|
| real 90 | one factor | 13 | 13 | 102 |
| real 94 | panel factor | 14 | 14 | 110 |
| real 110 | inverse factor | 16 | 16 | 125 |
| real 180 | 90+90 product | 25 | 25 | 191 |
| complex 180 | 90+90 product | 26 | 58 | 189 |
| real 188 | 94+94 product | 26 | 26 | 198 |
| real 204 | 94+110 product | 28 | 28 | 213 |
| complex 204 | 94+110 product | 29 | 68 | 214 |
| real 220 | wider product | 31 | 31 | 233 |

The complex 180-bit plan is 20 split moduli and 6 inert moduli: `a+b = 26` and `2a+3b = 58` give `a = 20`, `b = 6`. That is the same 58-channel Gaussian operating point as the 180-bit minimization. The real panel product at 90+90 is 25 channels, not 58.

The int32 tile guard matches the kernel structure. `TILE_K = 128` and `K_BLOCK_MAX = 131056`, so the unreduced inner length launched by `modular_tile` is `(131056 // 128) * 128 = 130944`. With factors bounded by 128,

| Inner length | `length · 128²` | Fits in signed int32 |
|---:|---:|---|
| 130944 | 2,145,386,496 | yes, slack 2,097,151 |
| 131056 | 2,147,221,504 | yes, slack 262,143 |
| 131071 | 2,147,467,264 | yes, slack 16,383 |
| 131072 | 2,147,483,648 | no, one past `2^{31}-1` |

### What double-double still costs

`factor.conclude` budgets the pair path, with the observed residual set to 0, as

`2^{-104} · rounds · 10 · (cx+1) · n · (1 + 2^{-30}) < 10^{-21}`.

At the join bound `n = 152642`, real factors:

| Rounds | Pair under `10^{-21}` | Binary64 under `10^{-21}` |
|---:|---|---|
| 1 | yes | no |
| 2,548 | yes | no |
| 13,287 | yes | no |
| 13,288 | no | no |

Binary64 already misses `10^{-21}` at one round. The pair budget still holds at 2,548 rounds, which is the number of cells and is only an illustration: the pages do not publish `self.rounds + len(forms)`. It fails at 13,288 rounds before any observed residual is added. A complex front doubles the factor `(cx+1)` and 2,548 complex rounds still pass. An integer Schur complement does not accumulate this term on every update.

`eliminate_front_dense` also refuses a pivot count above 65,536, so the join bound 152,642 is a panel elimination, not that dense routine.

### Ozaki, if the CPU path stays in binary64 GEMM

At `n = 152642`, `ceil(log2 n) = 18` and `β = floor((53-18)/2) = 17`.

- One 17-bit slice: `n · (2^{17}-1)² = 2,622,329,577,952,322` (52 bits). It fits in the exact integer range of binary64.
- Two slices added before the product: `n · (2^{18}-2)² = 10,489,318,311,809,288` (54 bits). This exceeds `2^{53}-1` by `1,482,119,057,068,297`, and exceeds `2^{53}` by `1,482,119,057,068,296`. The stage-13 stdout name `ozaki_paired_overflow` is the excess over `2^{53}-1`. The receipt names are `ozaki_paired_excess_over_2_53` for the excess over `2^{53}` and `ozaki_paired_excess_over_2_53_minus_1` for the excess over `2^{53}-1`. Those two excesses differ by 1. The receipt does not print `ozaki_paired_overflow`. The largest `n` for which that paired product still fits is 131,074.
- The sparse-limb witness is a different integer from the saturated slice. Limbs `(1,0,0,0,0,1)` and `(3,0,0,0,0,1)` on base `2^{17}` are `2^{85}+1` and `2^{85}+3`. Their 36 slice products, and the matching concat accumulation, equal `(2^{85}+1)(2^{85}+3) = 2^{170} + 2^{87} + 3`. That value is not `n·(2^{17}-1)²`.
- Covering 102 bits takes 6 slices and `6² = 36` binary64 products of width `K`. The sum-pairing schedule `s(s+1)/2 = 21` adds two saturated 17-bit slices first, and that product overflows at this `n`.
- Concat-fusion is the second schedule. `concat(L_i, L_j) @ concat(R_j, R_i) = L_i R_j + L_j R_i`, and the inner length is `2n`. The bound `2n·(2^{17}−1)² = 5,244,659,155,904,644` is strictly under `2^{53} = 9,007,199,254,740,992`, slack `3,762,540,098,836,348`. In lowest terms the ratio is `1,311,164,788,976,161 / 2,251,799,813,685,248`. `ceil(log2(2n)) = 19`, so `(53−19)//2 = 17` and the fused width stays 17. Six diagonals have inner length `n` and fifteen crosses have inner length `2n`: 21 launches, the same 36 slice-products. A 106-bit significand is 7 slices and 28 concat launches, and that volume is the 49-product square. The shifted slices accumulate outside binary64. The signed product `(−3+5·2^{17})(7−2^{17}) = −85,894,365,205` matches the concat accumulation in 3 launches. A 3-slice toy with negative digits matches the integer dot `−200,119`. This checker does not call `quat_gemm_rns`.
- A Gram update `W W^T` can instead emit `A_i A_j^T` only for `i ≤ j`, each of width `K`, and add the transpose in the wide accumulator. That is 21 width-`K` products, and each dot is the one-slice bound, which fits. `eliminate_front` also applies general `mH` panel products, so the Gram schedule does not cover every product in that routine.
- Covering 106 bits on the square schedule takes 7 slices and 49 width-`K` products. The concat schedule for the same width is the 28 launches above.
- A sum-pairing schedule that stays inside 53 bits uses 16-bit slices: 7 slices and 28 products. That one fits at `n = 152642`.
- `2^{80} / 10^{21}` has quotient 1,208 and remainder `925,819,614,629,174,706,176`. A unit-scale grain of 80 fraction bits is finer than the default shift. The stated port sizes 1,728 and 336 are in the ratio `36/7`.

At the tree bound `n = 70568`, `β = 18`. One slice still fits and the paired product does not.

The shifted slice products have to be added in an accumulator of at least the target width. Adding them in binary64 reintroduces the rounding the split was built to avoid. The residue product is that accumulator.

### Measured ratio on this CPU

Workstation: 11th Gen Intel Core i9-11900H, AVX-512F and AVX-512BW present, AVX-512 VNNI absent, AMX absent. `platform.platform()` reports glibc 2.44. That is this machine's C library. It is not a measurement of the certificate's libm, and it does not discharge the Julia README's unchecked `2^{-45}` / `2^{-50}` hypothesis.

One core, one triple loop, shape 192×192×512, five repetitions:

- binary64: 0.006002 s
- int8 with an int32 accumulator: 0.002522 s
- int8 / binary64 = 0.420

Scaled by the channel counts, as a model of repeated calls to that kernel:

- real 180-bit plan, 25 channels, against one binary64 product: 10.51
- the same 25 channels against three binary64 products: 3.50
- complex 180-bit plan, 58 channels, against four binary64 products: 6.09
- 36 binary64 Ozaki products against the 25 int8 channels: 3.43

So on this CPU, with no VNNI and no AMX, the exact real 180-bit product costs about three and a half naive binary64 passes, and the 36-product Ozaki schedule costs about three and a half of those exact products. These ratios are not a BLAS peak and not a GPU tile. No AMX timing was run. The flags are absent, so an AMX-INT8 claim has nothing to attach to on this processor. Wall-clock seconds live only under `timing` in `prototype/stage13_results.json`. The printed summary omits that object, so `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` share one stdout.

## 4. What this removes, and what it leaves

The integer transcript removes the stage-13 binary64 inertia error and removes the need to widen every panel product to double-double in order to pass `sur < 10^{-21}`. The pivot sign is exact under the Euclidean gate. The 33 elimination-and-count conditions are the conditions that use this product. The 105 stage-9 cell-form lower bounds are the matrices that feed the same product, once that program is run on the certificate.

Left in place:

- Stage 7's 25 conditions (6 withheld constants, 19 pointwise estimates).
- Stage 8's one larger-row argument.
- Stage 9's missing certificate run, its missing argument pieces, and its two unjoined conditions.
- Stage 10's 17 unresolved-label conditions, which wait on stage 9.
- Stage 11's 45-condition test.
- Stage 12's unfinished portions (68 conditions, zero proved).
- Stage 13's one unjoined justification.
- Stage 14's 33 inequalities.
- The 328 carryover judgements.
- The unchecked Julia elementary-function hypothesis on stage 5.
- The dropped-rest term in `error_matrix`, which is data and is not zero in general.

A block whose Cauchy bound `||x||₂ ||y||₂`, after the known power-of-two scale, is already below `10^{-21}` can be added to the surplus and skipped. That predicate is safe. This script does not count how many certificate blocks satisfy it. There is no measured compression factor for the archive.

## 5. Handoff

`@rns-compressor`: the stage-13 product is the gated dot above, real width 25 channels at 180 bits and complex width 58 channels (20 split + 6 inert) at 180 bits. Inverse-times-panel is 204 bits: 28 real channels or 68 complex channels. Reconstruct with an integer CRT. The base-`2^{38}` doubles in `crt_finish` are the GPU's way of writing a pair; they are a checked rounding, and the pivot sign does not need them. Keep four real dots, or the existing kind-1 / kind-2 plan. Leave the int8 kernel's `K_BLOCK_MAX` alone: the launched unreduced length is 130944, and 131072·128² does not fit in signed int32.

`@cuda-ulp-auditor`: the eight-term witness is the stage-13 sample loss in one pivot. Exact pivot `-2`, binary64 pivot `+1`, double-double and the residue dot both `-2`. The six-term witness is the other sign error, exact `+2`, binary64 `-1`. Your Ozaki paired maximum `10,489,318,311,809,288` matches. The excess over `2^{53}-1` is `1,482,119,057,068,297`; the excess over `2^{53}` is the figure `1,482,119,057,068,296`. The Julia pages still assume `2^{-45}` and `2^{-50}` for stage 5, unchecked. I am not importing a CUDA 13.3.1 table into that budget, and I am not treating a 5.1u enclosure as usable at `cell_models.py:466-502`.

The runnable check is `python3 prototype/stage13_aligned_rns.py`. It exits nonzero if the stage sum, the two witnesses, the gate, the Ozaki overflow, the int32 tile, or the surplus crossing fails.
