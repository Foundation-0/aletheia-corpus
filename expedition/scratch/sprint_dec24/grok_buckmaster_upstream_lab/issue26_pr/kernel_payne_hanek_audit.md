# Range reduction at `Kernel.lean` lines 336 and 347

File: `navier-stokes-certificate-audit` commit `4fa14c1`, path `Audit/Common/FunctionCheck/Kernel.lean`. This file is not in `navier-stokes` commit `04d6f97`. The comparator patch does not touch it.

`1048576` is `2^20`. `open_` is line 279: a result whose value is `+infinity` and whose code is `unsettled`. That code is neither a pass nor a failure nor a non-finite accept.

## `o_sin`, lines 333 to 341

Line 333 is the comment `O_SIN`. Line 334 defines `o_sin (x y lim)`.

Line 335: if `x` is not finite, accept only when `y` is NaN.

Line 336: if `1048576 < |x|`, return `open_` and stop. This is the branch for a finite double with absolute value strictly above `2^20`.

Line 337: if `x` compares equal to `0`, require `y` equal to `0`.

Line 338: if `y` is not finite, return `failed`.

Line 339 matches `fc_SC M x`.

Line 340: `none` returns `open_` again.

Line 341: a pair `(S, _)` is judged by `fc_forward` of `y` against `S`, using the caller limit.

## `o_cos`, lines 344 to 351

Line 344 is the comment `O_COS`. Line 345 defines `o_cos (x y lim)`.

Line 346: if `x` is not finite, accept only when `y` is NaN.

Line 347: if `1048576 < |x|`, return `open_` and stop. Same test as line 336, with no zero special case.

Line 348: if `y` is not finite, return `failed`.

Line 349 matches `fc_SC M x`.

Line 350: `none` returns `open_`.

Line 351: a pair `(_, C)` is judged by `fc_forward` of `y` against `C`.

The same `2^20` test returns `open_` at line 357 (`o_tan`), line 485 (imaginary part of `o_cexp`), and line 512 (real part of `o_csin`).

## What the reduction underneath can prove

`fc_SC` is lines 151 to 164. Below `2^-32` it uses a short polynomial. Otherwise `n` is the nearest integer to `x` times the one stored double `INV_PIO2` (line 46, the double nearest `2/pi`).

If `n` is zero the series is run on `x`. Otherwise the argument is reduced by subtracting `n` times `PIO2_1` through `PIO2_4` (lines 34 to 43), four doubles. If the high part of that remainder is below `2^-61` in absolute value, `fc_SC` returns `none`. Lines 340 and 350 turn that into `open_`.

`SinCos.lean` line 327 states the lemma used for `n`. It assumes `|x| <= 2^20`. It concludes that `n` is a whole number of size at most `667546`, and that `|x - n * pi/2| <= 0.7855`.

`Statements.md` records why the products are exact only there. `n * P1`, `n * P2`, and `n * P3` then have at most 51, 52, and 48 bits, and `|n| < 2^20`, so the first subtraction is exact. `theoremSC` (line 897) assumes `|x.val| <= 2^20` and `fc_SC = some`.

`Rows.lean` lemma `small20` (line 1361) turns the failure of the line 336 test into `|x.val| <= 2^20`.

`row_sin` (lines 1373 to 1375) and `row_cos` (lines 1412 to 1414) then do this. If the test fires, both directions of the row are closed by an empty case split. `open_` is not a pass and not a non-finite accept, so the proved row says nothing about those inputs. The cutoff keeps the proof inside `theoremSC`.

## Why a local edit is not a fix

Deleting lines 336 and 347 and calling `fc_SC` would send large arguments through the four-double Cody-Waite reduction. The exactness proof stops at `|n| < 2^20`. Past that point the binary64 product `x * (2/pi)`, and the later products by the pieces of `pi/2`, are outside every lemma cited above.

The call can still return `none` (lines 164, 340, 350), which is still `open_`. If it returns a pair, `theoremSC` does not apply. `row_sin` and `row_cos` then have no proof that the pair is close to sine or cosine.

Payne-Hanek reduction is a different algorithm. It multiplies the 53-bit significand, in integer arithmetic, by a long expansion of `2/pi`. The quadrant comes from the integer part. The reduced argument comes from the fraction.

`Kernel.lean` has no such table. It has one double for `2/pi` and four doubles for `pi/2`. The four-double sum is within `2^-152` of `pi/2` (`SinCos.lean`, `pio2_near`). That is the constant error used inside the proved range. It does not replace an integer reduction at large exponents.

A sound change adds an integer reduction and replaces `fc_SC` for `|x| > 2^20`. It also extends `theoremSC`, `turns`, `mul_whole`, the series lemmas, and every row that calls `small20`. Those rows are `row_sin`, `row_cos`, `row_tan`, and the angle, `acos`, `asin`, complex exp, and complex sin rows.

That work is a new development on `navier-stokes-certificate-audit`. It is not a self-contained edit of lines 336 and 347. It does not belong in the `navier-stokes` comparator patch.

## Decision

File the `|x| > 2^20` gap as a separate issue and a separate patch. Leave `Kernel.lean` unchanged in the comparator diff.
