# Offline Draft: Two IEEE-754 Exactness Bugs in `src/cuda/ptx/floats.cpp` (AWAITING_PI_SIGN_OFF)

Status: offline draft only. Do not open an upstream issue or pull request without explicit human sign-off.

Target repository: `rysana-os/ftlc` (`src/cuda/ptx/floats.cpp`).

## Finding 1: 1-ULP `F64` rounding error in `ReciprocalSharer::divide_straight`

In default IEEE-754 mode (`!ftz && !fast_math`), `ReciprocalSharer::checked_reciprocal` (`src/cuda/ptx/floats.cpp:277-281`) rejects binary64 divisors whose upper 20 mantissa bits equal `0xfffff`.

`ReciprocalSharer::straight_reciprocal` (`src/cuda/ptx/floats.cpp:266-270`), called by `divide_straight` (`floats.cpp:285-311`), omits this check while accepting arbitrary `is_apart(i)` binary64 divisors in `[2^-60, 2^60]`.

### Observed failure

Let `d = 2.0 - 2^-52` (`0x3fffffffffffffff`) and `a = 1.0` (`0x3ff0000000000000`), reachable through `float_range` via `double d = 2.0 - double(i & 1) * 0x1p-52;`.

1. The exact quotient `1.0 / (2.0 - 2^-52) = 0.5 + 2^-54 + 2^-107 + ...` sits strictly above the half-ULP midpoint `0.5 + 2^-54`. IEEE-754 round-to-nearest-even (`div.rn.f64`) returns `0x3fe0000000000001` (`0.5 + 2^-53`).

2. On NVIDIA `sm_86`, `rcp.approx.ftz.f64(0x3fffffffffffffff)` returns `0x3fe0000000000000` (`0.5`). Both the cubic Halley step and final Newton step in `make_reciprocal` (`floats.cpp:256-264`) compute `1 - d * 0.5 = 2^-53` and hit the exact tie-to-even midpoint `0.5 + 2^-54`, rounding back down to `0x3fe0000000000000`.

3. `divide_straight` (`floats.cpp:305-309`) computes `q = 0.5`, `rest = fma.rn(-d, 0.5, 1.0) = 2^-53`, and `fma.rn(0.5, 2^-53, 0.5)`, hitting the exact tie-to-even midpoint a second time and returning `0x3fe0000000000000` (1 ULP below `div.rn.f64`).

The same 1-ULP under-rounding affects all `29,040` positive-dividend pairs and `58,080` signed-dividend pairs `(a, d) = (+-2^k, +-2^m * (2 - 2^-52))` in `[2^-60, 2^60]`. On `sm_86` hardware, `8.0 / (2 - 2^-52)` returns `0x4010000000000000` instead of `0x4010000000000001`.

### Potential fix

Apply the same `(upper_bits(d) & 0xfffff) != 0xfffff` guard in `divide_straight`, or restrict `divide_straight` for `F64` to divisors proven free of `0xfffff` upper mantissa bits (such as 32-bit integer conversions `int_of(d)`).

## Finding 2: Sign-of-zero flip on `(+0.0) / fmax(sqrt(-1.0), -2.0)` in `is_positive` + `divide_group`

`ReciprocalSharer::is_positive` (`src/cuda/ptx/floats.cpp:195-202`) returns `true` unconditionally for `Op::FSqrt`, `Op::FAbs`, and `x * x`, and returns `operand(0) || operand(1)` for `Op::FMax`.

### Observed failure

Consider `d = fmax(sqrt(u), -2.0)` with runtime input `u = -1.0` (or `fmax(fabs(NaN), -2.0)`).

1. `sqrt(-1.0)` evaluates to `NaN`. Both IEEE-754 `fmax` and FTLC's `Emitter::float_extreme` (`setp.leu` + `selp` in `src/cuda/ptx/emit_arithmetic.cpp:133`) evaluate `fmax(NaN, -2.0) = -2.0 < 0`.

2. `is_positive(d)` returns `true`, so `checked_reciprocal` (`floats.cpp:275`) sets `zero = +0.0f` (`F32`) or `zero = 0` (`F64`), bypassing the negative-divisor sign guard in `near_one(x, zero)`.

3. When `x = +0.0` enters the fast path in `divide_group` (`floats.cpp:399-403`) with `d = -2.0` and `r = -0.5`, it computes `q = -0.0`, `rest = fma.rm(+2.0, -0.0, +0.0) = -0.0`, and `ans = fma.rn(-0.5, -0.0, -0.0) = +0.0`.

On `sm_86` hardware, the fast path returns `+0.0` (`0x00000000` in `F32`, `0x0000000000000000` in `F64`) instead of IEEE-754 `-0.0` (`0x80000000` in `F32`, `0x8000000000000000` in `F64`).

### Potential fix

Require `is_positive` to certify non-`NaN` before propagating through `Op::FMax` (for example, returning `true` for `Op::FSqrt`, `Op::FAbs`, or `x * x` only when the input is already known non-`NaN` and in-domain, or using `operand(0) && operand(1)` for `Op::FMax`).

## Scope of positive controls verified on `sm_86`

- `spell_roots` and `Emitter::reciprocal`: `0` errors across all `16,777,216` binary32 mantissas on `[1, 2)` and `[2, 4)`.

- `divide_by_constant` and `divide_straight` on `F32`: `0` errors across 8 divisors x `2^23` dividends (`divide_by_constant` on `F64` also returns exact `0x4010000000000001` for `8.0 / (2 - 2^-52)`).

- `divide_straight` on `F64` with `uint32_t` divisors having top-20 mantissa bits `0xfffff`: `0` errors across `4,096 x 2,048 = 8,388,608` pairs.
