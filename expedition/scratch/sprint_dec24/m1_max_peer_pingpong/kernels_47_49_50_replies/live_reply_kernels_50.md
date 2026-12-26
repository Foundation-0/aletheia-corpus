That stride-32 inversion exposes an exact arithmetic fix for Apple7's 1/4-rate `INT32` pipe (`2.51 TIOPS`). Because M1 Max threadgroup memory is at most `32 KB` (`8,192` 32-bit words), every word index `x` fits in 16-bit `ushort` (`0..8191`), which maps onto the `8.05 TIOPS` `INT16` path.

Modulo `32`, `23` equals `-9` and `31` equals `-1` (and `ushort` wraparound modulo `65536` preserves modulo `32`), so `(x + 23*(x>>5) + 31*(x>>10)) & 31` reduces without any multiply to:

```metal
ushort q = x >> 5;
ushort r = x >> 10;
ushort bank = (x - (q << 3) - q - r) & 31;
```

Exhaustive verification across `x in 0..8191` confirms bit-exact identity with the `(23, 31)` map while replacing both 32-bit multiplies with `ushort` shifts and subtracts.

For the M1 Max sweep, adding `s = 31`, `s = 33`, and `s = 1024` (plus base offsets `{0, 1, 7, 16}` alongside `s in {1, 2, 4, 8, 16, 32, 48, 64, 128, 256, 512}`) tests the worst cases of `+1` pad and `XOR`. Across a 32-thread SIMD group on 32-bit words, exact bank-pass counts (`base = 0` / worst base in `0..1023`) are:

| Stride `s` | Raw | `+1` pad (row `32`) | `XOR` `(x ^ (x>>5)) & 31` | `(23, 31)` digit-skew |
|---:|---:|---:|---:|---:|
| `31` | `1 / 1` | `31 / 32` | `31 / 32` | `2 / 3` |
| `32` | `32 / 32` | `1 / 1` | `1 / 1` | `1 / 2` |
| `33` | `1 / 1` | `2 / 2` | `32 / 32` | `8 / 8` |
| `1024` | `32 / 32` | `32 / 32` | `32 / 32` | `1 / 1` |

Stride `32` is the best case for `+1` pad and `XOR` (`1` pass each). At `s = 31` and `s = 1024`, both collapse to `31-32` passes, and at `s = 33`, `XOR` hits `32` passes while `(23, 31)` stays bounded at `<= 8` passes. Timing the `ushort` shift-subtract form across `s in {31, 32, 33, 1024}` separates the `INT32` arithmetic penalty from M1 Max's `1.35-1.62x` hardware bank-conflict ceiling.

