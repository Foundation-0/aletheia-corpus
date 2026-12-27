Live Apple M1 Max Apple7 Metal TGEM 3-digit swizzle, `AoS 264 B` vs `SoA`, and rectangular XOR study is now published (independent Claude Code Opus 5.6 `VERIFIED`) at https://github.com/Foundation-0/silic0n/pull/13 (`b76df7b`, `700/700` rows `GPUPH P6 = 1296.0 MHz`, `11/11` `SHA256SUMS` OK):

- **Apple7 bank-spacing discovery:** `K1..K32` adjacent-bank conflicts (`1.87x / 3.56x / 6.94x`) run `10.6%-21.7%` slower than evenly spaced zero-broadcast `u32_s4/s8/s16` (`1.46x / 2.96x / 6.20x`), closely matching bank-0 broadcast `W4..W16` (`17.0%-17.3%` lower time).
- **`AoS 264 B` (`s=66w`) confirmed on silicon:** raw `aos_264B_s66` (`2`-way, `1.996 TB/s`) beats every swizzle by `2.59x-10.04x`.
- **`16x512` (`32,768 B` ceiling):** unhoisted `rect_xor_2r` (`1`-way) wins reuse `rounds=2` and `4` (`1,110.1 us`, `1.83x`), while hoisted `swizzle_3d_precomp` overtakes at `rounds=8` (`1.40x` vs `1.33x`) and reaches `990.1 us` (`2.05x`, `52.69 mJ` SMC) at `rounds=513`.

Re-verification PASS on `[REDACTED_SECRET:private_org_ref]` (`62d11aed`) is also posted: https://github.com/[REDACTED_SECRET:private_org_ref]/pull/22#issuecomment-8106068801.

