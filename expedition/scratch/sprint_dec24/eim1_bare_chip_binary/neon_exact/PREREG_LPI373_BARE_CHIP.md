# Preregistration — `LPI-373` (dispatched as `LPI-350` in `#8553`): EIM-1 Bare-Chip Binary, Electrical-Pulse & Raw-Signal Framework

**Date (UTC):** `2026-12-26`  
**Canonical ID:** `LPI-373` (note: `LPI-350` is already assigned to `Why-peel Fiber-Unidentifiability Theorem` from `2026-12-25`; `LPI-373` preserves zero-collision lineage while cross-referencing `#8553`).  
**Scope:** Strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`), zero GPU, zero Lean builds, exact `int` / `Fraction` / Parseval-checked DFT arithmetic, `0` bare `assert`s, `3x R4` determinism (`-I -B`, `-I -O -B`, `-I -B -W error`).

## Hypothesis & Falsifiable Kill Gates

Test whether four EIM-1 bare-chip binary/electrical mechanisms (`1 = electrical pulse`, `0 = 0 V`) yield any strictly superior coding, clocking, bank-swizzle, credit-pulse, or async-timing framework compared to standard EE/VLSI baselines:

1. **Track (A) — Dot/Burst Grammar (`R_B`, `g_n`, Vow `12641/14336`, Lear `[64, 27, 8]`) vs EE/VLSI Line Codes (`NRZ`, `(d,k)`-RLL, `Manchester`, `8b/10b`, `Bus-Invert BI-8`, `8-PPM`, `[8,7,2]` Parity, `[8,4,4]` SECDED):**
   - Measure exact rate (`bits/slot`), switching energy (`bits/transition`), max run length (`k_max`), and 1-bit error detection probability.
   - **Kill Gate A:** Reject any claim that EIM-1 dot/burst grammar exceeds Shannon noiseless binary capacity (`1` bit/slot) or beats `(0, b-1)`-RLL / `8b/10b` / `BI-8` simultaneously on rate, switching energy, and DC balance.
2. **Track (B) — Golden-Angle / Sturmian Binary Pulses (`floor((n+1)/phi) - floor(n/phi)`) & Phyllotaxis/Coprime Bank Swizzle vs Periodic Clocks, LFSR, Rudin-Shapiro, and Bronze Dial v2.1's `stride >= 64` XOR Wall:**
   - Measure exact `Z[phi]` Sturmian vs periodic clock vs maximal-length LFSR (`N = 255, 511, 1023`) vs Rudin-Shapiro (`N = 256, 512, 1024`) on BOTH spectral EMI AC PAPR and cumulative supply-rail charge droop (`max |sum (x_n - mean)|`).
   - Measure 32-bank conflict counts across ALL strides `s = 1..1024` (and all 11 powers of two `1..1024`) for `plain_32`, Bronze Dial v2.1 `xor_v21_2tier`, `xor_3tier`, `golden_mult_32`, `golden_fib_coprime_32`, `gf32_crc5` (Rau $\mathbb{F}_{32}$), and `prime_37`.
   - **Kill Gate B:** Report honestly if Sturmian pulses still suffer $O(N)$ Bragg EMI PAPR (failing against LFSR's `1.000` PAPR) or if golden-angle hashing fails 1-pass conflict freedom at `s = 1`.
3. **Track (C) — Bronze Dial `[1, 2, 2, 2, 1]` as a 2-Wire Credit-Pulse Protocol under Exact Law S2 (`theta = (32, 230, 2018, 128, 18, 36)` eighths of a cycle: `pd = 2.25`, `w = 4.5`):**
   - Compare stop-and-wait full-drain, Bronze Dial `[1, 2, 2, 2, 1]` (`B = 2`), and credit-window `B = 4, 6, 8` (both naive `wait_group(0)` tail and staggered `wait_group(B-1..0)` tail) in exact integer eighths of a cycle for `N = 4, 8, 16, 32, 64` tiles.
   - **Kill Gate C:** Reject `[1, 2, 2, 2, 1]` optimality whenever copy latency exceeds `2` tile periods; quantify exact cycles saved by credit streaming and tail staggering.
4. **Track (D) — Hume Clock (`det L`, `p_v = (h - d_v)_+`, 1-bit `bystander`) vs Muller C-Element / Marked-Graph / Leiserson-Saxe Retiming:**
   - Test exact forward timing equivalence (`p_v` vs shortest-path slack; Karp cycle mean vs Bellman-Ford retiming) AND exact inverse observability (`det L` vs exhaustive causal-story enumeration on cyclic and acyclic C-element networks).
   - **Kill Gate D:** Classify forward timing equivalence honestly as `N0` (isomorphic to Marked-Graph / Leiserson-Saxe) and test whether `det L` provides an exact `N1` inverse-observability diagnostic.
