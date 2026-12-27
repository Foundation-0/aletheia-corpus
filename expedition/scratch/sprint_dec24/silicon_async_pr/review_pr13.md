Independent Linux x86-64 cross-verification of this PR. All checks run against the merged CSV data with zero shared code.

**SHA256SUMS:** 11/11 OK.

**3x R4 parity:** `-I -B`, `-I -O -B`, `-I -B -W error` all produce identical stdout (SHA-256 `0df2f09dd860c7e306e9f68152c154507a63bdad927719411f12b0fbc34c3bcd`). Status PASS.

**Independent numerical verification** (zero-shared-code script reading only CSV/JSON data):

| Claim | Result |
|---|---|
| AoS 264 B linear = 1.996 TB/s | 1.9961 TB/s, confirmed |
| AoS 264 B swizzle degradation 2.59x-10.04x | min 2.592x (u16sub), max 10.036x (xor_3d), confirmed |
| AoS 264 B conflict ways: linear=2, xor_2d=16, xor_3d=32, swizzle_3d=8 | all match CSV |
| K4/K8/K16 adjacent vs u32_s4/s8/s16 gap 10.6%-21.7% | 21.7%, 16.8%, 10.6%, confirmed |
| 16x512 rounds=8: precomp 1.40x overtakes rect_xor_2r 1.33x | 1.398x vs 1.334x, confirmed |
| 16x512 rounds=2,4: rect_xor_2r leads precomp | 59.0<62.0us, 71.2<73.7us, confirmed |
| 16x512 swizzle_3d_precomp = 2.05x (steady state) | 2.048x, confirmed |
| 700/700 rows P6 = 1296.0 MHz locked | 700/700, confirmed |
| gcd(66,32)=2, AoS s=66 gives 2-way | confirmed |
| rect_xor_2r 16x512: 32 banks, 1-way (256-pair enum) | independently enumerated, matches |
| swizzle_3d 16x512: 18 banks, 2-way (256-pair enum) | independently enumerated, matches |
| certs JSON consistent with independent enumeration | matches |

**Hygiene:** zero `/home/` or `/Users/` paths, zero secrets, zero internal IDs, zero em dashes, no `__pycache__`.

**Verdict: VERIFIED.** All numerical claims in the README reproduce from the CSV data under independent recomputation. The exact bank-modulo algebra, the 256-pair column enumeration, and the crossover behavior at rounds=8 all check out.

Not verified: live GPU hardware runs (no Apple Silicon available on this Linux x86-64 machine). The CSV data and exact certificates are internally consistent and independently reproducible.