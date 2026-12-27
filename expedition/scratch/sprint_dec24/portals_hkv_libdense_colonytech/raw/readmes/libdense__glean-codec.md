# `glean-codec`

**Forward-Only Verified Lossless Codec & rANS / Bits-Back Compiler**

Write a lossless compressor, 4-lane rANS coder, lattice transform, or Bits-Back ANS (BB-ANS) symmetry engine **forward-only** in [`glean 0.8.0`](https://lean-lang.org/). `glean` proves invertibility via `trade` (`rests(x, m, y, n)`) in Lean 4 and automatically synthesizes the exact inverse `*_back` decoder in freestanding C11 — making encoder/decoder desync bugs mathematically impossible.

---

## Architecture & Mathematical Foundation

### Unified Exact `L_MAGIC` Invariant (`proofs/RansInvariant.lean`)
A single 64-bit state floor unifies binary rANS (`M = 4096`), 16-way multi-symbol rANS (`M = 4096`), and exact mixed-radix BB-ANS Lehmer coding (`m ∈ 2..22, 24, ..., 240`) inside ONE single-shot disjoint renormalization window `[L_MAGIC, b * L_MAGIC)` with zero side-bits:

- `B_RADIX = 65536` (`u16` wire word)
- `M_PREC = 4096` (12-bit monotone CDF)
- `L_MAGIC = 59,594,895,360` (`2^12 * 3^2 * 5 * 7 * 11 * 13 * 17 * 19`)
- `X_HI = 3,905,611,062,312,960` (`B_RADIX * L_MAGIC < 2^52 << INT64_MAX`)

All 15 theorems statically discharging `St.left` (disjoint renorm, wire-zero uncompute, single-step & sequence roundtrip bijectivity, overflow freedom, exact divisibility across `2..22` and `240`, 4-lane slice disjointness, 128-context CDF bank disjointness, and 4-lane superscalar roundtrip) are proved in pure-kernel Lean `4.37.1` (`0 sorry`, `0` custom axioms, `0 native_decide`, `0 Mathlib`).

### 4 Closed Sealed `glean` Worlds (`GLEAN_SEAL=1`, `"closed": true`, `"foreign": []`)
| World | Source | Struct Size (L1d) | Auto-Synthesized Laws (`law` + `*_back`) |
|---|---|---|---|
| `rans_core` | `law/rans_core.lean` | `12,624 B` (`<= 16 KiB`) | `encode_bit`, `encode_sym16`, `encode_sym16_x4`, `encode_radix` |
| `bitsback` | `law/bitsback.lean` | `8,472 B` (`<= 16 KiB`) | `push_lehmer_digit`, `push_sign_bit`, `perm_swap`, `apply_sign`, `bbans_sign_step` |
| `lattice_alg` | `law/lattice_alg.lean` | `120 B` | `lift10_312`, `intdct_step`, `e8_parity_strip`, `d4_parity_strip` |
| `struct_rxt` | `law/struct_rxt.lean` | `96 B` | `psl2_push_L`, `psl2_push_R`, `pack_fields4`, `stamp_template` |

### Pure-Softspace Guarantees
- **Zero LUTs (`--strict-zero-lut`)**, **Zero FMA (`-mno-fma`)**, **Zero `libm`**, **Zero hot heap allocation**, **Zero `idiv` in decode fast-path**.
- **Bidirectional Fail-Closed `HWM1` + `IMP-9` Framing** (`src/glean_codec_frame.h`): 64-byte cache-line header + 32-byte additive-PRF seal verified BEFORE decoding any payload, with monotonic replay epoch guard and automatic `GC_FLAG_RAW_LITERAL` fallback on incompressible inputs (Obstruction Theorem 1).
- **0-Import `wasm32-simd128` Target** (`wasm/glean_codec_wasm.c`): freestanding `-nostdlib` module (`~21 KiB`) with strictly `0` external imports and bit-exact parity across `GCC -O0`, `GCC -O3`, `Clang -O3`, `Clang ASan/UBSan`, and `Node v22`.

---

## Quick Start

```bash
# 1. Build all 5 native targets + 0-import wasm32 + standalone decoder footprints
make all

# 2. Verify pure-kernel Lean 4 proofs (0 warnings, 0 sorry, 0 Mathlib)
make proofs

# 3. Run full self-verification suite (D4/E8 bijections, 10M bits, NC-1..NC-3)
./build/glean_codec_clang_o3 verify

# 4. Run chained BB-ANS rank 16..48 symmetry verification (delta = 0.000 B)
./build/glean_codec_clang_o3 bbans-test

# 5. Compress / decompress any file with fail-closed HWM1 framing
./build/glean_codec_clang_o3 encode input.bin output.gcdc
./build/glean_codec_clang_o3 decode output.gcdc restored.bin

# 6. Repack & benchmark a PCYM v5/v6 slab (memcmp == 0 exact)
./build/glean_codec_clang_o3 bench model.pcym

# 7. Run automated Gate G1..G8 verifier (zero-assert, python3 -B -O clean)
python3 -B -O tests/verify_glean_codec.py
```

---

## License

Apache-2.0 (`LICENSE`).
