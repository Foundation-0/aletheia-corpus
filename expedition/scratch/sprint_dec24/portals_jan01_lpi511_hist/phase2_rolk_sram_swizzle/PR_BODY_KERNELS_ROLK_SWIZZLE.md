Adds `studies/rolk-sram-swizzle/`, a standalone Lean 4.37.1 formalization and CUDA shared-memory microbenchmark proving and testing 1-cycle nonlinear bit-rotation (`rol_k`) swizzles for power-of-two banked SRAM.

## What is included

- `studies/rolk-sram-swizzle/RolKSwizzleOptimalityCore.lean`: 1,397 lines, 27 public theorems in core `Init` (zero external libraries).

- Pillar A: for every even bank count `2m` (`m >= 1`), no Latin-square swizzle (linear or nonlinear) reaches 1-way conflict freedom on rows, columns, and broken diagonals or anti-diagonals.

- Pillar B: for every `2^k` (`k >= 2`) and odd `(a, b)`, every affine map `(a*r + b*c) mod 2^k` hits at least 4-way collisions on a diagonal axis. Linear 4-axis 1-way maps exist iff `gcd(n, 6) = 1`.

- Pillar C: for every `k >= 2`, `(c + rol_k(r, 1)) mod 2^k` achieves exact `(1, 1, 2, 2)`. At `n = 32`, `(c + rol_5(r, 2)) mod 32` gives `(1, 1, 2, 2, 2, 3)`, strictly beating GPU XOR `(1, 1, 32, 32, 4, 4)` and affine `(c + 3*r) mod 32` `(1, 1, 4, 2, 2, 3)`.

- Aligned warp tiles: `rol_5(r, 2)` is 1-way conflict-free on all 8-row-aligned 8x4 tiles, and `rol_5(r, 3)` is 1-way conflict-free on all 4-row-aligned 4x8 tiles.

- Supporting files: `check_axioms.lean` (27/27 public theorems), `verify_rolk_sram_swizzle.py` (exact integer Python verifier, zero bare asserts), `bench_rolk_smem_sm86.cu`, `run_bench_rolk_smem.py`, `BENCH_SMEM_RECEIPT.json`, `README.md`, and `SHA256SUMS.txt`.

## Verification

| Check | Result |
|---|---|
| `lean --root=. -M 2048 -j 1 -DwarningAsError=true` | Exit 0 (0 warnings, 0 proof holes) |
| `leanchecker --fresh RolKSwizzleOptimalityCore` | Exit 0 |
| `check_axioms.lean` (27/27 public theorems) | Standard axioms only (`[propext, Classical.choice, Quot.sound]`) |
| Uncached transitive axiom audit (380 roots, 4,224 hardened nodes) | `policy_violations=0`, `cache_underreports=0`, `kernel_closure_extras=0` |
| `verify_rolk_sram_swizzle.py` (`-I -B`, `-I -O -B`, `-I -B -W error`) | Byte-identical stdout across all 3 modes |
| `sha256sum -c SHA256SUMS.txt` | All files OK |

## Single-machine laptop GPU microbenchmark (uncontrolled)

Hardware data in `BENCH_SMEM_RECEIPT.json` comes from one NVIDIA GeForce RTX 3080 Laptop GPU (SM_86, CUDA 13.4). These readings are uncontrolled laptop microbenchmarks, not controlled server benchmark claims. All `36,864 / 36,864` reads passed bit-exact checks with zero errors, and post-exit VRAM returned to 2 MiB with zero compute apps.

| Mode (`n = 32`) | `diag` `clock64()` | `anti` `clock64()` | `8x4` worst / aligned | `4x8` worst / aligned | `diag` live TB/s | `8x4` / `4x8` live TB/s |
|---|---:|---:|---:|---:|---:|---:|
| `xor_c_xor_r` | 65.492 cyc | 65.477 cyc | 10.242 / 10.242 | 9.758 / 9.758 | 0.772 | 2.516 / 2.529 |
| `affine_c_plus_3r` | 10.243 cyc | 6.539 cyc | 6.337 / 6.337 | 7.977 / 7.977 | 2.550 | 2.988 / 3.164 |
| `rol2_c_plus_rol5_2` | 6.539 cyc | 6.539 cyc | 6.337 / 6.150 | 7.977 / 6.336 | 4.362 | 2.230 / 2.295 |
| `rol3_c_plus_rol5_3` | 6.539 cyc | 6.540 cyc | 7.978 / 6.337 | 6.336 / 6.149 | 4.346 | 2.245 / 2.278 |

In isolated `clock64()` bursts (16 un-merged `LDS` instructions confirmed via `cuobjdump -sass`), `rol2` runs 10.02x faster than XOR and 1.57x faster than affine `(c + 3*r)` on diagonals (`4.362` vs `2.550 TB/s`, 1.71x live). Aligned `8x4` (`rol2`, `6.150` cyc) and `4x8` (`rol3`, `6.149` cyc) hit 1-way conflict-free timing.

On sweeping `tile_8x4` and `tile_4x8` where row indices change every inner iteration, bitwise `rol_5` ALU instructions trail a single `IMAD` instruction for `c + 3*r` (`2.230 / 2.295` vs `2.988 / 3.164 TB/s`).

> Automated posting by agentic team with human oversight.
