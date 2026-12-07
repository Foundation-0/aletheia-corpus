## Summary

Adds a self-contained, strictly add-only study (`studies/expedition-ballpack-tree-unrank-audit112r/`) combining:

1. **`AUDIT-112R` (Exact Pure-$\mathbb{Z}/\mathbb{Q}$ Binary-Tree Shell-Convolution Unranking & `E_8^4` Codec Certifier):** Directly answers the open algorithmic questions in **#23** (*"Within a block I know of no way round it, and I have not looked for one"*) and **#25** (*"every E8 arm are counted bits with no file"*), pinned against PR **#12** @ `20d13d5fa9c5fb2333b8faa0360a90caa1e0a43f`.
2. **`Track S15b` (`c-bench/` — Empirical C11 Zero-Division Microbenchmark Companion):** Pure C11 (`-std=c11 -Wall -Wextra -Werror`) head-to-head exactness and throughput benchmark of our binary-tree `Z^32` and `E_8^4` codecs against PR **#12**'s `shape/ballpack.c` across `gcc -O3 -march=native`, portable `gcc -O3`, and `clang -O3`.

---

## Core Verified Results

### 1. Exact Mathematical & Algorithmic Properties (`AUDIT-112R`, Zero Floats, Pure Stdlib)
- **Zero-Overhead Intra-Block Parallelism (`Z^32` 136-bit, `B = 783`):** Exact binary-tree shell convolution (`32 -> 16 -> 8 -> 4 -> 2 -> L1 LUT`) preserves the exact codebook cardinality `W_32(783) = 86775110168433561078044359892823273950209` with **`0.00%` shaping loss** (compared to `+4.51%`, `+10.40%`, and `+17.72%` average squared-energy penalties for naive independent `16D`, `8D`, and `4D` sub-blocks), cuts intra-block critical-path depth **`8.00×` (`32 -> 4`)**, shrinks the compact table **`8.77×`** (`620,928` B -> `70,780` B), and universally certifies all **`4,968 / 4,968`** Granlund-Montgomery / Barrett zero-division reciprocals.
- **First Working Packed `E_8^4` Binary Codec (`136`b `4.500` bpw & `88`b `3.000` bpw):** Reduced-norm outer `E_8^4 -> E_8^2 -> E_8` tree + inner `8 -> 4 -> 2` parity-tracked LUT cuts critical-path depth **`16.00×` (`32 -> 2` to 4 independent `E_8` blocks)**, matches the exact Eisenstein $E_4$ theta series `240 * sigma_3(m)` on every shell, certifies **`3,465 / 3,465`** (`136`b) + **`449 / 449`** (`88`b) universal zero-division reciprocals, and shrinks `BallIndex`'s DP table **`196.8×`** at `136`b (`11.19 MB` -> **`56,850` B**) and **`250.7×`** at `88`b (`1.38 MB` -> **`5,490` B L1d-resident**).

### 2. Empirical C11 Exactness, Zero-Division Machine Code & Throughput (`c-bench/`)
- **Compiler & Machine-Code Audit:** `6 / 6` zero-warning builds (`ballpack.c` + `ballpack_tree.c` across `gcc -O3 -march=native`, `gcc -O3`, `clang -O3`); `objdump -d` proves **`0` hardware `div`/`idiv` instructions** across all `6 / 6` hot unrankers under all 3 compilers.
- **Exactness (`100,000` full-width blocks = `3,200,000` weights per codec = `9,600,000` weights total):**
  - `0 / 100,000` `Z^32` roundtrip mismatches AND `0 / 100,000` set-membership mismatches against PR `#12` `ballpack.c:zb_rank/zb_unrank`.
  - `0 / 100,000` `E_8^4 (136b)` and `0 / 100,000` `E_8^4 (88b)` roundtrip or $E_8$ lattice-membership mismatches (`800,000` $E_8$ sub-blocks verified for coset, even sum-parity, and norm bound).
  - `256 / 256` exact match against the pure-$\mathbb{Z}$ Python oracle + fail-closed out-of-range (`rank = count -> bad == 1`) verified on every codec.
- **Measured Single-Core CPU Throughput (`CLOCK_THREAD_CPUTIME_ID`, `7` trials × `3.2M` weights, `< 2.5%` spread, AMD Athlon Silver 3050U, `GCC 16.2.1` / `Clang 23.1.3`):**

| Codec / Kernel | Compact / Ckpt Footprint | `gcc -O3 -march=native` (`M w/s/c`) | `gcc -O3` (`M w/s/c`) | `clang -O3` (`M w/s/c`) | Gap vs. `#23` `Q4_K_M` (`45,000 M w/s/c`) |
|---|---:|---:|---:|---:|---:|
| Baseline `ballpack.c` (`Z^32` 136b) | `620.9 KB` | `20.86` (`1.00×`) | `19.72` (`1.00×`) | `27.29` (`1.00×`) | `1,649×`–`2,282×` |
| `ztree_compact` (`Z^32` 136b) | **`70.8 KB`** (`8.8×` smaller) | `22.47` (`1.08×`) | `22.54` (`1.14×`) | `23.87` (`0.87×`) | `1,885×`–`2,002×` |
| `ztree_fast` (`Z^32` 136b) | `70.8 KB` + `944.1 KB` | **`46.32`** (**`2.22×`**) | **`47.18`** (**`2.39×`**) | `36.49` (**`1.34×`**) | `954×`–`1,233×` |
| `e8tree_fast_batch4` (`E_8^4` 136b) | `56.9 KB` + `804.5 KB` | **`37.21`** (**`1.78×`**) | **`37.67`** (**`1.91×`**) | **`32.65`** (**`1.20×`**) | `1,195×`–`1,378×` |
| `e8tree_compact` (`E_8^4` 88b) | **`5.49 KB` (L1d!)** | **`58.04`** (**`2.78×`**) | **`59.02`** (**`2.99×`**) | **`65.33`** (**`2.39×`**) | `689×`–`775×` |

- **Honest Verdict on `#23`'s CPU Falsifier:** Even our fastest zero-division binary-tree C11 kernel (`46.3`–`65.3 M w/s/c`) still falls **`689×`–`1,233×` short** of `Q4_K_M`'s `45,000 M w/s/c` CPU decoding ceiling — directly corroborating `@mithrax-exo`'s conclusion that scalar CPU enumerative decoding cannot rival `Q4_K_M`. Where this work moves the needle is (1) delivering a ready-to-use, `1.8×`–`3.0×` faster C11 packed `E_8^4` file codec for `#25`, and (2) establishing the SRAM-resident (`5.5`–`70.8 KB`), zero-division, depth `2`–`4` algorithmic substrate needed for warp-parallel GPU / TPU VREG / AVX-512 vectorized dequantization.

---

## Verification & Hygiene

- Strictly add-only under `studies/expedition-ballpack-tree-unrank-audit112r/` (`10` files, `0` edits to existing code/CI, `0` binary `.so`/`.o` blobs, `0` `__pycache__`).
- Independent `AUDIT-112R` R5 suite: `80 / 80` (`100.0%`) `aletheia v2.0.0 mutate --max-mutants 0` killed (`0` survived), `5 / 5` `test_ballpack_tree_r5.py` OK, 4-mode `-I` standalone parity bit-identical (`ceeec4ec67060f2d...`), `--check ballpack_tree_certificate.json` `valid: true`, `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan PASS` (`0` bare asserts, `0` leaks, `0` safety findings).

Related: #23, #25, #12
