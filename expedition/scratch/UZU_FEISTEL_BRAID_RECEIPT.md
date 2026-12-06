# Receipt: `EXP-UZU-FEISTEL-TRELLIS-HAD163-SILIKERNELS` (`uzu-feistel-braid`)

- **Date:** `2026-12-06` | **Policy:** Strict `H4` (`0` Claude, `$0.00` GPU/API spend, `0` PyTorch/NumPy/GPU, peak `VmHWM = 32.39 MiB <= 300 MiB`, `0` edits to sibling workspaces)
- **Verdict:** **`BRAID_WIN`** (`KG-1=PASS`, `KG-2=PASS`, `KG-3=PASS`, `KG-4=PASS`)
- **Devin `fusion` Contribution:** `fusion-gpt-6-2-astra-high-sidekick-swe-2-1-medium` upgraded `BF16BitPack.lean` + `VerifyAxioms.lean` to `47/47` public theorems (adding `storePermuted_mod4_bit_action` & `Had163_not_symmetric`); subsequent read-only `fusion` and `swe-2-1-high` audit runs timed out (`rc=124`), so all proofs/oracles/C11 checks were independently verified locally (`0` orphaned procs).

## 1. Pure-`Init` Lean `4.36.0` Formal Certificate (`KG-1: PASS`)
- `BF16BitPack.lean` (`1,224` L, `sha256:bd1bba87602f57e83d00f904640febcf24ea8426a49671aa4245c4d11d68e648`) + `VerifyAxioms.lean` (`55` L, `sha256:807d069217d0815e2e8f8811fe319691da4d5919697805e068633dda24547055`).
- `lake clean && lake build`: `7/7` jobs, **`0` errors, `0` warnings**.
- `#print axioms`: **`47/47` public theorems** — `8` `[]`, `7` `[propext]`, `32` `[propext, Quot.sound]` (**`0` `Classical.choice`, `0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`**).
- Standalone kernel checker: **`leanchecker --fresh BF16BitPack RC=0`**, **`leanchecker --fresh VerifyAxioms RC=0`**.
- Exact algebraic catches proved in Lean & exact-$\mathbb{Q}$ Python:
  1. Tight `biased_weights` range is **`[0, 109]`** (`74` unique levels, mean `111/2`, var `1477/4`, kurt `2.8817`, `H_1D = 5.9845 b`, `H_2D = 11.9057 b`); upstream `moe_trellis.h:9`'s `110, 111` are unreachable.
  2. Exact IEEE-754 parity contrast: **BF16 `| 0x4300`** (`exp=134` even) is exact `iff x <= 128` (`first break x=129 -> 130` via `2*x - 128`), whereas **FP16 `| 0x6400`** (`exp=25` odd) is exact `iff x <= 1023` (`first break x=1024 -> 0` modulo-1024 wraparound).
  3. Full 32-bit `MiraiS` Feistel hash is a bijection on `BitVec 32` (`0x321337BF`, `0xA5CB9243`), while 16-bit folded `V=2` truncation covers `41,345/65,536` (`63.09%`, max mult `8`).
  4. `Had.16.3` orthogonality (`H*H^T = 16 I`), `Had.16.3 ≠ H_16` & non-symmetry, Parseval Trellis distortion isometry, and exact 4-phase `column_sums` BF16 `| 0x4300` dot-product identity.

## 2. Exact Oracle, 4-Arm Matched-Null Benchmark & C11 Kernel (`KG-2 & KG-3: PASS`)
- **Python `3x -I` determinism (`stage1_feistel_had163_verify.py`, `sha256:d4e872e7...`):** `-I -B`, `-I -O -B`, `-I -B -W error` all bit-exact `canonical_sha256 = c79d032ed81cff40b0e20678ac73747cc7ed3615428706dbec6676504be233c3`, `VmHWM = 32.29–32.39 MiB`, `0` bare asserts, `4/4` R5 controls failed closed.
- **C11 ASan/UBSan (`feistel_trellis_bench.c`, `sha256:9c5904a1...`):** `-std=c11 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined -fno-sanitize-recover=all` -> **`RC=0`, `stderr = 0 B`**, `0.000000000000` dot err, `3/3` R5 caught, `0` ELF left behind.
- **C11 Throughput (`M=1024, K=512`, `T=4`, `-O2` clean median-of-5):** Arm B `0.9788 ns/w` vs Arm D (`Had.16.3` + fused `ActGram-EF` diag + Feistel BF16 GEMV) **`0.9733 ns/w` (`0.9943x <= 1.15x`)**; naive per-row unrotation `11.1695 ns/w` (`11.4x`), x86 L2-resident 64K LUT `0.5360 ns/w`.
- **Heavy-Tail Outlier MoE (`5` seeds, out-of-sample `X_test`):**
  - `2-bit (T=4)`: Arm D0 weight **`10.58 dB`** (`+3.00` vs B `7.58`, `+1.75` vs C `8.83`), output **`16.17 dB`** (`+5.62` vs B, `+3.73` vs C, tail RMSE `2.29x` cut); **Arm D1 (`+ ActGram-EF`) output `18.48 dB`** (`+7.92` vs B, `+6.04` vs C).
  - `3-bit (T=6)`: Arm D0 weight **`15.76 dB`** (`+5.34` vs B, `+0.81` vs C), output **`21.48 dB`** (`+9.77` vs B, `+1.00` vs C); **Arm D1 output `24.59 dB`** (`+12.89` vs B, `+4.12` vs C).
  - `4-bit (T=8)`: Honest ceiling — Arm D0 loses `-2.24 dB` w / `-1.71 dB` y vs Arm C due to `MiraiS`'s fixed `±2.85σ` range; **Arm D1 restores `29.32 dB` output (`+19.21` vs B, `+2.21` vs C)**.
- **`EKA-1` Low-Rank Correlated (`5` seeds):** Arm D1 output **`24.40 dB`** (`2b`, `+8.53` vs B, `+13.95` vs C), **`29.86 dB`** (`3b`, `+10.97` vs B), **`32.92 dB`** (`4b`, `+17.41` vs B).
- **Matched Gaussian Null (`CS-08`) & `SOP-22b` Boundaries:** Arm D0 matches Arm B within `-0.15..+0.04 dB` on Gaussian null (zero spurious gain); Arm D1 overfits at `N_cal=K=64` (`-2.49 dB` -> gate `ActGram-EF` on `N_cal >= 8K` + anisotropy). On sparse MoE routers, `Had.16.3` helps `MiraiS` monotonically (`D0-B = +0.55..+5.15 dB`) but destroys RTN exact zeros (`C-A = -1.05..-2.52 dB`), so unrotated RTN (`Arm A`) overtakes `Arm D0` below **`p_nnz* ∈ (0.0625, 0.10)` at 2-bit** (`-0.92..-4.39 dB`) and **`(0.20, 0.50)` at 3-bit** (`-0.49..-6.47 dB`).

## 3. Artifacts & Hygiene (`KG-4: PASS`)
- Study dir: `$HOME/Projects/expedition/studies/uzu-feistel-had163-braid/` (`STAGE1_VERDICT.json` `sha256:245edab65a824dba343159889f445023933caf3a44a1c6ba2e311d3de44138fa`, `STAGE1_REPORT.md` `sha256:d00b8b5fa7ce0ea180ad4ab7da98e645a3cd5c1fda6cc24a1cbe78de217ec195`, `stage1_results.json` `sha256:f7b60e9dde1e735150e81ca3c9033c6cbbd872e177939d3ed493069ee3b170b0`).
- `aletheia audit-check --lean-audit --allow-project-import BF16BitPack --strict-ancestors --strict-unseeded`: `PASS` (`0` host leaks, `0` pycache, `0` ELF, `0` bare asserts, `0` Lean findings/notices).
