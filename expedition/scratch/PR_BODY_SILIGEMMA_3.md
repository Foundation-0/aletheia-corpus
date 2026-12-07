## SiliGemma-3.0 (`google/gemma-4-E4B-it`, `.slgb v4` Bare-Metal `sm_86`)

Closes #6 · Relates to #1

- **Hugging Face Release (`Standard-Stack Release`):** [`ahrazzle/SiliGemma-3.0`](https://huggingface.co/ahrazzle/SiliGemma-3.0) (`gemma4_e4b_farkas_v4.slgb`, `3,042,551,676 B`, SHA-256 `6cab2be2f0a6280e0b693a7edaa65e09a92502bb9ee1f5eb7f19a25a69886dd5`)
- **Flagship Collection:** [`ahrazzle/siliquant-flagships`](https://huggingface.co/collections/ahrazzle/siliquant-flagships-6b09fd348ec8b911eb469008)

### Changes

1. **License Release Label (`#6`):** Reworded `"Companion Form A Drop-In Release"` to `"Standard-Stack Release"` in `NOTICE_UPSTREAM_LICENSE.txt` and added `google/gemma-4-E4B-it` / `ahrazzle/SiliGemma-3.0` Apache-2.0 upstream attribution.
2. **Bare-Metal `sm_86` `.slgb v4` Engine (`kernels/siligemma_v3_*`):**
   - `344` live linears (`226` at `4.5 bpw` `int4` group-32 + `118` sensitivity-upgraded at `8.5 bpw` `int8` group-32) with Sloane `Had.16.3` pre-rotation, `54` dead KV tensors omitted, and `305,561,600` inline `Hamming(72,64)` SECDED words (`0` clean errors).
   - Selectable `H_16`/`H_32 x Had.16.3` `3bK/3bV` KV compression (`--kv-mode 3b3b`, exact `49/16 = 3.0625 bpw`, `256/49 = 5.2245x` vs BF16), cutting the `B=1 @ 128K` static VRAM arena from `4,994.31 MiB` (`BF16-KV`) to `3,322.14 MiB` (`3bK/3bV`-KV).
   - Zero-spill `sm_86` SASS (`57`/`50`/`50` `bench`/`obj`/`so` kernels, `max_reg <= 48`, `0 B` stack/local/spill, `0` `LDL`/`STL`), `27/27` live multi-step IRIS, 4-bit/8-bit SEC + live DED rollback, `BOS = 2` fail-closed guard, `pos = 131072` KV OOB trap, and `0 B` dynamic VRAM delta across `1,000` decode steps.
3. **Pure-CPU Verification & CI (`tests/test_siligemma_v3_cpu.py`, `Makefile`, `.github/workflows/ci.yml`, `docs/V3_*`):**
   - Added C++20 `sg3::run_arena_cpu_selftest()` compilation/execution, exact-Q provers (`Had.16.3`, `H_16`, `H_32`, `49/16` bpw, `SECDED(72,64)`), `.slgb v4` 116-byte header/CRC32 negative controls, and `docs/V3_VERDICT.json` / `docs/V3_REPORT.md` consistency checks.

### Verified Benchmarks (`google/gemma-4-E4B-it`, `RTX 3080 Laptop`)

| Configuration | `WT2` (`\n`, `12,240` tok) NLL / PPL | `GSM8K` (`11,701` tok) NLL | Passkey (`N=40`, `1K/2K`) | `ARC-Easy` (`N=64`) | `B=1` / `B=16` (`T=128`) | `128K` Static Arena |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `google/gemma-4-E4B-it` BF16 | `4.8152` / `123.37` | `2.3646` | Anchor | `96.88%` (`62/64`) | Reference | N/A |
| `SiliGemma-3.0` (`BF16-KV`) | `4.8166` / `123.54` (`+0.0014`) | `2.3686` (`+0.0039`) | `100.00%` (`40/40`) | `95.31%` (`61/64`) | `72.38` / `458.89 tok/s` | `4,994.31 MiB` |
| `SiliGemma-3.0` (`3bK/3bV`-KV, `5.22x`) | `4.8444` / `127.03` (`+0.0293`) | `2.4120` (`+0.0474`) | `100.00%` (`40/40`) | `95.31%` (`61/64`) | `68.31` / `400.10 tok/s` | `3,322.14 MiB` |

> **Honest Disclosures:** Throughput figures were recorded under uncontrolled laptop thermal/power conditions; laptop power/energy metrics are withheld from this repository until a controlled rerun. Diagnostic sub-check details (`N = 24` short-prompt held-out cosine `0.992656` vs `0.989912`, `delta = +0.002744`, `p = 0.0605`; `BF16-KV` CUDA vs BF16 PyTorch min cosine `0.999427` `B=1` `6/6` and `0.998625` `B=16` `48/48`; `3bK/3bV`-KV `0.938155` `5/6` and `0.907610` `44/48`) are documented in `docs/V3_VERDICT.json` and `docs/V3_REPORT.md`.

### Local CPU Verification Run Before Push
- `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) parity on `tests/test_siligemma_cpu.py` (`5/5 OK`) and `tests/test_siligemma_v3_cpu.py` (`5/5 OK`)
- `make test-cpu && make clean` (`g++ -O3 -std=c++20 -Wall -Wextra -Werror` C++20 selftest PASS)
