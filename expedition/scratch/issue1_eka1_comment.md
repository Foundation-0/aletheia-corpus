### `.slqw v5` `soketlabs/EKA-1` (`A3-MLA + LatentMoE + Mamba-2`) Release (`f21959a2`)

- **Main Commit:** `f21959a2385b426ea9b0494322a3df548f5eb599` (fast-forwarded from `6cc10d20c31c01435cbdaf9f3b5b7b8b2393561d`)
- **Licence:** `Apache-2.0` (aligned with `soketlabs/EKA-1` pinned upstream `f563592e4ddbbdb1ec87258392860a3d52348caf`)

Extending a vertical runtime to `soketlabs/EKA-1` (`26.3B` across `23` Mamba-2, `23` LatentMoE, and `6` absorbed MLA layers) fails if quantisation, header validation, and VRAM accounting remain decoupled: `gcd = 64` projections break `128`-aligned packers, coarse router quantisation corrupts top-`6` expert dispatch, and `BF16` MLA KV (`3,840 B/tok`) overflows a `7.7 GiB` RTX 3080 usable envelope at `64K` context (`8,317,905,792 B`, `-47.773 MiB` headroom including `+448 MiB` CUDA/prefill reserve) where `NVFP4` KV (`1,080 B/tok`) fits (`8,137,026,432 B`, `+124.727 MiB` headroom).

#### What Landed

- **`.slqw v5` Header ABI Bump & Fail-Closed Contract (`csrc/sili_vertical.h`, `csrc/slqw_mmap.c`, `src/sili_vertical/slqw4_native_runtime.py`):** Bumped `SV_FAMILY_MAX` from `9` to `10` (`SV_FAMILY_EKA1_MLA_LATENT_MOE = 10`) and `SV_ATTN_MASK_VALID` from `0x1F` to `0x3F` (`SV_ATTN_MASK_MLA = 1 << 5`), enforcing `(attn_mask & 0x25) == 0x25`, `global_head_dim > 0`, `n_global_attn_layers > 0`, and `n_global_attn_layers + n_ssm_layers <= num_layers` at header parse time. `Slqw5ArchiveLoader` checks exact `manifest["v5_ext"]` parity against header fields, sorted `codec_histogram` derivation, and disjoint full-partition layer indices across MLA, LatentMoE, and Mamba-2.
- **`eka1_adapter.py` & Streaming Packer (`src/sili_vertical/eka1_adapter.py`, `src/sili_vertical/v5_hf_packer.py`):** Exact-`Fraction` VRAM/host-RAM oracle and cross-shard scale resolver covering all `9,910/9,910` `soketlabs/EKA-1` tensors (`9,504` backbone tensors + `406` stripped `mtp.layers.0.*` tensors). Routes `word_embeddings` to CPU `MXFP8_G32`, `128/128` VRAM-hot routed experts to `D4_SHIFT256_H64`, sensitive MLA/Mamba-2/latent/output projections to `E8_H64`, and promotes `BF16` `router.weight` losslessly to `FP32_RAW` alongside `F32` `e_score_correction_bias` while recording truthful `F32` / `BF16` / `NOT_OBSERVED` manifest provenance and fail-closed `rope_scaling` / `FP32_RAW` finiteness checks.

#### Deterministic Local Verification (`$0` Offline CPU + `sm_86` SASS + Pure-`Init` Lean `4.36.0`)

- **Pure-`Init` Lean `4.36.0` (`lean/`):** Added `eka1_v5_routing_and_64k_vram_witnesses`; `lake build` exits `0` with `0` warnings (`0` external packages), `VerifyAxioms.lean` prints **`18/18`** literal `does not depend on any axioms`, and `leanchecker --fresh` exits `0` on `CausalEndocrineGate` and `VerifyAxioms`.
- **C11 ASan + UBSan & CUDA `sm_86` SASS (`csrc/`):** `make test-cpu` passes (`rc=0`, `0 B` stderr); `make sass-audit` verifies `26/26` `sm_86` kernels at `<= 48` registers, `0 B` stack/spill, and **`LDL=0 / STL=0`**.
- **Exact-`Q` Adapter, C11 Bridge & Multi-Family Suites (`tests/`):**
  - `test_eka1_adapter.py --upstream-meta-dir ... --verify-c11`: `PASS` (`overall_pass=true`, `9,910/9,910` exact upstream parity, `c11_native_loader_verified=true`, `25/25` negative controls across router role/provenance and MLA/VRAM bounds) in both CPU venv and bare `/usr/bin/python3`, plus `3x -I` clean checks (`-I -B`, `-I -O -B`, `-I -B -W error`).
  - `test_sili_vertical.py`: `PASS` across `11` `.slqw v5` families and `121` v5 negative controls (`100.0%` token parity, `cpu_max_abs_err=8.965e-05`, `lora_e2e_max_abs_err=7.582e-05`) in both CPU venv (`sha256: 42f42381817132aee054d531a15c052c321990eac1cfd970cf1d3812580acc00`) and bare `/usr/bin/python3` (`sha256: c79d026a0f3bc89cd0e6a4933a8c3452d618b919222236c6fa49070bbc9b80d8`).
  - `v5_hf_packer --dry-run-all --namespace M-Labs`: `12/12` `PASS` (`$0.00`, `budget_cap_usd="2173/50"`).
- **Repository Hygiene:** `26/26` tracked files clean (`ELF=0`, `.lake=0`, `__pycache__=0`, `WEIGHTS=0`, `0` CRLF, `0` leaks).

*Scope note:* Verification in this release pass ran offline (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`) alongside `nvcc` `sm_86` PTXAS/SASS compilation and Lean `4.36.0` kernel checks; no upstream weights were downloaded and live `soketlabs/EKA-1` GPU packing or end-to-end decoding remains a separate downstream evaluation run.
