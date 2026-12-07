# Track 2B `.slqw v5` + Universal Adapters (`A1..A4`) + HF Jobs Runner Build Receipt

- **Date (UTC):** `2026-12-05`
- **Agent:** `track2b-v5-build`
- **Spend:** `$0.00` (build & verification only; `0` paid HF Jobs executed)
- **Status:** **READY FOR BLINDED PRE-SPEND AUDIT**

## 1. Git Branch, Commit SHA & Workspace Isolation

| Repository / Path | Branch | Exact SHA | Remote Verification | Status |
|---|---|---|---|---|
| `Moissanite-Labs/sili-vertical` | `feat/track2b-v5-adapters` | `a1b6bcbc381e708f4c981cb3eb853b3833b53bd4` | `git ls-remote origin refs/heads/feat/track2b-v5-adapters` exact match | Pushed (`12` files, `+4619/-27`) |
| `$HOME/Projects/expedition/repos/sili-vertical` | `main` | `d092a47bb4f4dd3ab76f980815afc452d8e2fa96` | `origin/main` exact match | **Untouched & clean** |
| `$HOME/.cache/aletheia-wt/sili-vertical-v5` | *(removed)* | — | — | Temporary worktree removed cleanly (`git worktree list` shows only `main`) |
| `$HOME/Projects/expedition/scratch/track2b_v2/` | *(staging)* | — | — | Upgraded `converged_v2_packer.py` + refreshed `selftest_receipt.json` & `hf_jobs_staging_plan.json` |

- **Lean `4.36.0` directory (`lean/`):** Untouched (`git diff -- lean/` empty; `17/17 []` axioms preserved).

## 2. `.slqw v5` Container & `A1..A4` Adapter Implementation

- **Backward-Compatible `.slqw v5` Header (`csrc/sili_vertical.h`, `csrc/slqw_mmap.c`, `src/sili_vertical/codecs_ref.py`):**
  - Preserves the `256`-byte header and 100% `.slqw v4` compatibility (v4 strictly enforces zero bytes across `164..255`).
  - Version `5` (`SV_SLQW_VERSION_V5 = 5`) maps bytes `164..195` to eight little-endian `uint32_t` routing fields (`family_id`, `attn_mask`, `ssm_kind`, `ffn_act`, `n_global_attn_layers`, `n_ssm_layers`, `swa_window`, `global_head_dim`) and strictly rejects any non-zero byte across `196..255` (`SV_ERR_FORMAT = -8`) or out-of-range enum IDs.
  - All `10/10` Phase-1 model families (`Qwen4-35B-A3B`, `Gemma-4 31B`, `Gemma-4 26B-A4B`, `Nemotron-3.5 30B-A3B`, `GPT-OSS-20B`, `Devstral-Small-2-24B`, `Ministral-3-14B`, `Muse-Glimmer-30B`, `Inkling-2-Mini`, `Goedel-Prover-V3`) round-trip through C11 `sv_slqw_open` + IEEE CRC-32 verification.
- **Adapter A1 (Activations & Softcap):** `geglu_mul` (`gelu_pytorch_tanh`), `relu2`, `clamped_swiglu` (`alpha=1.702, limit=7.0`, optional gate/up biases), and `logit_softcap` (`cap * tanh(x/cap)`). Non-finite inputs fail closed with `SV_ERR_NAN_INPUT = -18`; invalid `cap <= 0` / `limit <= 0` fail closed with `SV_ERR_INVALID_ARG = -1`.
- **Adapter A2 (Mamba-2 Recurrent Step):** FP32 diagonal-decay SSM step (`[B, H, D, N]` with GQA group mapping `ng = H // n_groups`), validating finite inputs (`-18`) and decay stability (`A <= 0`, `dt >= 0`; else `SV_ERR_UNSTABLE_DECAY = -19`) before mutating recurrent state.
- **Adapter A3 (Universal NVFP4 GQA Decode + NoPE):** Ring-buffered sliding-window attention (`swa_window`), shared `k_eq_v` global KV, `rot_dim == 0` NoPE pass-through in `rope_apply_bh`, zero-bit query-side `k_bias` separation, per-head `attn_sink`, optional `rel_pos_bias`, custom `attn_scale`, and optional attention `logit_softcap`. NaN KV scales (`0xFF`) fail closed with `-17`; non-finite queries/biases/sinks fail closed with `-18`.
- **Adapter A4 (D4 Sub-2-Bit & H128 Codecs):** `D4/4D4*+H64` (`1.5625 bpw`, `25 B / 128` weights, 64-point `D4 U D4*` codebook, `SV_CODEC_D4_4D4STAR_H64 = 1`) and `D4_SHIFT256+H128` (`2.0625 bpw`, `33 B / 128` weights, `SV_CODEC_D4_SHIFT256_H128 = 9`), with fail-closed FP8 NaN scale rejection (`0x7F`/`0xFF` -> `-17`) and non-finite packer input rejection (`-18`).

## 3. Ampere `sm_86` Kernel Register, Spill & SASS Audit (`26/26 PASS`)

Compiled with `nvcc -O3 -arch=sm_86 -maxrregcount=48 -Xptxas -v` and audited via `make sass-audit` (`cuobjdump --dump-sass`):
- **Global Verdict:** **`26/26` kernels `<= 48` registers**, **`26/26` zero stack frame / zero spill stores / zero spill loads**, **`LDL=0` / `STL=0`** (`PASS: sass-audit verified LDL=0 / STL=0 on sm_86`).

| # | Kernel (`sm_86`) | Category | Regs (`<=48`) | Stack / Spill | Shared Mem | `LDL/STL` |
|---:|---|---|---:|---:|---:|---:|
| 1 | `k_relu2` | **New (A1)** | `10` | `0 / 0 / 0` | `0 B` | `0 / 0` |
| 2 | `k_geglu_mul` | **New (A1)** | `14` | `0 / 0 / 0` | `0 B` | `0 / 0` |
| 3 | `k_clamped_swiglu` | **New (A1)** | `18` | `0 / 0 / 0` | `0 B` | `0 / 0` |
| 4 | `k_logit_softcap` | **New (A1)** | `18` | `0 / 0 / 0` | `0 B` | `0 / 0` |
| 5 | `k_mamba2_recurrent_step` | **New (A2)** | `36` | `0 / 0 / 0` | `2064 B` | `0 / 0` |
| 6 | `k_nvfp4_gqa_v5_decode_dev` | **New (A3)** | `34` | `0 / 0 / 0` | `1120 B` | `0 / 0` |
| 7 | `k_gemv_d4_4d4star_xrot_batched` | **New (A4)** | `48` | `0 / 0 / 0` | `2048 B` | `0 / 0` |
| 8 | `k_gemv_d4_shift256_h128_xrot_batched` | **New (A4)** | `48` | `0 / 0 / 0` | `5120 B` | `0 / 0` |
| 9 | `k_soak_fma` | Core v4 | `11` | `0 / 0 / 0` | `0 B` | `0 / 0` |
| 10 | `k_fwht64` | Core v4 | `15` | `0 / 0 / 0` | `0 B` | `0 / 0` |
| 11 | `k_silu_mul` | Core v4 | `16` | `0 / 0 / 0` | `0 B` | `0 / 0` |
| 12 | `k_silu_mul_chunked` | Core v4 | `20` | `0 / 0 / 0` | `0 B` | `0 / 0` |
| 13 | `k_rope_apply_bh` | Core v4 (+NoPE) | `22` | `0 / 0 / 0` | `0 B` | `0 / 0` |
| 14 | `k_nvfp4_pack_dev` | Core v4 | `24` | `0 / 0 / 0` | `1056 B` | `0 / 0` |
| 15 | `k_rms_norm` | Core v4 | `28` | `0 / 0 / 0` | `32 B` | `0 / 0` |
| 16 | `k_nvfp4_gqa_decode_dev` | Core v4 | `34` | `0 / 0 / 0` | `1120 B` | `0 / 0` |
| 17 | `k_nvfp4_sparse_gqa_attn` | Core v4 | `34` | `0 / 0 / 0` | `1120 B` | `0 / 0` |
| 18 | `k_gl128` | Core v4 | `40` | `0 / 0 / 0` | `512 B` | `0 / 0` |
| 19 | `k_gemv_e8_xvec` | Core v4 | `47` | `0 / 0 / 0` | `1024 B` | `0 / 0` |
| 20 | `k_gemv_e8_xvec_batched` | Core v4 | `47` | `0 / 0 / 0` | `1024 B` | `0 / 0` |
| 21 | `k_gemv_d4_shift256_xrot` | Core v4 | `48` | `0 / 0 / 0` | `5120 B` | `0 / 0` |
| 22 | `k_gemv_d4_shift256_xrot_batched` | Core v4 | `48` | `0 / 0 / 0` | `5120 B` | `0 / 0` |
| 23 | `k_gemv_mxfp8_g32_batched` | Core v4 | `48` | `0 / 0 / 0` | `2048 B` | `0 / 0` |
| 24 | `k_gdn_recurrent_step` | Core v4 | `48` | `0 / 0 / 0` | `2080 B` | `0 / 0` |
| 25 | `k_moe_hot_gate_up_d4` | Core v4 | `48` | `0 / 0 / 0` | `5120 B` | `0 / 0` |
| 26 | `k_moe_hot_down_accum_d4` | Core v4 | `48` | `0 / 0 / 0` | `5120 B` | `0 / 0` |

## 4. Sanitizer, CUDA Parity & `3x -I` Determinism Verdicts

- **ASan + UBSan (`make test-cpu`, `-fsanitize=address,undefined -fno-sanitize-recover=all`):**
  - Output: `PASS: test_sili_vertical (slqw v4/v5 + neg controls + E8/D4/GL128/packed_q5 + A1..A4 + Center-2)`
  - `SAN_STDERR_BYTES=0` (`0` leaks, `0` UB findings).
- **Live Guarded `sm_86` CUDA Parity (`host_resource_guard.py --min-mem-gib 4 --require-gpu-idle --timeout-seconds 60`):**
  - Wall-clock runtime: `11,551 ms` (`< 20 s`), post-run `nvidia-smi` VRAM: **`2 MiB` (`< 50 MiB`)**, `0` active compute apps, `post_teardown_vram_bytes: 0`.
  - New `A1..A4` CUDA max absolute error vs pure-Python reference:
    - `A1`: `geglu = 2.81e-06`, `relu2 = 8.80e-06`, `clamped_swiglu = 5.19e-06`, `logit_softcap = 1.05e-06`
    - `A2`: `mamba2_64step = 2.00e-08`
    - `A3`: `swa_kbias_sink = 1.20e-07`, `k_eq_v = 3.00e-08`
    - `A4`: `d4_4d4star = 4.80e-07`, `d4_shift256_h128 = 6.00e-07`
  - Live CUDA fail-closed negative controls: `a1_nan -> GEGLU_CUDA_ERR_-18`, `a2_unstable -> MAMBA2_CUDA_ERR_-19`, `a3_nan_scale -> GQA_V5_CUDA_ERR_-17`, `a4_d4star_nan_scale -> D4STAR_LIN_CUDA_ERR_-17`, `a4_d4h128_nan_scale -> D4H128_LIN_CUDA_ERR_-17`.
  - Original `.slqw v4` e2e zero-regression: `100.0%` greedy token match, `cuda_max_abs_err = 8.297e-05`, `cpu_max_abs_err = 8.965e-05`, `0 B` post-teardown VRAM.
- **`3x -I` Bit-Exact Determinism (`-I -B`, `-I -O -B`, `-I -B -W error`):**
  - `tests/test_sili_vertical.py` (bare `/usr/bin/python3`): 3/3 byte-identical `sha256:28021b6402e8373691a6b7e8b99abfc674a9a9e2259342f008e3d049770561f4` (**64** R5 controls: `31` core + `33` v5/adapter/packer).
  - `tests/test_sili_vertical.py` (venv `$HOME/.venvs/aletheia-gpu/bin/python3`): 3/3 byte-identical `sha256:7b487d6e7fd21046eab14d6da7509a09a8d66282b3d4b506686f7cd9b7362121` (**73** R5 controls: `31` core + `9` manifest + `33` v5/adapter/packer).
  - `$HOME/Projects/expedition/scratch/track2b_v2/converged_v2_packer.py --cpu-selftest` (bare + venv): 6/6 byte-identical `sha256:fbf3c4a3383763f7c0b16e585375cfe396b25c7b224ff96a9a11f7fa1c5e2bfa` (**29** R5 controls).

## 5. Production HF Jobs `--live-pack` / `--live-eval-lora` Runner & `$0` Dry-Run Proof

- Implemented real, non-stub streaming safetensors-to-`.slqw v5` quantizer, Stage-2 archive/checksum verifier, and batch orchestrator in BOTH `src/sili_vertical/v5_hf_packer.py` (inside `feat/track2b-v5-adapters`) and `$HOME/Projects/expedition/scratch/track2b_v2/converged_v2_packer.py`.
- **Fail-Closed Spend, Budget, License & Honest-Kill Gates:**
  - `--live-pack` and `--live-eval-lora` refuse execution without BOTH `--confirm-paid-run` AND active `HF_JOB_ID`, and block staging under workspace ledger trees.
  - Per-family and aggregate hard budget caps verified exact: `Core-8F = 1439/40 = $35.975 <= $36.00`, `Full-10 = 228/5 = $45.60 <= $46.00 <= $60.00`.
  - All `6/6` empirically falsified quantizer operators banned fail-closed; upstream licenses inherited verbatim (including `OpenMDW-1.1` for Nemotron-3.5).
  - Emits exact `SHA256SUMS`, NVML energy telemetry (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`, verbatim hardware/energy disclaimer), `0` internal IDs hygiene scan, and `apros`-aligned HF model cards (with fail-closed generic marketing prose rejection `APROS_PROSE_GATE_FAILED`).
  - Guaranteed `try/finally` teardown removes temp/partial archives, closes NVML, and cancels active remote jobs (`hf jobs cancel <job_id>`) on mid-batch error (verified via mocked unit tests).
- **Live `$0` `hf jobs run --dry-run` Results (`0` paid jobs launched):**
  - `python3 -B -m sili_vertical.v5_hf_packer --dry-run-all --namespace ahrazzle`: **`PASS` (`11/11` jobs `RC=0`, `total_usd=228/5`, `cap=46`)**.
  - `python3 -B -m sili_vertical.v5_hf_packer --core-only --dry-run-all --namespace ahrazzle`: **`PASS` (`8/8` jobs `RC=0`, `total_usd=1439/40`, `cap=36`)**.
  - `converged_v2_packer.py --dry-run-all --namespace ahrazzle`: **`PASS` (`11/11` jobs `RC=0`, `total_usd=228/5`, `cap=46`)**.
  - `converged_v2_packer.py --core-only --dry-run-all --namespace ahrazzle`: **`PASS` (`8/8` jobs `RC=0`, `total_usd=1439/40`, `cap=36`)**.

## 6. Hygiene & `aletheia audit-check --safety-scan` Verdicts

- Build artifacts and bytecode caches removed cleanly (`WEIGHTS=0`, `ELF=0`, `PYCACHE=0` in both the branch commit and `$HOME/Projects/expedition/scratch/track2b_v2/`).
- `aletheia audit-check --strict-ancestors --safety-scan --json` on `feat/track2b-v5-adapters` tree (`24` files): **`PASS`** (`leaks=0`, `bare_asserts=0`, `safety_findings=0`, `crlf=0`, `pycache=0`, `symlinks=0`).
- `aletheia audit-check --strict-ancestors --safety-scan --json` on `$HOME/Projects/expedition/scratch/track2b_v2` (`4` files): **`PASS`** (`leaks=0`, `bare_asserts=0`, `safety_findings=0`, `crlf=0`, `pycache=0`, `symlinks=0`).
- External prose (`README.md` on `feat/track2b-v5-adapters` and the HF model-card template in `v5_hf_packer.py` / `converged_v2_packer.py`) reviewed against the installed `apros` external-writing skill checklist.
