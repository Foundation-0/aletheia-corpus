# Track 2B v5 Hotfix R2 Verification Receipt

- **Agent:** `track2b-v5-hotfix-r2` (board `#6548`)
- **Timestamp (UTC):** `2026-12-05T10:19Z`
- **Live Cloud Spend:** `$0.00` (zero paid HF Jobs launched; all verification via `$0` `--dry-run`, mocked runners, C11 ASan+UBSan, sm_86 SASS audit, and local RTX 3080 guarded CUDA parity)
- **Repository:** `Moissanite-Labs/sili-vertical`
  - **Branch pushed:** `feat/track2b-v5-adapters` (`a1b6bcb` -> `9772c2666c159eb4686de00bfd1ab675a07bede6`)
  - **Remote verified (`git ls-remote`):** `9772c2666c159eb4686de00bfd1ab675a07bede6`
  - **Diffstat:** `10 files changed, 3137 insertions(+), 364 deletions(-)` (`lean/` untouched)
  - **Main checkout isolation:** `repos/sili-vertical` remained untouched on `main @ d092a47bb4f4dd3ab76f980815afc452d8e2fa96` (`0` dirty files); temporary worktree removed & pruned (`git worktree list` shows `main` only).
- **Staging Suite (`scratch/track2b_v2/`):**
  - `converged_v2_packer.py`: `7edff9b5bdf44e8d03aae6ee43aabbfe05b31e5da85df131ec351d261df3b8b9`
  - `converged_v2_registry.py`: `8c90343c9cc3938949a3d905f708edfff093e1c684203d9964dbb92b787c29a3`
  - `hf_jobs_staging_plan.json`: `453503eae51040ed29272cd36182593596cf4c1b4017b795185af829dd653da6`
  - `selftest_receipt.json`: `7be718b08e040cc7b6080ecc0c892cff1dfb4e3c9c90e0f5a913d6201afdad82`

---

## 1. R1 Blinded Audit Closure Matrix (`5/5 P0 + 8/8 P1 + 7/7 P2 = 20/20 CLOSED`)

### P0 Closures (`5/5`)
| ID | R1 Defect | R2 Closure & Verified Artifacts |
| --- | --- | --- |
| **P0-1** | Broken HF Jobs CLI (`hf jobs run ...` missing UV bootstrap, unparseable job IDs, Click swallowing `--namespace`, silent `TimeoutExpired`) | Rewrote both `src/sili_vertical/v5_hf_packer.py` and `scratch/track2b_v2/converged_v2_packer.py` as self-contained PEP 723 `# /// script` UV payloads (standalone fallback verified via `/tmp/` copy). Launch via `hf jobs uv run --detach [--dry-run \| --format json] --flavor ... --timeout ... --namespace ... --name ... --secrets HF_TOKEN -- <script> <args>`. Added `parse_hf_job_id` (JSON `{"id"}`, `id:`, URL, bare ID, `job_id=`), `hf jobs inspect --format json --namespace <ns> <jid>` polling, explicit `TimeoutExpired` handling, and `hf jobs cancel --namespace <ns> <jid>`. Live `$0` `hf jobs uv run --dry-run`: `11/11` (`ahrazzle`, Full-10) & `8/8` (`M-Labs`, Core-8F) `RC=0` on both packers with `--namespace M-Labs` preserved verbatim after `--`. |
| **P0-2** | Ephemeral Stage-1 -> Stage-2 handoff (`/outputs/...` lost between containers) | Stage 1 uploads staging directory to private Hub staging repo (`create_repo(..., private=True)` + `upload_folder`). Stage 2 runs in a fresh directory, downloads from staging repo (`snapshot_download(..., revision=staging_revision)`), verifies `SHA256SUMS` + `.slqw`, uploads final artifacts to `target_repo`, and cleans up via `delete_repo(staging_repo)` on completion or abort. Verified end-to-end with mocked Hub client (`MockHub`) in both test suites. |
| **P0-3** | Whole-file RAM caps (`512/64 MiB`) and O(model) memory reads/writes | Removed `512/64 MiB` limits (`MAX_SAFETENSORS_SHARD_BYTES = 64 GiB`, `MAX_SLQW_ARCHIVE_BYTES = 32 GiB`). Implemented shard-by-shard streaming safetensors reader (`safetensors.safe_open` with `get_slice` + stdlib `os.pread` chunked fallback), direct-to-disk `.payload.tmp` streaming assembly (`write_slqw5_from_payload_file_py`), incremental IEEE CRC-32, streaming `verify_slqw_file_streaming`, and chunked `_sha256_file_streaming`. |
| **P0-4** | Scalar pure-Python packer ~10-40x too slow for 14B-35B models | Implemented batched vectorized PyTorch/CUDA GPU quantizer `pack_tensor_vectorized_torch` covering all 5 codecs (`D4_SHIFT256_H64`, `D4_4D4STAR_H64`, `D4_SHIFT256_H128`, `E8_H64`, `MXFP8_G32`) with deterministic scalar fallback. Verified **100% bit-exact (`0` byte diffs, `max_dq_diff = 0.00e+00`)** against scalar oracle across all 5 codecs (`VECTORIZED_PACKER_BIT_EXACT_PARITY: 5/5 True`) and **78.9x faster on CPU alone** (`1.64M w/s` vs `20.7k w/s`). |
| **P0-5** | Unpriced `+15m`/`+20m` timeout slack exceeding `$36`/`$46` budget caps | Eliminated all unpriced timeout buffer. `spec_stage_timeout_minutes` now equals the exact priced duration (`60m..108m`). Exact timeout-inclusive pricing verified: **Core-8F = `1439/40` (`$35.975 <= $36`)**, **Full-10 = `228/5` (`$45.60 <= $46`)**. |

### P1 Closures (`8/8`)
| ID | R1 Defect | R2 Closure & Verified Artifacts |
| --- | --- | --- |
| **P1-1** | Missing upstream safetensors formats (`F8_E4M3`, `MXFP4`, `NVFP4`, `I64`), 3-D MoE tensors falling back to FP32, duplicate shards, `text_config`/`list[int]` `eos_token_id` | Added full upstream format decoding (`F32`, `F16`, `BF16`, `I64`, `F8_E4M3` + `*_scale_inv` incl. 0-D scalar, `U8` MXFP4 `*_blocks`+`*_scales` UE8M0, `U8` NVFP4 `*_weight`+`*_weight_scale`+`*_outer_scale_denominator`), 3-D `[E, out, in]` MoE per-expert slicing quantized with `codec_moe`, `model.safetensors.index.json` authoritative shard dedup (skips `consolidated*.safetensors` & `mtp.safetensors`), and `text_config` / `list[int]` `eos_token_id` normalization. Verified in synthetic multi-format live-pack test (`7` packed tensors, `1` stripped vision tensor, `I64` exact roundtrip, MoE experts quantized as `D4_SHIFT256_H64`). |
| **P1-2** | Truncated 12-char `pinned_sha` (3/10 returned `RevisionNotFoundError`) | Probed all 10 upstream Hub repos read-only via `HfApi().model_info` and updated all 10 `pinned_sha` entries to exact live 40-char commit SHAs in both `v5_hf_packer.py` and `converged_v2_registry.py`. |
| **P1-3** | Stage-2 `--live-eval-lora` was a checksum-only stub | Implemented `_run_lora_recovery_and_nll_eval`: compares quantized vs dequantized matrices, fits K=1 rank-r LoRA recovery adapters (`lora_k1_recovery.safetensors`), computes held-out NLL/perplexity before vs after with honest validation gate (`kept_by_val_gate`), and writes `stage2_eval_receipt.json`. Verified `final_eval_nll <= zeroshot_quant_eval_nll` on mock Stage-2 run. |
| **P1-4** | Mamba-2 non-atomic mid-loop state mutation & inconsistent error priority | Upgraded C11 (`csrc/quant_kernels.c`), CUDA (`csrc/quant_kernels.cu` two-pass `commit=0` dry-run + `commit=1` atomic commit at `48` regs / `0` spill!), and Python (`src/sili_vertical/codecs_ref.py`). Input finiteness validated first so `-18` (`SV_ERR_NAN_INPUT`) deterministically beats `-19` (`SV_ERR_UNSTABLE_DECAY`) across C11/CUDA/Python, with zero state/output mutation on any failure (tested with Council repro `x=[1, 1e30]`, `b=[1, 1e20]`). |
| **P1-5** | `native_bridge.nvfp4_gqa_v5_decode_cpu` missing pointer/dimension validation | Added strict `require_exact_int`, sign/dimension checks (`hd <= 1024`, `start_pos >= 0`, `seq_len > 0`, `kv_ring_cap >= 0`, `seq_len <= kv_ring_cap`), and minimum byte/element buffer-length checks on all 7 buffers + pre-`sqrt` dim checks on CUDA devptr wrapper (`src/sili_vertical/native_bridge.py`). |
| **P1-6** | `slqw4_native_runtime.py` & `README.md` unaligned with `.slqw v5` | Wired `parse_slqw_header_py` + A4 codecs (`D4_4D4STAR_H64`, `D4_SHIFT256_H128`) into `reference_greedy_decode_slqw4_py`, tracked `slqw_version`/`v5_ext` + A4 scale validation in `Slqw4NativeRuntime`, added universal `Slqw5ArchiveLoader` (C11 mmap + routing + dequant across all 10 families & all codecs), emitted `"architecture"` & `"v5_ext"` from `write_slqw5_archive_py`, and revised `README.md` (verified clean under `apros` prose gate). |
| **P1-7** | `converged_v2_packer.py` used placeholder NVFP4 LUT (`0.5..8.0`) | Replaced with exact production `uE5M3` LUT bit-exact against `sili_vertical.codecs_ref.nvfp4_pack_py` (cross-verified in `--cpu-selftest --require-cross-parse`, `ue5m3=True`, `kbias error_ratio=6.55`). |
| **P1-8** | CLI missing `--live-batch`/`--family` & `--dry-run` mixed into live plan | Added `--live-pack`, `--live-eval-lora`, `--live-batch core8\|full10`, `--family <name>` alias resolution (`resolve_slug_or_family`), and separated `dry_run_commands` vs `live_commands` (strictly zero `--dry-run` in `live_commands`) in `--plan-hf-jobs` across both packers. |

### P2 Closures (`7/7`)
| ID | R1 Defect | R2 Closure & Verified Artifacts |
| --- | --- | --- |
| **P2-1** | `SV_ATTN_MASK_VALID = 0x3FU` allowed undefined bit 5 (`0x20`) | Tightened to `0x1FU` (`0x1F`) across `csrc/sili_vertical.h`, `codecs_ref.py`, `v5_hf_packer.py`, and `converged_v2_packer.py`; verified `0x20` fails closed in C11 ASan and Python R5. |
| **P2-2** | `n_ssm_layers` and `ATTN_MASK_NOPE` inconsistent across packers | Unified `build_v5_routing_fields` with explicit `spec.n_ssm_layers` and `ATTN_MASK_NOPE` on `Muse-Glimmer` across `v5_hf_packer.py`, `converged_v2_registry.py`, and `converged_v2_packer.py`. |
| **P2-3** | `kv_ring_cap > 0 && seq_len > kv_ring_cap` silent wrap/OOB | Rejected fail-closed (`SV_ERR_INVALID_ARG = -1` / `A3_RING_OVERFLOW`) across C11 (`quant_kernels.c`), CUDA (`quant_kernels.cu`), `native_bridge.py`, and `codecs_ref.py`. |
| **P2-4** | Missing `SIZE_MAX` byte-size overflow guards in A4 CPU helpers | Added `SIZE_MAX` guards (`K`, `B*K`, `n_grp * 25`, `n_grp * 33`, `M * row_bytes`) in `csrc/quant_kernels.c` + C11 ASan regression tests. |
| **P2-5** | `NOTICE_UPSTREAM_LICENSE.txt` checked pre-write; missing `ST_LEN` guard | Verified `notice_path.is_file()` post-write and enforced `ST_LEN` exact header-length bounds check in both packers. |
| **P2-6** | Missing Mamba-2 `acc`/`ov` and GQA v5 `kbias_dot`/logit/exp/denom finiteness guards | Enforced finiteness checks returning `-18` (`SV_ERR_NAN_INPUT`) across C11, CUDA, and Python; tested in C11 ASan, Python CPU R5, and CUDA R5 (`a2_overflow`, `a3_logit_overflow`). |
| **P2-7** | Hardcoded cross-parse path / silent skip in `converged_v2_packer.py` | Added `--sili-vertical-src` override and `--require-cross-parse` fail-closed flag; verified in `3x -I` bare + venv selftest. |

---

## 2. Live 40-Char Upstream Hub Commit SHAs (Verified Read-Only)

| Slug | Upstream Repo | Verified 40-char `pinned_sha` |
| --- | --- | --- |
| `siliqwen4_v2_b2pro` | `Qwen/Qwen4-35B-A3B` | `849378c8db0d4537b7c6731738147378729d8920` |
| `siligemma4_31b_v2` | `google/gemma-4-31B-it` | `842da3794eaa0b77d5f08bae87a17459d91ff475` |
| `siligemma4_26b_a4b_v2` | `google/gemma-4-26B-A4B-it` | `4d7ae4984b7db7de8f8457170b3f1a419ee76d52` |
| `silinemotron35_30b_v2` | `nvidia/NVIDIA-Nemotron-3.5-Lightning-30B-A3B-BF16` | `a9904d24bcc1d289a1950fa9d2b978c47cf903b9` |
| `siligptoss_20b_v2` | `openai/gpt-oss-20b` | `6cee5e81ee83917806bbde320786a8fb61efebee` |
| `silimistral_24b_v2` | `mistralai/Devstral-Small-2-24B-Instruct-2512` | `d9ff3a2e073c5593f4d4fef4513eb067e862839f` |
| `silimistral_14b_v2` | `mistralai/Ministral-3-14B-Reasoning-2512` | `5d85865c0abc856c74b7e34088d66660f3d6db40` |
| `silimuse_30b_v2` | `meta-models/Muse-Glimmer-30B` | `1297fd7dfeac4598948a5d15886968435c81c2b7` |
| `siliinkling2_mini_v2` | `thinkingmachines/Inkling-2-Mini` | `fcd43a4241eb71e9f56f5f4d4bb125438cc613d9` |
| `siligoedel_v3_v2` | `PrincetonPLI/Goedel-Prover-V3` | `a3c768ef80fa584bee63777bc68eecaf6c0858ca` |

---

## 3. Host Verification Evidence (`$0.00` Live Spend)

### 3.1 C11 ASan + UBSan (`make test-cpu`)
- Command: `make clean && make test-cpu` (`-std=c11 -Wall -Wextra -Werror -fsanitize=address,undefined -fno-sanitize-recover=all`)
- Result: **`PASS: test_sili_vertical (slqw v4/v5 + neg controls + E8/D4/GL128/packed_q5 + A1..A4 + Center-2)`**
- `SAN_STDERR_BYTES = 0`

### 3.2 `sm_86` SASS & Register Audit (`make sass-audit`)
- Result: **`PASS: sass-audit verified LDL=0 / STL=0 on sm_86`**
- **Kernels verified:** **`26/26 <= 48` registers**, **`0` bytes stack frame**, **`0` spill stores**, **`0` spill loads**, **`LDL=0`**, **`STL=0`**, **`MAX_REGS=48`**, **`BAD_COUNT=0`**:
  - `k_gemv_d4_shift256_h128_xrot_batched`: 48 regs | `k_gemv_d4_4d4star_xrot_batched`: 48 regs | `k_nvfp4_gqa_v5_decode_dev`: 34 regs | `k_mamba2_recurrent_step`: 48 regs | `k_logit_softcap`: 18 regs | `k_clamped_swiglu`: 18 regs | `k_relu2`: 10 regs | `k_geglu_mul`: 14 regs | `k_nvfp4_gqa_decode_dev`: 34 regs | `k_nvfp4_pack_dev`: 24 regs | `k_moe_hot_down_accum_d4`: 48 regs | `k_moe_hot_gate_up_d4`: 48 regs | `k_gdn_recurrent_step`: 48 regs | `k_rope_apply_bh`: 22 regs | `k_silu_mul_chunked`: 20 regs | `k_silu_mul`: 16 regs | `k_rms_norm`: 28 regs | `k_gemv_mxfp8_g32_batched`: 48 regs | `k_gemv_e8_xvec_batched`: 47 regs | `k_gemv_d4_shift256_xrot_batched`: 48 regs | `k_soak_fma`: 11 regs | `k_nvfp4_sparse_gqa_attn`: 34 regs | `k_gemv_e8_xvec`: 47 regs | `k_gemv_d4_shift256_xrot`: 48 regs | `k_gl128`: 40 regs | `k_fwht64`: 15 regs.

### 3.3 Guarded Short CUDA Parity (`RTX 3080 Laptop GPU`, `sm_86`)
- Guard: `host_resource_guard.py --min-mem-gib 4 --require-gpu-idle --timeout-seconds 60 --exec -- ... tests/test_sili_vertical.py --cuda-parity`
- Output SHA-256: `c2aa36749fe09f8e913a3e310f8068895b9d6042a167ad2da39c1398c72fdbff`
- **CUDA Adapter Parity (all `<= 1e-4`):**
  - A1: `geglu=2.81e-6`, `relu2=8.80e-6`, `clamped_swiglu=5.19e-6`, `softcap=1.05e-6`
  - A2: `mamba2_64step=2.0e-8` (fail-closed: `a2_atomic_nan=-18`, `a2_overflow=-18`, `a2_priority_nan_over_decay=-18`, `a2_unstable=-19`)
  - A3: `k_eq_v=3.0e-8`, `swa_kbias_sink=1.2e-7` (fail-closed: `a3_logit_overflow=-18`, `a3_nan_scale=-17`, `a3_ring_overflow=A3_RING_OVERFLOW`)
  - A4: `d4_4d4star=4.8e-7`, `d4_shift256_h128=6.0e-7` (fail-closed: `a4_d4star_nan_scale=-17`, `a4_d4h128_nan_scale=-17`)
- **Vectorized PyTorch Quantizer Parity:** `5/5` bit-exact `True` (`D4_SHIFT256_H64`, `D4_4D4STAR_H64`, `D4_SHIFT256_H128`, `E8_H64`, `MXFP8_G32`).
- **E2E `.slqw` Runtime Parity:** CPU `100.0%` token match (`max_abs_err=8.965e-5`), CUDA `100.0%` token match (`max_abs_err=8.297e-5`), `2x` deterministic, LoRA E2E `7.582e-5`.
- **VRAM Cleanup:** `post_teardown_vram_bytes = 0` across all CUDA suites; post-exit `nvidia-smi` memory used = **`2 MiB`** (`< 50 MiB`).

### 3.4 `3x -I` Bit-Exact Determinism (`-I -B`, `-I -O -B`, `-I -B -W error`)
- **`tests/test_sili_vertical.py` (bare `/usr/bin/python3`, `CUDA_VISIBLE_DEVICES=""`):**
  - `3/3` byte-identical SHA-256: `3c1df88e868cf141ea8a5af139b8e1f3419d4e613a8c6fe2b9ac90ccd1e3a84c`
- **`tests/test_sili_vertical.py` (venv `aletheia-gpu/bin/python3`, `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`):**
  - `3/3` byte-identical SHA-256: `e725c5f5ae77afef54ccb7a3c5bfa1f06ebd1fc97e43bb4b95e3cd2f0260f55e`
- **`converged_v2_packer.py --cpu-selftest --require-cross-parse` (bare + venv, `6/6` byte-identical):**
  - `6/6` byte-identical SHA-256: `7be718b08e040cc7b6080ecc0c892cff1dfb4e3c9c90e0f5a913d6201afdad82` (matches `selftest_receipt.json`).
- **R5 Negative Controls Verified:** `31` core R5 + `46` v5 R5 + `10` CUDA v5 fail-closed + `9` manifest R5 + `26` CUDA R2 regressions + `36` converged_v2 R5 = **`158` fail-closed negative control checks PASS**.

### 3.5 Live `$0` `hf jobs uv run --dry-run` Verification
- `v5_hf_packer.py --dry-run-all --namespace ahrazzle`: **`PASS`** (`11/11` `RC=0`, `228/5 = $45.60 <= $46`, `live_spend=$0`).
- `v5_hf_packer.py --core-only --dry-run-all --namespace M-Labs`: **`PASS`** (`8/8` `RC=0`, `1439/40 = $35.975 <= $36`, `--namespace M-Labs` preserved verbatim after `--`).
- `converged_v2_packer.py --dry-run-all --namespace ahrazzle`: **`PASS`** (`11/11` `RC=0`, `228/5 = $45.60 <= $46`).
- `converged_v2_packer.py --core-only --dry-run-all --namespace M-Labs`: **`PASS`** (`8/8` `RC=0`, `1439/40 = $35.975 <= $36`).

### 3.6 Hygiene, `apros` Prose Gate & `aletheia audit-check`
- Post-`make clean` hygiene on both trees: `WEIGHTS=0`, `ELF=0`, `PYCACHE=0`.
- `aletheia audit-check --strict-ancestors --safety-scan --include-host-hygiene --json`:
  - `feat/track2b-v5-adapters` worktree (`24` files / `25` safety-scanned): **`PASS`** (`leaks=0`, `bare_asserts=0`, `safety_findings=0`, `crlf=0`, `pycache=0`, `symlinks=0`, `ancestor_permissions=PASS`).
  - `scratch/track2b_v2/` (`4` files): **`PASS`** (`leaks=0`, `bare_asserts=0`, `safety_findings=0`, `crlf=0`, `pycache=0`, `symlinks=0`, `ancestor_permissions=PASS`).
- `apros` prose + leak gate verified **`PASS`** on `README.md` (`12,643 B`) and all `10/10` rendered HF model cards (pinned 40-char SHAs, inherited licenses, verbatim `UNCONTROLLED_LAPTOP_NOT_CLAIMED` energy disclaimer, zero slop/leaks).
