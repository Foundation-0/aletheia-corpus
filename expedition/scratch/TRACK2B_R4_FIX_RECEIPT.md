# Track 2B `.slqw v5` R4 Surgical Fix Receipt

- **Date (UTC):** `2026-12-05`
- **Agent:** `fix-track2b-r4` (Board `#6606`)
- **Live Cloud Spend:** `$0.00` (zero paid HF Jobs launched; host CPU/SASS verification + `$0` `hf jobs uv run --dry-run` only)
- **Git Branch & Commit SHA (`Moissanite-Labs/sili-vertical`):** `feat/track2b-v5-adapters` pushed `b2fbfe398534555c36fdc271ea66c707aaddba2d` -> **`8986f459a727245b8feb32db29441277cb008cb7`** (`origin/feat/track2b-v5-adapters` exact match; `4 files changed, +1272 / -799`; `lean/` & `csrc/` `0` diffs)
- **Worktree Isolation:** Executed in isolated worktree `/tmp/wt_track2b_r4`, then removed and pruned (`WT_GONE=1`). `$HOME/Projects/expedition/repos/sili-vertical` remained clean and untouched on `main @ d092a47bb4f4dd3ab76f980815afc452d8e2fa96` (`MAIN_DIRTY=0`).

---

## 1. Exact Closure Matrix (`2/2 P1 + 6/6 P2 = 8/8 CLOSED`)

| ID | Severity | Audit Finding Summary | Exact Closure Implemented (Both `sili-vertical` & `scratch/track2b_v2/`) | Verification Proof |
| :--- | :---: | :--- | :--- | :--- |
| **P1-1** | P1 | Stage-2 `--live-eval-lora` (`$6.00` H200) evaluated an invented rolling-mean SiLU surrogate yet published `"real_heldout_text_lm"` NLL/PPL & unwired `lm_head` LoRA | Deleted the rolling-mean SiLU surrogate (`_STAGE2_HELDOUT_CORPUS_SPLITS`, `_causal_lm_logits`, `_run_lora_recovery_and_nll_eval`, `--live-eval-lora`) completely. Moved Stage-2 (`siliqwen4_v2_b2pro`) to **`cpu-basic`** (`$0.01/hr`, `60m = $0.01`, saving `$5.99` exact) running `--live-stage2-verify --device cpu` (`run_live_stage2_verify`): streaming `.slqw v5` verification, manifest integrity audit, `SHA256SUMS` parity, honest zero-shot dequantization SQNR vs pinned upstream BF16/FP32 reference weights (`_run_zeroshot_dequant_sqnr_verify`, fail-closed `STAGE2_UPSTREAM_REF_UNAVAILABLE`), and `P0-2`-safe staging-to-target Hub promotion. `stage2_verify_receipt.json`, `README.md`, and all `10/10` `apros`-compliant HF model cards explicitly mark `real_causal_lm_nll_ppl_status = "NOT_RUN_IN_STAGE2"` and `lora_k1_recovery_status = "NOT_RUN_IN_STAGE2"` (deferred to dedicated full-model `transformers`/`Slqw4NativeRuntime` Stage-3). | Both packers + Torch `[320, 320]` verified `stage2_mode == "cpu_verify_sqnr_promote"`, `stage2_hardware_flavor == "cpu-basic"`, finite zero-shot dequant SQNR, zero `lora_k1_recovery.safetensors`, `NOT_RUN_IN_STAGE2` in receipts & `10/10` cards, `P0-2` abort preservation intact, and `$0` `4/4` `hf jobs uv run --dry-run` `38/38 RC=0` emitting `--flavor cpu-basic --timeout 60m ... --live-stage2-verify --device cpu`. |
| **P1-2** | P1 | Per-shard scale loading dropped cross-shard companion scales (`_scale`, `_scale_inv`, `_scales`, `_amax`, `_scale_2`, `_outer_scale_denominator`) and silently cast companion-less `U8` weights to FP32 | Added `resolve_local_shards_with_index` and `CrossShardScaleResolver` using full `model.safetensors.index.json` `weight_map` across both packers: resolves cross-shard companions in BOTH directions (weight in shard `i`, scale in shard `j`, and reverse prefetch when scale shard precedes weight shard) via safe HF cache symlink containment inside `blobs/` + immediate remote shard eviction in `finally:`, verifies every deferred cross-shard scale is consumed (`UNCONSUMED_WEIGHT_SCALE`), fails closed `ST_SCALE_COMPANION_CROSS_SHARD` when cross-shard companions lack a fetcher, broadened `_RX_WEIGHT_SCALE_COMPANION` (`_proj` + `scales`), and rejects companion-less 2D/3D/4D `U8` weights fail-closed (`UNSCALED_U8_WEIGHT`). | Synthetic 2-shard `model.safetensors.index.json` tests (both stdlib & Torch, both local `--model-dir` and remote HF cache `blobs/`+`snapshots/` symlinks) proved exact dequant & payload SHA-256 parity vs single-shard reference across FP8 2-D `scale_inv`, MXFP4 `_blocks`/`_scales`, NVFP4 `_scale`/`_amax`/`_outer_scale_denominator`, and reverse-order scale-in-shard-1 (`cross_shard_scales_resolved=6`, `evicted_remote_shards>=3`, `0` leaked blobs), plus fail-closed `ST_SCALE_COMPANION_CROSS_SHARD`, `UNSCALED_U8_WEIGHT`, and cross-shard `UNCONSUMED_WEIGHT_SCALE`. |
| **P2-1** | P2 | Serialized `hf_jobs_staging_plan.json` uses `$HOME/...` placeholders requiring expansion before `subprocess.run(argv)` | Added `expand_plan_command_argv()` (shell-free `$HOME`/`${HOME}` expansion wired into `launch_hf_jobs_batch`) and explicit `command_argv_mode` (`"portable_home_template"` vs `"resolved_absolute_argv"`) + `portable_home_note` in `--plan-hf-jobs` output. | Verified `expand_plan_command_argv` and regenerated `hf_jobs_staging_plan.json` (`schema: track2b_hf_jobs_plan.v4`, `command_argv_mode: portable_home_template`). |
| **P2-2** | P2 | Stage-1 `run_live_pack` defaulted `cleanup_staging_repo_on_error=True`, risking deletion of `staging_repo` after a timeout/network error mid-`upload_folder` | Defaulted `cleanup_staging_repo_on_error=False` and added `upload_started` guard so `finally:` NEVER deletes `staging_repo` once `upload_folder` starts (recording `preserved_staging_repo_after_upload_start:<repo>`). | Simulated `HTTP 502` / timeout inside Stage-1 `upload_folder` with `cleanup_staging_repo_on_error=True` preserved `staging_repo` intact in both packers. |
| **P2-3** | P2 | `extract_config_arch_fields` fell back to dense `intermediate_size` before `spec.moe_intermediate_size` on hybrid MoE configs | Reordered fallback to prefer explicit `spec.moe_intermediate_size > 0` before dense `intermediate_size` when `moe_intermediate_size`/`expert_intermediate_size` are absent from `config.json`. | Verified hybrid MoE config with `intermediate_size=8192` and no `moe_intermediate_size` returns `512` (not `8192`) for `siliqwen4_v2_b2pro`. |
| **P2-4** | P2 | Harden `_STRIP_PREFIXES` for nested vision/MTP layouts | Expanded `_STRIP_PREFIXES` (`20 -> 22` identical prefixes across both packers) adding `model.language_model.vision_tower.` and `mtp_head.`. | Verified both new prefixes strip cleanly (`stripped_tensors == 9` in both suites). |
| **P2-5** | P2 | Stage-2 checked `import torch` without verifying `import safetensors` | Added unified `_can_use_torch_safetensors(prefer_torch)` checking BOTH `torch` and `safetensors` in `_iter_safetensors_streaming` and Stage-2 SQNR verify. | Simulated `sys.modules["safetensors"] = None` in both suites; `_can_use_torch_safetensors(True)` returned `False` and Stage-2 fell back cleanly to `stdlib_cpu` (`PASS`). |
| **P2-6** | P2 | Golden NVFP4 `outer_denom=2688.0 + amax` vs `ModelOpt scale_2` test + runtime LoRA target contract matching `Slqw4NativeRuntime._linear_packed` | Added fail-closed `LORA_UNSUPPORTED_TARGET` guard in `Slqw4NativeRuntime._load_lora_sidecar` rejecting `lm_head.weight` / `embed_tokens.weight` / PLE tables, added matching `validate_lora_sidecar_contract()` in both packers, and added golden synthetic NVFP4 numeric parity test (`outer_denom=2688.0, amax=0.12112` vs `scale_2=0.12112/2688.0`). | Verified exact `<= 1e-6` NVFP4 analytical parity (`Inkling == ModelOpt == 1.0/6.0 * FP8[0x58] * 0.12112 / 2688.0`), `Slqw4NativeRuntime` rejecting `lm_head.weight.lora_A` (`LORA_UNSUPPORTED_TARGET`), and `validate_lora_sidecar_contract` rejecting `lm_head` & `embed_tokens`. |

---

## 2. Updated Exact Timeout-Inclusive HF Jobs Budget Table (`-$5.99` Savings!)

| Tier | Paid Specs | Families Covered | `rtx-pro-6000` hrs (`$2.75/hr`) | `cpu-basic` hrs (`$0.01/hr`) | `h200` hrs (`$5.00/hr`) | Exact Cost (`Fraction`) | Rounded USD | Tier Cap |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| **Core-8F** (7 core + `$0` Inkling-2-Mini reuse) | `7` (`8` jobs) | `8` | `109/10` (`10.90h`) | `1` (`1.00h`) | `0` | **`5997/200`** (`$29.985`) | **`$29.99`** | **`<= $29.99`** |
| **Full-10** (all 10 Phase-1 specs) | `10` (`11` jobs) | `8` | `72/5` (`14.40h`) | `1` (`1.00h`) | `0` | **`3961/100`** (`$39.610`) | **`$39.61`** | **`<= $39.61`** |
| **Core-8F Net Reuse** (`SilInkling-2.0` + `SiliGoedel-V3` reused) | `6` (`7` jobs) | `8` | `91/10` (`9.10h`) | `1` (`1.00h`) | `0` | **`5007/200`** (`$25.035`) | **`$25.04`** | **`<= $29.99`** |

---

## 3. Host Verification Ledger (`$0.00`)

- **C11 ASan + UBSan (`make clean && make test-cpu`):** `PASS: test_sili_vertical (slqw v4/v5 + neg controls + E8/D4/GL128/packed_q5 + A1..A4 + Center-2)`, **`SAN_STDERR_BYTES=0`**.
- **CUDA SASS Audit (`make sass-audit`):** `PASS: sass-audit verified LDL=0 / STL=0 on sm_86` (**`26/26 <= 48` regs**, `0 B` stack/spill).
- **`3x -I` Bit-Exact Determinism (`-I -B`, `-I -O -B`, `-I -B -W error`, `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`):**
  - `sili-vertical` bare `/usr/bin/python3` (`62` v5 R5 controls): `2a5e3d4b395e274fa4fc13b9eb2e41818216ab8408996d10ff402addb62a554a` (`3/3` identical)
  - `sili-vertical` venv PyTorch (`62` v5 R5 controls + e2e runtime + Torch Stage-2 SQNR + Torch cross-shard): `42e51e6e5bf2e57071187b65f4ab2d48c4ac82755d4bdd4cc90f422c47975344` (`3/3` identical)
  - `track2b_v2` bare `/usr/bin/python3` (`51/51` R5 controls + `--require-cross-parse`): `8701d991420008331587d880d8ec5411f780fe9d0280e0f9ed6773344284b0bc` (`3/3` identical, exact match to `selftest_receipt.json`)
  - `track2b_v2` venv PyTorch (`51/51` R5 controls + Torch cross-shard parity): `fcb4db3caba5d7f045d432aa666179c71598c3044a52143901e7b0f08628dcfa` (`3/3` identical)
  - Solo standalone copy of `converged_v2_packer.py` (no `converged_v2_registry.py`): `PASS` (`51/51` R5, `CORE=5997/200`, `ALL=3961/100`, `payload_sha256: ab79d132680af526...`).
- **Live `$0` `4/4` `hf jobs uv run --dry-run` Matrices (from `/tmp` CWD):**
  - `v5_hf_packer.py --dry-run-all --namespace ahrazzle`: `PASS` (`11/11`, `3961/100`, cap `3961/100`)
  - `v5_hf_packer.py --core-only --dry-run-all --namespace M-Labs`: `PASS` (`8/8`, `5997/200`, cap `2999/100`)
  - `converged_v2_packer.py --dry-run-all --namespace ahrazzle`: `PASS` (`11/11`, `3961/100`, cap `3961/100`)
  - `converged_v2_packer.py --core-only --dry-run-all --namespace M-Labs`: `PASS` (`8/8`, `5997/200`, cap `2999/100`)
- **Hygiene, `apros`, & `aletheia audit-check`:**
  - `sili-vertical` worktree: **`PASS`** (`24` files, `leaks=0`, `bare_asserts=0`, `safety_findings=0`, `crlf=0`, `WEIGHTS=0`, `ELF=0`, `PYCACHE=0`, `SYMLINKS=0`)
  - `$HOME/Projects/expedition/scratch/track2b_v2/`: **`PASS`** (`--strict-ancestors`, `4` files, `leaks=0`, `bare_asserts=0`, `safety_findings=0`, `crlf=0`, `WEIGHTS=0`, `ELF=0`, `PYCACHE=0`, `SYMLINKS=0`)
  - All `10/10` rendered HF model cards + `README.md`: **`PASS`** (`NOT_RUN_IN_STAGE2` present, `0` leaks, `0` internal IDs, `apros_prose_clean=True`).

---

## 4. Artifact Checksums

- `Moissanite-Labs/sili-vertical` (`feat/track2b-v5-adapters`): **`8986f459a727245b8feb32db29441277cb008cb7`**
- `$HOME/Projects/expedition/scratch/track2b_v2/converged_v2_packer.py`: `9005a5fe4b08406a6722442c4058e5a5d17c234e2bd3ae95d40311792ddcaf37`
- `$HOME/Projects/expedition/scratch/track2b_v2/converged_v2_registry.py`: `b140a6b5c31f2230b40d3c4e1e48ef5194f7478b41cc6fff11aa1d8a9aa3a642`
- `$HOME/Projects/expedition/scratch/track2b_v2/hf_jobs_staging_plan.json`: `1aa4ca1f397a3b3d30c11fdb4ebb91c5ed2d0c414fe2244aa6147fee49830cff`
- `$HOME/Projects/expedition/scratch/track2b_v2/selftest_receipt.json`: `8701d991420008331587d880d8ec5411f780fe9d0280e0f9ed6773344284b0bc`
