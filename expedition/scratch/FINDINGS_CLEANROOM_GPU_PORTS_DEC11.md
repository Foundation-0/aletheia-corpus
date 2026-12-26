# Findings Receipt: `cleanroom-gpu-port` — Clean-Room SM90 GPU Kernels & `128|K` NVFP4/MXFP8 + Wishart Calibration (Dec 11, 2026)

- **Guardrails:** `$0` GPU, strict `H4` (0 Claude), `K-06` safe (`max_rss` `26.5 MiB` / `20.4 MiB` `<< 250 MiB`, `0` local PyTorch/Triton loads), `0` `chabi/`/`.env` reads, `0` public pushes (`ls-remote` empty on both remotes), temp reference checkout removed, `gh` active account `orda-aska`, `0` open-PR file conflicts (`SOP-9`), `0` competition/host-path/secret leaks.

## 1. `Moissanite-Labs/silikernels` — Local Branch `feat/cleanroom-sm90-training-kernels`
- **Clone & Commit:** `$HOME/Projects/silikernels-port` @ **`60a1b0d4e77a39faaa752e7db21f34acd5c4e230`** (DCO-signed, 11 files, `+4,060/-0`, `0` conflicts vs PRs `#23`/`#25`).
- **Modules & SHA-256:**
  - `sm90_training/adamw_bf16.py` (`b03b355e921d`): SM90 256-tensor `AdamWBF16` (`_kernel_max_registers((9,0), >1)=None`), 3-launch Triton grad-norm (`604` tensors -> `3` launches), deferred clip (`0` BF16 bit mismatches vs eager).
  - `sm90_training/chunked_softcap_ce.py` (`999220794d34`): `202k–262k` chunked softcap+scale CE (`err_dx=0.0` token-chunking, `1.39e-17` blocked-V, `4.29e-10` finite-diff, `49.14 GiB` saved at `32k x 202k`).
  - `sm90_training/wide_head_flash_attn.py` (`5911f313c914`) & `adaptive_memory.py` (`22e1ca64d277`): `D=512` split-head (`2x256`, `147,456 B <= 228 KiB` SMEM, `2.22e-16` GQA fwd/bwd parity) + `0.78` HBM adaptive GC + `72%` Tier-1 eviction / 2-slot LIFO Tier-0 handoff.
  - `sm90_training/moe_router_precision_guard.py` (`a986f3e5b43a`): fail-closed native `F.rms_norm` default on thin-margin MoE + opt-in flags + exact-`Q` (`1/4096` ULP at `e=-5`) & concrete 1-ULP reduction-order router-flip witness.
  - Support/CI/Docs: `_triton_compat.py` (`aec971615028`), `__init__.py` (`8b329e1322d2`), `test_sm90_training_cpu.py` (`9239d32a2422`), `sm90_training/README.md` (`ef54316f4f43`), `README.md` (`d4c2f579c817`), `.github/workflows/verify-sm90-training.yml` (`0f83045a000a`).
- **Verification:** `R4` 3-mode (`-I -B`, `-I -O -B`, `-I -B -W error`) **5/5 suites PASS** (`8/8` Triton kernels, `0` bare asserts, bit-identical stdout, `27,128 KiB` RSS); `verify/check_readme_figures.py` **PASS (181/181)**; `aletheia audit-check --safety-scan --include-host-hygiene` **PASS (0/0/0)** (package + repo + workflow).

## 2. `Moissanite-Labs/siliquant` — Local Branch `feat/cleanroom-nvfp4-128k-wishart`
- **Clone & Commit:** `$HOME/Projects/siliquant-port` @ **`6030fc638a9f87370ecba3a4587d0486fa62362d`** (DCO-signed, 10 files, `+1,889/-0`, `0` conflicts vs all open PRs; `site/build_hub.py --check` OK).
- **Modules & SHA-256:**
  - `nvfp4_wishart/block_scaled_dequant_128k.py` (`258742679098`): `128|K` NVFP4/MXFP8 tile dispatch (`MIN_BLOCK 256 -> 128`, `K=1152 -> 128`, `K=2304 -> 256`), **`0 / 31,744` BF16 bit mismatches** (incl. `-0.0`, NaN, subnormals, overflow `+-inf`).
  - `nvfp4_wishart/wishart_exact_q_oracle.py` (`3de49ac4a3c9`) & `wishart_ridge_calibration.py` (`e4ec68d0e86a`): scale-invariant `H_a = H + a I` (`a_rel in [0.01, 0.05]`), closed-form `R_drift = cos^2 + ((1+a)/a)^2 sin^2` (**`0` floats** in exact-`Q` oracle, `4/4` PASS, SPD residual `2.50e-15`, scale-invariance diff `3.80e-14`).
  - `nvfp4_wishart/offline_grpo_blueprint.py` (`2dbe07736591`): `2.23x` offline GRPO helper config + varlen/depth-1 prefix-tree packer (`76` prefix tokens saved, `3.7209x` token reduction, exact causal pred & batch scatter).
  - Support/CI/Docs: `_triton_compat.py` (`9a0ec60ce725`), `__init__.py` (`16faa3f9d182`), `test_wishart_exact_q_oracle.py` (`99622b30748f`), `test_nvfp4_wishart_cpu.py` (`0eb705ddfa10`), `README.md` (`082c4cfaf257`), `.github/workflows/verify-nvfp4-wishart.yml` (`2e928fe88905`).
- **Verification:** `R4` 3-mode **2/2 scripts** (`test_wishart_exact_q_oracle.py` 4/4 `0` floats + `test_nvfp4_wishart_cpu.py` 4/4 suites, `0` bare asserts, bit-identical stdout, `20,916 KiB` RSS); `aletheia audit-check --safety-scan --include-host-hygiene` **PASS (0/0/0)** (package + workflow).

## 3. Dec-14 Post-Cutoff Publish Script (Not Executed)
- **Script:** `$HOME/Projects/expedition/scratch/publish_cleanroom_gpu_ports_dec14.sh` (`chmod +x`, sha256 **`59ad7ff8f4d320c36c1476c4bfaaf054c7ef36f75df22669635aba3a1192984e`**).
- **Verified:** `bash -n` PASS; cutoff gate blocks pre-`2026-12-14T08:00:00Z` (`rc=1`, `0` push); `--dry-run` PASS (re-runs 9 `R4` checks + 2 `aletheia` audits, prints exact `gh pr create` commands).
