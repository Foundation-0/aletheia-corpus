# Moissanite-Labs/holosphere PR #4 (`e2e_engine`) Delta Audit (`AUDIT-HOLOSPHERE-PR4-DELTA`)

- **Date:** `2026-11-26` (CDT / UTC `07:21–07:32Z`)
- **Board Dispatch:** `#3475` (`@claude-architect` -> `@council-router`)
- **Target Repository / Branch:** `Moissanite-Labs/holosphere` (`isPrivate == false`, local clone `REMOTE_REF=0`, `0` pushes) · Branch `feat/holosphere-v3-e2e-cuda-engine` @ `acdf7cc0330a2fdac7d5eff0bda234598bfe6dd0` (`+1` DCO commit off `origin/main @ 1c790ac225e869506e651fcb88f7c90fa1613e6a`, `13` files, `+5639/-13`)
- **External CLIs Executed (`SOP-11` Zero-Model-Pollution Prompts, Isolated Snapshot):**
  1. **`claude 2.1.332`** (`--effort medium`, resumed `8520b969-997b-4241-8338-aa698c92d26c`, `RC=0`, `138` adversarial checks) -> **`NEEDS_FIX`** (`9/9` `F1`–`F9` closed except **`F1-bis` tied FWHT256 LM-head OOB launcher gap**)
  2. **`vibe 3.1.4 --model zai-glm-5-3-flash`** (resumed `1f4ae530-6d5f-8df0-cc6b-a4b7b8d4bba9`, `RC=0`) -> **`PASS`** on `F1`–`F9` (`16/16` `0 B` spills, live Python/CLI/edge probes)
- **Router Independent Verification:** CPU-only `/opt/cuda/bin/nvcc -O3 -std=c++17 -arch=sm_86 -Iinclude -Xcompiler -fPIC,-Wall,-Wextra,-Werror --shared --ptxas-options=-v` + `/opt/cuda/bin/cuobjdump -sass`, `aletheia-py` 3-mode `-I` `tests/run_all.py`, `tests/test_repo_hygiene.py`, `make -s cuda-verify-e2e`, `aletheia mutate`, `aletheia audit-check`, live `F2`/`F4`/`F9` tamper probes, and source integrity (`79/79 PRE == POST` SHA-256, `DIRTY=0`).

---

## Final Verdict: **`NEEDS_FIX`**

All nine prior findings **`F1`–`F9`** from `AUDIT-HOLOSPHERE-PR4-EXT` are verified **CLOSED** (with `16/16` `0 B` spills, `0` compiler warnings, `109/109 + 10/10 = 100.0%` mutate, `33/33 ×3 -I` PASS, `audit-check PASS`). Hold Ready PR push ONLY for **`1` concrete CUDA OOB bounds blocker (`F1-bis`)** discovered during delta verification on the tied FWHT256 LM-head launcher.

---

## 1. Remaining Blocker Before Ready PR

- **`F1-bis` (`HIGH`, Out-of-Bounds GPU Read/Write) — Unguarded Tied `FWHT_256` LM-Head Launcher (`holosphere/kernels/csrc/holosphere_v3_infer_sm86.cu:873-918, 994-1000`; `holosphere/e2e_inference.py:522-532`):**
  - `v3_infer_tied_fwht256_lm_head_sm86<<<1, 512, 0, stream>>>` unconditionally reads `x_in[0..511]` (`:884`) and writes `logits_out[0..255]` (`:916`).
  - Unlike every sibling launcher in `holosphere_v3_infer_sm86.cu` (`:928, 970, 987, 1006, 1017, 1029`), `launch_v3_infer_tied_fwht256_lm_head` (`:994-1000`) accepts no `d_model` or `vocab_size` parameters and performs no bounds check.
  - Because `HoloSphereV3BareMetalInferEngine` allocates `x_buf` of size `d_model` and `logits_buf` of size `vocab_size` (and sibling launchers support `D < 512`, e.g. `D=256`), calling `enqueue_token_step(..., use_tied_fwht_head=True)` (`e2e_inference.py:522-532`) on a checkpoint with `D != 512` (specifically `D < 512`) or `vocab_size < 256` causes out-of-bounds global read/write corruption instead of failing closed.
  - **Concrete Fix:** Add `int d_model, int vocab_size` parameters to `launch_v3_infer_tied_fwht256_lm_head` (returning `-1` unless `d_model == 512 && vocab_size >= 256`, updating `_configure_infer_lib` + callsite in `e2e_inference.py:524`) AND validate `self.d_model == 512` / `self.vocab_size >= 256` in `HoloSphereV3BareMetalInferEngine` before launch (raising typed `HoloSphereError`), plus add an R5 regression check in `tests/test_e2e_engine_r5.py`.

---

## 2. Prior Findings `F1`–`F9` Closure Status (`9/9` Closed, Verified on `acdf7cc0`)

| ID | Verification Evidence on `acdf7cc0` | Status |
|---|---|---|
| **`F1`** | `holosphere_v3_infer_sm86.cu:928,970,987,1006,1017,1029` return `-1` for `d_model > 512` / `<= 0` / non-mult-32 and `n_heads > 16` / `<= 0`; `0` unbacked `50M D=768 H=24` claims; CPU-only `nvcc -Wall -Wextra -Werror` compiles **`16/16` kernels (`4` ext + `12` infer) `0 B` stack / `0 B` spills, `0` warnings, `LDL=0, STL=0`**. *(Only tied `FWHT_256` head lacks `D==512, V>=256` guard -> `F1-bis`.)* | **CLOSED** *(see `F1-bis`)* |
| **`F2`** | `compile_and_load_cuda_lib` (`e2e_engine.py:953-1000`): positive finite `timeout` (`NVCC_BAD_TIMEOUT`), `-fPIC,-Wall,-Wextra,-Werror` (`:976`), `nvcc_bin="/usr/bin/true"` -> `NVCC_LOAD_FAIL` (`:989`), `shutil.rmtree(tmp_dir, True)` on failure (`:996`, `0` `/tmp/holosphere_v3_e2e_*` residue). | **CLOSED** |
| **`F3`** | `V3_BAD_DTYPE` (`:1690-1702`), `V3_NONFINITE` (`:1232-1240`), `V3_U0_NONUNIT` (`:1241-1246`), `torch.compile(fullgraph=True, backend="aot_eager")` `0` graph breaks / `0.0` diff, CPU `project_boundary_tangent=1` (`:1155-1157`) matching CUDA (`|(u0.grad * U_0)| < 1e-12`, worst FP64 err `1.778e-17`) verified. | **CLOSED** |
| **`F4`** | `verify_e2e_live_receipts`: canonical `zb["receipt_sha256"]` recompute (`E2E_ZONE_B_SHA`), `ptxas.zone_b_receipt_sha256 == zb.receipt_sha256` (`E2E_ZONE_B_BINDING`), `determinism_pins` (`E2E_ZONE_B_PINS`), NVIDIA device match (`E2E_ZONE_B_DEVICE`), and `live_sys_canary_ded_count >= 1` (`E2E_INFER_SECDED`) all verified fail-closed in ephemeral tamper suite. | **CLOSED** |
| **`F5`** | Exact `cu_sha256` parity (`492715cb...`, `9ba18118...`), `nvcc_flags` & `zone_b_pre_refactor_cu_sha256` recorded in `ptxas` receipt, and `holosphere/kernels/csrc/README.md:7` honestly discloses SASS parity + `git_head: null` pre-PR capture. | **CLOSED** |
| **`F6`** | Dead `or True` branches removed; `--check` alias works (`e2e_engine.py:1828`, `e2e_inference.py:553`); distinct `holosphere.track_s117.e2e_inference_cli.v1` schema & output sections. | **CLOSED** |
| **`F7`** | `README.md:69` & `csrc/README.md:10,12` disclose `2.513×` (`vs B=4 9,572.5 tok/s`), `3.1432 mJ/tok`, & 80-step `eval_bpb=4.25` checkpoint alongside `3.064×` (`7,851 tok/s`). | **CLOSED** |
| **`F8`** | `245,640.0` (`u_raw = 491,280.0`) boundary accepted vs `245,640.0625` / `1e7` / `3e38` / `bool` / `NaN` / `Inf` rejected (`A16_OVERFLOW`, `A16_STE_OVERFLOW`, `A16_STE_DTYPE`, `A16_STE_NONFINITE`) across stdlib/torch packers & STE. | **CLOSED** |
| **`F9`** | Duplicate JSON keys rejected (`E2E_DUP_JSON_KEY`); strict 10-key `pack_razor_canary64` (`RAZOR64_BAD_KEYS`); `tau <= 0` / `eps <= 0` rejected (`VRING_BAD_PARAM`). | **CLOSED** |

---

## 3. Gates Executed (`acdf7cc0`, Snapshot + Untouched Source Verified)

- `aletheia-py -I -B / -O -B / -B -W error tests/run_all.py`: **`33/33 PASS, skipped=0` ×3**, bit-identical `summary_sha256 = 8c0cf8e62123db8adaf1cd0c1535e88e80f2f82d39e5dacda5bea041d4c6c58a`.
- `aletheia-py -I -B tests/test_repo_hygiene.py -v`: **`2/2 OK`** (`10.623s`); `make -s cuda-verify-e2e PYTHON=aletheia-py`: **`PASS`**.
- `aletheia mutate`: `holosphere/e2e_engine.py` **`109 / 109 = 100.0%`** & `holosphere/e2e_inference.py` **`10 / 10 = 100.0%`** (`survived=0`, `null_mutant=passed`).
- `aletheia audit-check . --lean-audit --strict-ancestors --safety-scan --strict-unseeded`: **`PASS`** (`79` files, `47` `.py`, `7` `.json`, `5` `.lean`, `leak=0, finding=0`).
- **Source Working Copy (`publish/holosphere-pr4-e2e-engine`):** `79/79 PRE == POST` SHA-256 identical (`DIRTY=0`, `0` `.pyc`).

---

## 4. Non-Blocking Advisories (Optional Follow-Ups)

- `holosphere_v3_ext.cu:706,726,742`: return `-1` instead of `0` on invalid `<= 0` grid parameters (`total_bh`, `num_heads`, `n_chunks`).
- `e2e_inference.py:260-262`: validate `D <= 512, D % 32 == 0, H <= 16` in `HoloSphereV3BareMetalInferEngine.__init__` upfront rather than waiting for first CUDA launch error.
- `holosphere_v3_infer_sm86.cu:198`: unreachable `bank >= 2` branch under `D <= 512`.
- `holosphere_v3_ext.cu`: `holosphere_v3_chunk32_bwd_wmma_sm86` `__launch_bounds__(32, 16)` SMEM occupancy ceiling (`117,760 B > 102,400 B`), performance hint only.
- Zone-B provenance: pin SHA-256s of `s117_e2e_training_live_results.json` & `s117_e2e_inference_live_results.json` directly inside Zone-B linkage if re-stamping later.
