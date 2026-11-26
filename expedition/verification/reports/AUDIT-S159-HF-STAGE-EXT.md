# External & Deterministic Release Audit Report — `AUDIT-S159-HF-STAGE-EXT`

- **Audit ID / Queue Item:** `AUDIT-S159-HF-STAGE-EXT` (Track `S159` / `EXP-Q41` + external release staging `holosphere-v4-monarch2-sm86-15m/`, `#3988`)
- **Targets:**
  - `track-s159-holosphere-v4-15m-flagship/` (`8` files; `result_sha256 = 0fded0f4b9fe5442c6a93a4f35abeaa53bb6430a7cb7c6639ad19febf33e046c`, zero weights in repo)
  - `<EXTERNAL_HF_RELEASES_DIR>/holosphere-v4-monarch2-sm86-15m/` (`11` files: `6` top-level files incl. `8,904,848 B` `model.safetensors`, plus `5` files under `kernels/`)
- **Timestamp (UTC):** `2026-11-26T17:10:00Z`
- **Provenance (recorded externally, zero model/harness identity in prompts):**
  - Read-only external release & technical review via `claude 2.1.332` (`--tools ""`, compact excerpt pass -> `NEEDS-FIX`: `2` HIGH, `4` MED, `5` LOW) paired with direct code inspection, `aletheia audit-check`, `3× -I` isolated verifier parity, R5 unit/tamper tests, cold CPU `nvcc --ptxas-options=-v`, CPU-only `PyTorch`/`safetensors` E2E verification, symlink probing, and energy-filter checks (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`).
- **Overall Verdict:** **`NEEDS-FIX`** (Architecture, parameter math `15,110,144`, `0 / 936,960` `[16, 11, 4]` `A_16` syndromes, zero-spill `sm_86` head compilation, and CPU E2E inference all PASS; release & track hygiene blockers below must be cleared before Hub upload.)

---

## 1. Exact Verified Artifact Manifests

### 1.1 `track-s159-holosphere-v4-15m-flagship/` (`8` Files, `WEIGHTS = 0`)

| File | SHA-256 |
|---|---|
| `PREREG_S159.md` | `b2628e0b82969de74f01db3f8d600c21dac3e7279504b0bf53eca346f6c8a611` |
| `REPORT_S159_HOLOSPHERE_V4_15M_FLAGSHIP.md` | `253c50adbe8e046d6ea2101031afa84ef71960987201ea5ba2e607956ae029ff` |
| `s159_monarch2_head_launcher_sm86.cu` | `c31ec24de0522c4bac4162732cd2d689acd22ab4a71bdf67a1412ad1b9df5464` |
| `ptxas_s159_zero_spill_receipt.json` | `6381f331c606585e89c8068c08bd87b30b88550691150f109bc81c32cde9c011` |
| `run_s159_flagship_v4_train_and_export.py` | `1806b2c03ea1c549e9ed943d5ee35349de639f2d65e3ca445d11dcaf9aa1776d` |
| `s159_holosphere_v4_15m_flagship_results.json` | `036706ca426ac9ff1c0f1200c16a6a348a054a163b49f99b1cba57047217d95e` |
| `verify_s159_holosphere_v4_15m_flagship.py` | `fa82358e35fc0f8d99775018f438f1ca17459f56076c5f626b809602e986dca4` |
| `test_s159_r5.py` | `8dd016231296e477b90315b47f49a9692e1e220b85eeeaa17f78a6c6abb93df8f` |

### 1.2 External Staging `holosphere-v4-monarch2-sm86-15m/` (`11` Files)

| File | SHA-256 |
|---|---|
| `config.json` | `d37a1c9e1959e26467e3fa0e1d877f2bafdf11c1ee32ed42a927e43fb5cd826a` |
| `modeling_holosphere_v4.py` | `c3698dccd24fcf9d9ab9d43a96b2b7428e036b38d6eb62a3f03a9d2016df4df7` |
| `model.safetensors` | `aaf36f6772d39a3527055fe66170181cb3826c44246be787d04e23c34b8783d3` |
| `README.md` | `7b0b36578cfe702894d05802166a87b8c469f7181f18366d4bca6232db7ffb6b` |
| `run_e2e_inference.py` | `ae31139da19143e0c41ab319c2de9b5771d453cb09833360e06e603e6b21f9ac` |
| `verification_receipt.json` | `7b2cddb28b3bdf1b816ee1b062fe28beb25beca76b5460270afc455a7bd6a7f4` |
| `kernels/holosphere_v3_infer_sm86.cu` | `2e728a897ec5ec1d15f55983aaf6e9fd0b6b06723974a0e8666a62a43e320e11` |
| `kernels/holosphere_v4_monarch2_e2e_sm86.cu` | `579a3ec186f655f918eabba3b3b9dc0e1ca9660a19b6836c6d57b90565e35b79` |
| `kernels/holosphere_v4_monarch2_head_launcher_sm86.cu` | `c31ec24de0522c4bac4162732cd2d689acd22ab4a71bdf67a1412ad1b9df5464` |
| `kernels/ptxas_v4_head_zero_spill_receipt.json` | `6381f331c606585e89c8068c08bd87b30b88550691150f109bc81c32cde9c011` |
| `kernels/razor_abi_4byte_sys.h` | `b6e30ae8cf53983d4cfcc7979234ba9da2e3522b1252c88ca7a0d2f86dccfd3c` |

---

## 2. Verified Checks (Deterministic, Compilation, & CPU Runtime)

- **3-Mode Isolated Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):** `verify_s159_holosphere_v4_15m_flagship.py --check --json` produced bit-identical JSON (`SHA-256 = cf825eb20cccef4bebcaa28cd1d4592e271a03b3af315718966388783aa822f9`, `status: PASS`, `verdict: CONFIRMED`, `G1_flagship_quality: true`, `G2_a16_secded_export_and_rollback: true`).
- **Track S159 Tests (`test_s159_r5.py`):** `Ran 5 tests in 1.721s — OK` (`0` skips).
- **Cold `nvcc` Compilation (`kernels/holosphere_v4_monarch2_head_launcher_sm86.cu`):** `nvcc -O3 -std=c++17 -arch=sm_86 --Werror all-warnings --ptxas-options=-v -c ...` exited **`RC=0`** with **`27` registers**, **`1` barrier**, **`20480` B smem**, `392 B cmem[0]`, **`0` B stack**, **`0` B spill stores/loads**, confirming `kernels/ptxas_v4_head_zero_spill_receipt.json` metrics.
- **CPU-Only End-to-End Model Verification (`run_e2e_inference.py --verify --weft-rollback-demo --generate --prompt "def cayley_su2(omega):" --max-new-bytes 16 --backend pytorch`):** Exited **`RC=0`** on CPU; verified `54` `A_16` layers (`936,960` blocks, **`0` syndrome errors**), `receipt_sha256_match: true`, finite `[1, 6, 256]` smoke logits, `weft_rollback_demo.passed: true` (`0.0` PI/logit drift), and deterministic byte generation.
- **HF Staging Host Leak Scan:** Zero UNIX user-home path strings and zero handle strings across all `11` staged files.

---

## 3. Blocking Findings (Code-Verified & Live-Reproduced)

### Finding 1 (HIGH): `Track S159` Fails `audit-check` With `4` UNIX User-Home Path Leaks
- **Locations:** `track-s159-holosphere-v4-15m-flagship/PREREG_S159.md:8, :46`; `track-s159-holosphere-v4-15m-flagship/run_s159_flagship_v4_train_and_export.py:11, :1238`
- **Live Reproduction:** Running `aletheia audit-check track-s159-holosphere-v4-15m-flagship --safety-scan --json` returned `"passed": false, "status": "FAIL", "leak_count": 4` (with `safety_findings_count: 0`). Each line hardcodes the owner home directory staging path instead of `<EXTERNAL_HF_RELEASES_DIR>/holosphere-v4-monarch2-sm86-15m/` (as `REPORT_S159_HOLOSPHERE_V4_15M_FLAGSHIP.md:8, :60` already uses).

### Finding 2 (HIGH): `HF/run_e2e_inference.py` Symlink Resolution & Missing `O_NOFOLLOW` Input Hardening
- **Locations:** `run_e2e_inference.py:25-29, :32-40, :102, :113-121`
- **Live Reproduction & Mechanics:**
  1. `_HERE = Path(__file__).resolve().parent` + `sys.path.insert(0, str(_HERE))` (`:25-27`) dereferences symlinked entrypoints (e.g., Hub snapshot layouts where `snapshots/<rev>/run_e2e_inference.py -> ../../blobs/<sha>`), breaking sibling `from modeling_holosphere_v4 import ...` or risking adjacent-file shadowing if invoked through a symlink.
  2. `release_dir = args.model_dir.resolve()` (`:102`) accepts symlinked `--model-dir` targets and symlinked files without `O_NOFOLLOW` / `S_ISLNK` refusal: passing `--model-dir <symlink>` with `--verify` exited **`RC=0`** instead of failing closed. Note also that SHA-256 verification against `verification_receipt.json` (`:113-121`) runs only inside `if args.verify ...:`, not when `--weft-rollback-demo` or `--generate` is invoked alone.

### Finding 3 (MED): Shipped Receipt Retains Internal Track Name & Kernel File Lacks SPDX Header
- **Locations:** `kernels/ptxas_v4_head_zero_spill_receipt.json:4, :22`; `kernels/holosphere_v3_infer_sm86.cu:1-5`; `run_e2e_inference.py:9`
- **Details:**
  1. `kernels/ptxas_v4_head_zero_spill_receipt.json:4` sets `"cu_filename": "s159_monarch2_head_launcher_sm86.cu"` (while the staged file in `kernels/` is `holosphere_v4_monarch2_head_launcher_sm86.cu`) and `:22` uses `"schema": "holosphere.track_s159.ptxas_zero_spill_receipt.v1"`.
  2. `kernels/holosphere_v3_infer_sm86.cu` has no `SPDX-License-Identifier: Apache-2.0` header (`holosphere_v4_monarch2_e2e_sm86.cu:2`, `holosphere_v4_monarch2_head_launcher_sm86.cu:2`, `razor_abi_4byte_sys.h:10`, and `modeling_holosphere_v4.py:13` all carry it cleanly; `run_e2e_inference.py:9` places it inside the docstring rather than a top comment).

### Finding 4 (MED): HF `README.md` Law-4, Rollback-Demo, & Receipt Disclosure Gaps
- **Locations:** `README.md:24-26, :34-36, :42-48, :53-55`; `modeling_holosphere_v4.py:98, :124, :127, :136`; `verification_receipt.json:19, :21`; `run_e2e_inference.py:58-76`
- **Details:**
  1. **Gap vs Dense Baseline & `1/sqrt(32)` Scaling:** `README.md:40-44` lists BPB numbers (`3.0208 / 3.0772 / 2.7412` vs `Row3_HoloSphereV3` `2.9011 / 2.9422 / 2.5832`) in the table without explicit Law-4 prose noting the `+0.1197 / +0.1350 / +0.1580` BPB gap (`+0.1581` at `T=8192` in full precision), the `<= 0.25` preregistered margin, or single-seed training. Separately, `modeling_holosphere_v4.py:124` uses orthonormal `+-0.0625` (`1/16`) for `H_256`, whereas `:98` and `:127, :136` scale `H_256 x bent4` and `FWHT_256 x bent4` by `1/sqrt(32)` (`M M^T = 8 I`, `sqrt(8)` gain over unit norm) — valid and consistent with training, yet `README.md:24, :26` labels them unqualified "orthogonal".
  2. **Receipt-to-README Mismatch:** `README.md:34-36` claims `466.020 us/tok` (`2145.83 tok/s`), `32/32` SEC exact tokens, and `64/64` DED recovery, while `verification_receipt.json` carries no decode latency or `sec16_tokens_bit_exact_32_of_32` / `clean_canary_*` fields; conversely `verification_receipt.json:19, :21` reports `eval_bpb_t8192_bf16_q` (`1300886/474549`) and `fp16_quant_bpb_diff_t8192_q` absent from `README.md` (`Exact FP16 Head Eval`). Also `config.json:17` sets `input_vocab_size: 260` while `README.md:48` only documents `0..255` + `BOS=256`.
  3. **Quick-Verification Demo & Dependencies:** `run_e2e_inference.py:58-76` implements `--weft-rollback-demo` by saving an in-memory `.clone()` copy (`:59`), mutating byte 0 without `try/finally` restoration (`:62-68`), and restoring from `.clone()` rather than hardware ECC state rollback (`pi_drift` is a `float32` pack/unpack round trip). Additionally `README.md:53-55` omits required `torch` and `safetensors` Python dependencies.

### Finding 5 (MED): `Track S159` Energy-Filter Edge Cases in `verify_s159_holosphere_v4_15m_flagship.py`
- **Live Reproduction:** Calling `has_forbidden_energy_claim` / `is_forbidden_energy_value` returned false positives on benign strings `'j = 3'` (`True`) and `'3 w/o pinning'` (`True`) while returning **`False`** (miss) on value strings `'forty-five watts'` and `'energy: 12'`.
