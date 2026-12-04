# Remediation Receipt: `Foundation-0/wc-opti` Round 05 R1 (`4/4 P1 + 5/5 P2` Closed)

- **Repository:** `Foundation-0/wc-opti` (`isPrivate=true`, pushed to `origin/main`)
- **Base Commit:** `711ccc1eb5df1a42fbbcc0ab250fea5506d85036`
- **Remediated Commit (`origin/main`):** `f1cd2ba34d5a4cf6fe6bce38a8cce57f4acac66a`
- **Immutable Guard (`DIFF_IMMUTABLE=0`):**
  - `experiments/round_01..04/`: `0` diff lines
  - `experiments/round_05_sigma_quarter_selector/PREREGISTRATION.md`: untouched (`sha256:11ca81691611acaa30969982c27b6897b28960924d1f631cbf149492c83289ad`)
  - `experiments/round_05_sigma_quarter_selector/round5_modal_raw.json`: untouched (`sha256:e7ecaba5daa11f507b2b15442508f7fb4d8a48907141f4aa29d38b2c31f93727`)
- **Local GPU Policy:** `0` local GPU launches (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`); no issue comment posted to `wc-opti#2` (awaiting R2 `[BLINDED PASS]`).

## Closed Findings (`4/4 P1 + 5/5 P2`)

| ID | Remediation Summary |
|---|---|
| `P1-1` | Corrected prose reduction ranges in `REPORT.md`, `experiments/INDEX.md`, and `README.md` to `-12.4%..-44.2%` (`d_star_u64` vs `id`), `-7.8%..-44.2%` across all `27` `D^*` cells (`Qwen3-14B` `-12.4%..-23.8%`, `Gemma-4-26B-A4B` `-25.0%..-44.2%`, `Gemma-4-31B` `-20.7%..-34.2%`), enforced dynamically from `results.json`. |
| `P1-2` | Hardened `verify.py` to: (a) verify all `189` `arm_b.per_projection` fields (`id_eval_*`, `s14_u64_eval_*`, `oracle_eval_*`, `delta_*`) against `arm_a` and derive `q14_spotlight` directly from `arm_a`; (b) enforce Table `0` col-`3` evidence, Table `5` notes, Table `6` headers, and section-scoped `REPORT.md` prose parity (`PROSE_STALE_RANGE`, `39/39` R5 negative controls). |
| `P1-3` | Added `verify_index_parity` and `verify_readme_parity` in `verify.py` (gracefully scoped when standalone, `--require-top-docs` strict flag) with unit tests & R5 negative controls in `test_round5.py` (`test_09_cross_doc_index_and_readme_parity`). |
| `P1-4` | Relabeled Arm C comparisons across `REPORT.md` (§0, Table `0`, §3, Table `6` header/notes), `experiments/INDEX.md`, and `README.md` as fused `D^* ⊗ U_64` vs unfused `scale + GSR-64` and `D^* ⊗ Had.16.3` vs unfused `scale + Block-H16` (combined structural + fusion speedup). |
| `P2-1` | Added explicit `Preregistration Erratum` note in `REPORT.md` §1 documenting `PREREGISTRATION.md:62` inverted parenthetical while preserving locked `PREREGISTRATION.md`. |
| `P2-2` | Documented NVML internal arithmetic consistency scope (`verify.py` docstring & `REPORT.md` §3) and added `joules_per_step` / `gb_per_j` / `total_tokens` parity assertions (`NVML_JPS_PARITY`, `NVML_GBJ_PARITY`, `NVML_TOTAL_TOKENS_PARITY`). |
| `P2-3` | Disclosed `10/32` FP32 `throttle_mask_or = 4` (`NVML SW_POWER_CAP`, `0/16` BF16, `0/32` thermal/HW) in `REPORT.md` and `INDEX.md`, enforced `ALLOWED_THROTTLE_MASK_BITS = 0x4` (`NVML_THR_MASK`) and `NVML_BF16_THROTTLE` in `verify.py`, and recorded `nvml_summary` in `results.json`. |
| `P2-4` | Verified `rw_bytes_unfused`, `unfused_gb_per_s`, and `tm_delta_ms` in `verify.py`, persisted them in `results.json` via `--build`, and documented nominal `14 B/elem` vs `22 B/elem` eager accounting in `REPORT.md`. |
| `P2-5` | Patched `modal_round5_h200.py` to pre-allocate unfused `torch.matmul(..., out=...)` buffers (`out_bf16_unfused`, `out_f32_unfused`) and compute `geomean_speedup_x` from unrounded `a_tm_ms / b_tm_ms`, with frozen-run provenance noted in `REPORT.md`. |

## Verification Gate Results (`f1cd2ba34d5a`)

- **`3x -I -B` Bit-Identical Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):**
  - `verify.py`: `PASS` (`3/3` bit-identical, `847 B`, `sha256:5ac14821c07b936f34db89d011c6f72b9a007e23e39c60a0814dce3d022ffe39`)
  - `verify.py --test --require-top-docs`: `PASS` (`3/3` bit-identical, `1,787 B`, `39/39` R5 controls, `sha256:9927ba42a623995855cd43f397663e6b4251b28ad2f8dd2cf90201f264bf0260`)
  - `test_round5.py`: `PASS` (`3/3` bit-identical, `9/9` unit tests, `63 B`, `sha256:34d05fc010c85127ce7a511f72926716eb30b4b04d0696c25b8291f41f5aabe2`)
- **`aletheia mutate` (`verify.py`, `--workers 4 --timeout 20 --max-mutants 0`):** **`214/214` killed (`100.0%`, `0` survivors, `null_mutant: passed`, `truncated: false`)**
- **`pytest` (`tests/` + `round_04/test_round4.py` + `round_05/test_round5.py`):** **`41 passed in 9.31s`** (`round_01..04/verify.py`: `4/4 PASS`; `check_submission_readiness.py`: `PASS`, `errors=0`)
- **`modal_round5_h200.py --cpu-selftest`:** `PASS` (`local_gpu_used=false`)
- **`aletheia audit-check`:** `0` findings across `experiments/round_05_sigma_quarter_selector` (`--safety-scan --include-host-hygiene --strict-ancestors --prereg-check`), `experiments/INDEX.md`, and `README.md` (`PYCACHE=0`, `WEIGHTS=0`, `CRLF=0`, `bare_assert=0`)

## Modified File SHA-256 Manifest

| File | SHA-256 |
|---|---|
| `README.md` | `874535d74f809919c90dbd3c188db28260d51f146ce0551bc3cac7bd2ab58f7c` |
| `experiments/INDEX.md` | `6a6334ae0ae3e43b73ec0edf6d562fbabf74903ea36e8b121a513d32c33637b3` |
| `experiments/round_05_sigma_quarter_selector/REPORT.md` | `5792298bbd0dfaee2a3b0c34a0b81ab22f4256507c4bde24042f9e5b2730a99f` |
| `experiments/round_05_sigma_quarter_selector/modal_round5_h200.py` | `3e5fbce922a12ae748e42f0eb386ec2b49f5d301709d3f07ce9c95b7ca0cd6f7` |
| `experiments/round_05_sigma_quarter_selector/results.json` | `bb53f3119583f570afe1ec468867931577dc472ed728117951c1045c15266fba` |
| `experiments/round_05_sigma_quarter_selector/verify.py` | `4b36881879e5eecf266d0b4e9faed2b43a37377346c37a63f6a8fdcb3352b6d0` |
| `experiments/round_05_sigma_quarter_selector/test_round5.py` | `19344da7b21dbe80a588d9e345ffb6844fa1c83a6f98bd91db7a46ce8e2b82a8` |
