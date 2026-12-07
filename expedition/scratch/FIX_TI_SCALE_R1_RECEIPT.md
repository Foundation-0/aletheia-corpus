# Remediation Receipt — `EXP-TI-SCALE-01` R1 Audit (`fix-ti-scale-r1`)

- **Target Repo & Branch:** `$HOME/Projects/transverse-interp` / `scale-14b-31b/` on local branch **`feat/exp-ti-scale-01`** (`0` push, `0` PR; `main`, PR `#6`, PR `#7`, and Issue `#2` untouched)
- **Remediation Commit SHA:** `e8dc896e54bd8022aba812b9b4d29d59765db3fa` (parent: `ad2120cc3c7b0bd9cb54760ce0f23253042b4f14`)
- **Execution Scope (Law 4 Honest Disclosure):** Strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`, `HF_HUB_OFFLINE=1`, `$0` Modal GPU). Live H200 `results.json` (`sha256: c3271f8c056ddc84effa47a8d961987fbf0b76643b6c84c900e3d7f2e9a69c65`) and canonical `payload_sha256` (`27cfc9fc658ecc11015724eb1fe1d4dc6c9a31d39419b3c8562c70c12aa00468`) are preserved **100% bit-for-bit untouched** (`0` lines changed in `results.json`; actual spend `$1.0584` live preserved verbatim). Future-run GPU runner hardenings (`run_modal_scale.py`: Schur Henrici columns, sliding-branch RoPE assertion, volume SHA prefix, runtime version pins/logging, tightened `1e-8` Gram-eigh SVD floor) are CPU AST-verified and synthetic pre-flight verified; they do not alter frozen GPU telemetry.

---

## 1. Finding Closure Matrix (`3/3 P1` + `8/8 P2` Closed)

| Finding | Severity | Closure Summary | Evidence / Code Location |
| :--- | :---: | :--- | :--- |
| **`P1-1`** | `P1` | Reconciled `SPEND_CAP_USD = 2.50` in BOTH `verify_scale.py` (removed dead `BUDGET_TARGET_USD`) and `run_modal_scale.py` (with startup parity assertion against `vs.SPEND_CAP_USD`), matching locked prereg `spend_cap_usd: 2.5`. Updated `REPORT.md` cap line (`<= $2.50`) and negative control `budget_exceeded` (`2.51` rejected, `2.50` accepted). Live spend `$1.0584` untouched. | `verify_scale.py`, `run_modal_scale.py`, `REPORT.md:7` |
| **`P1-2`** | `P1` | Defaulted zero-arg `verify_scale.py` cleanly to `--check --test` (`RC=0`, passing `aletheia audit-check --scripts` R4 `1/1`!). Added 2-pass in-process deterministic aggregator replay check in `verify_results_bundle()`, pure-stdlib `verify_replay_outputs_bit_exact()`, explicit subprocess `--verify-3x-parity` R5 mode (`-I -B`, `-I -O -B`, `-I -B -W error` on both `--check --test` and zero-arg), plus 6 negative R5 replay mutation controls in `--test`. | `verify_scale.py` (`verify_results_bundle`, `verify_replay_outputs_bit_exact`, `run_3x_isolated_replay_check`, `main`) |
| **`P1-3`** | `P1` | Documented exact operator in `verify_scale.py`, `run_modal_scale.py`, and `REPORT.md` §2: stored `henrici_nn_*` measures dimensionless normalized Frobenius commutator non-normality `||J J^T - J^T J||_F / (||J||_F^2 + 1e-12)` (distinct from classical Schur departure `Delta_F(J)/||J||_F` and unnormalized `||J^T J - J J^T||_F^{1/2}`). Added exact `schur_henrici_nn` to `analyze_projected_jacobian_np()` (asserted in `--cpu-preflight` & logged on future GPU runs). Surfaced exact `henrici_nn_*_unscaled` means (`0.1320/0.1343`, `0.5289/0.5276`, `0.5102/0.5172`), unscaled E2B-frac ratios (`0.44x`, `1.03x`, `1.02x`), `layer_scalar` ranges, and L0 scaled-vs-unscaled comparisons directly from `results.json` in `REPORT.md` §2, plus validated `_unscaled` & `layer_scalar` in `evaluate_results()`. | `verify_scale.py` (`analyze_projected_jacobian_np`, `evaluate_results`, `render_report`), `run_modal_scale.py`, `REPORT.md:20-31` |
| **`P2-1`** | `P2` | Replaced upper-median indexing with exact conventional even-length midpoint average `_median_f()`: `REPORT.md` §2 now reports `77087.7` (`Qwen3-14B`), `54.6` (`Gemma-4-26B`), `49.5` (`Gemma-4-31B`), verified in `--test` and documented in §7. | `verify_scale.py` (`_median_f`, `render_report`), `REPORT.md:24-26,72` |
| **`P2-2`** | `P2` | Surfaced signed peak `V_r` change (`+2.65%`/`+5.94%`/`+5.35%`, `+1.28%`/`+3.40%`/`+0.48%`, `-10.83%`/`-12.08%`/`+9.03%`), `cr_peak_abs_rel_err`, and `Had.16.3` vs `RandOrth16` null comparison (`wins_vs_rand_orth=0/3`) in `REPORT.md` §1, §4, and §7. | `verify_scale.py` (`render_report`), `REPORT.md:18,44-50,76` |
| **`P2-3`** | `P2` | Added non-identifying `volume_name_sha256_prefix` (`sha256(VOLUME_NAME)[:16]`) and `modal_app_name` logging in `run_modal_scale.py` `compute_telemetry` (validated if present in `verify_scale.py`; zero internal volume names leaked). | `run_modal_scale.py`, `verify_scale.py` |
| **`P2-4`** | `P2` | Added `parse_nvml_throttle_mask()`, `describe_nvml_throttle_mask()`, and fail-closed `NVML_FATAL_THROTTLE_MASK = 0xE8` (`HwSlowdown | SwThermal | HwThermal | HwPowerBrake`) gating in `evaluate_results()` (+ 5 negative controls in `--test`). Surfaced `throttle_mask=0x5 (GpuIdle|SwPowerCap; fatal_hw_bits=0x0)` in `REPORT.md`. | `verify_scale.py`, `REPORT.md:8` |
| **`P2-5`** | `P2` | Added `verify_gemma4_sliding_rope_parity_np()` in `verify_scale.py` (tested positive + wrong-theta negative in `--cpu-preflight`, wired into `run_modal_scale.py` for future GPU runs, validated if present in `evaluate_results()`). Documented sliding layer counts (`25/30`, `50/60`) and by-construction usage in `REPORT.md` §6. | `verify_scale.py`, `run_modal_scale.py`, `REPORT.md:65-68` |
| **`P2-6`** | `P2` | Pinned Modal image dependencies (`torch==2.15.0`, `transformers==5.24.0`, `accelerate>=1.0.0,<2.0.0`, `safetensors==0.8.0`, `numpy==2.5.5`, `scipy==1.18.1`, `nvidia-ml-py>=12.0.0,<14.0.0`, `huggingface-hub==2.4.0`), added `runtime_versions` telemetry logging, and tightened `_fast_svd_torch_f64` Gram-eigh fallback floor from `1e-11` to `1e-8`. | `run_modal_scale.py` |
| **`P2-7`** | `P2` | Added `REPORT.md` §7 Measurement Conventions & Scope Notes documenting: (a) 64-row batch prefix `mean_abs_cos` proxy, (b) pre-BF16 FP32 SQNR convention, (c) Von Neumann isotropic ceiling exactness (`d_src <= d_dst`) vs heuristic (`d_src > d_dst`), and (d) Gemma-4-26B L9 `v_r=0.256628` (`perm99_r=0.234577`, `count_preserving_r99=0.224084`) vs `v_c=0.537824` and `v_decoy_wc=0.662427`. | `verify_scale.py` (`render_report`), `REPORT.md:70-76` |
| **`P2-8`** | `P2` | Expanded `run_negative_control_tests()` from `16` to **`124`** pure-stdlib domain-valid negative controls covering strict JSON, nofollow I/O, corpus disjointness, all `evaluate_results` schema/telemetry/NVML/model/gate guards, 3x replay controls, `check_module_hygiene`, and `verify_sha256sums`. Raised `aletheia mutate` kill rate from `19/139` (`13.67%`) to **`123/162` (`75.93%`)** (`null_mutant: passed`; all remaining 39 survivors are numpy/torch pre-flight guards or equivalent/test-harness checks). | `verify_scale.py` (`run_negative_control_tests`) |

---

## 2. Sealed File SHA-256 Manifest (`scale-14b-31b/` @ `e8dc896e54bd`)

| File | SHA-256 | Notes |
| :--- | :--- | :--- |
| `scale-14b-31b/REPORT.md` | `c68e0a78a0a1c883654087f4ff612a1dde1a0ba264e9acf38fde1d7dc62667c6` | Re-rendered verbatim by `--render` |
| `scale-14b-31b/SHA256SUMS` | `bacce7bd58a5cb038dbd83d2681072104bcb42bdbbec463e07a59d7525e89f79` | `sha256sum -c SHA256SUMS`: `4/4 OK` |
| `scale-14b-31b/results.json` | `c3271f8c056ddc84effa47a8d961987fbf0b76643b6c84c900e3d7f2e9a69c65` | **UNCHANGED bit-for-bit** (`payload_sha256: 27cfc9fc658ecc11015724eb1fe1d4dc6c9a31d39419b3c8562c70c12aa00468`) |
| `scale-14b-31b/run_modal_scale.py` | `5c42b73d37aa4b14203f45b95fec82bdc2e23a22f31b179f1ecc7b983fb7f5a1` | AST parse verified (`0` pycache) |
| `scale-14b-31b/verify_scale.py` | `c9e1eebe22e14ecc5d95099e85c3291069b8da5a639d61b8c497f9072eaf0e65` | Pure stdlib for zero-arg/`--check`/`--test`/`--verify-3x-parity` |

---

## 3. Deterministic Gate Receipts (CPU-Only, `0` GPU)

- **`sha256sum -c SHA256SUMS`:** **PASS (`4/4 OK`)**
- **`3x -I` Parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `RC=0/0/0`, `stderr=""`, bit-identical):**
  - Zero-arg `verify_scale.py`: **PASS** (`5,379` B, `sha256: fdc2e3eb84721354313e770b34c80decba6d18148eb4f11b1787294b9fbf754f`)
  - `verify_scale.py --check --test`: **PASS** (`5,379` B, `sha256: fdc2e3eb84721354313e770b34c80decba6d18148eb4f11b1787294b9fbf754f`, bit-identical to zero-arg; `124` negative controls PASS)
  - `verify_scale.py --verify-3x-parity`: **PASS** (`310` B, `sha256: f39b431450fb41c1aa36e1cdeb87521c999da39e9b181cfefa0afa474f5b2f7e`, `bit_exact: true`, `zero_arg_matches_check_test: true`)
  - Isolated `verify_scale.py --render` (`3x -I`): **PASS** (`565` B, `sha256: 506a3656c0a233e7d002f4081bc9c575ef0fc4673728ebff2bfeac484c0948dd`; reproduces `REPORT.md`, `results.json`, `SHA256SUMS` byte-for-byte)
  - `verify_scale.py --cpu-preflight --with-torch` (`$HOME/.venvs/aletheia-gpu/bin/python3`, `3x -I`): **PASS** (`1,751` B, `sha256: ec5de877b602f483536745824168fd119c9b8fa7220ab9ae0b4a9db2e59e666b`)
- **`aletheia audit-check` (`scale-14b-31b --scripts verify_scale.py --safety-scan --include-host-hygiene --strict-ancestors`):** **PASS** (`5` files, `r4_scripts_checked=1`, `r4_scripts_passed=1`, `0` leaks, `0` safety, `0` CRLF, `0` pycache, `0` bare asserts)
- **`aletheia audit-check` (`$HOME/Projects/transverse-interp --safety-scan --include-host-hygiene`):** **PASS** (`116` files, `0` findings)
- **`aletheia mutate` (`--test-cmd "python3 -I -B verify_scale.py --test" --guards require --workers 4 --timeout 5 --no-boundaries --max-mutants 0`):** `null_mutant: passed`, **`123/162` (`75.93%`)** killed (up from `19/139 = 13.67%`).
