# Blinded External R2 Confirmation Audit Report — `Foundation-0/wc-opti` Round 04 (`round_04_h4had16_bw16_nvfp4/`)

- **Target:** `$HOME/Projects/wc-opti/experiments/round_04_h4had16_bw16_nvfp4/` (`Foundation-0/wc-opti` `main@ec0ba764ecfa1a9c3e8c76c5e26b0d9b563c95de`, plan ancestor `8d0bf72f3fe740e8dca297af866443afe7fc292f`, H200 run commit `f2e79f536443d2a2bd2cba33866b2535844c2feb`, `isPrivate=true` verified via `gh repo view`, `0` diff lines on `PREREGISTRATION.md`, `results.json`, and `experiments/round_01..03/`) + supporting Round 04 runner (`infra/modal_round4_h200.py`), `experiments/INDEX.md`, `README.md`, and raw H200 dump (`$HOME/Projects/expedition/scratch/round4_modal_raw.json`, `cmp -s` byte-identical to `results.json`).
- **Audit Round:** `R2` (Independent Blinded Cross-Family Confirmation Audit & R1 Closure Verification, `SOP-11` / strict `H4` non-Claude ML/quantization/kernel domain, CPU-only / `0` local GPU launches).
- **Timestamp (UTC):** `2026-12-03T18:41Z`
- **External Auditor Harness / Model Provenance:**
  - `qwen` / `qwen4-max` (distinct model family from R1 `commandcode` / `deepseek-v4-pro`) invoked via `PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli qwen --model qwen4-max --read-only --scope systems --timeout 1200 --cwd $HOME/.cache/aletheia-snaps/wc_opti_r04_audit/r2 --prompt $HOME/.cache/aletheia-snaps/wc_opti_r04_audit/PROMPT_R2.md --log $HOME/.cache/aletheia-snaps/wc_opti_r04_audit/ext_r2.log` (`rc=0`, `elapsed=886.7s`, `duration_ms=886,004`, `num_turns=11`, `assistant_turns=32`, `46` read-only tool calls [`37` `read_file` + `9` `grep_search`, `0` errors], `usage={input_tokens: 1,709,064, cache_read_input_tokens: 1,450,047, output_tokens: 98,529, total_tokens: 1,807,593}`; `prompt_bytes=7,823` `prompt_sha256=abcbffca40233240200fbdf61272d2194718418249265adf284c7c7855b03c43`, `raw_log_bytes=338,672` `raw_log_sha256=96c54b414fa2cc46b1a808f4d6b1f06d056eaa03bc8fd2a91b3d37106159f4e3`, extracted critique at `$HOME/Projects/expedition/scratch/BLIND_AUDIT_WC_OPTI_R04_R2.md` [`72` lines, `11,845 B`, `sha256:a2bd134412ac9fcac17a25edc158d3da6d7fd1824111c405c23c0714a78008a7`]; `chmod -R a-w` snapshot verified unchanged post-run `POST_RUN_DIFF_RC=0`, strictly blinded prompt with `0` reviewer model/vendor/tier/CLI names and `0` R1 leakage).
- **Audit Verdict:** **`PASS`** (`P0: 0 | P1: 0 | P2: 6`; **R1 `3/3 P1 + 6/6 P2` (`9/9`) CLOSED**)
  - Blinded external CLI (`qwen` / `qwen4-max`) independently returned **`VERDICT: PASS`** (`COUNTS: P0=0 | P1=0 | P2=6`).
  - Independent router verification confirmed `0` `P0`, `0` `P1`, full closure of all `9/9` R1 findings (`P1-1..P1-3` and `P2-1..P2-6`), exact H200 raw-payload immutability, `100/100 (100.0%)` `aletheia mutate`, `3x -I -B` bit-identical verifier parity (`974ccdd59a2599a5c551532d796df0e1626f844e928e7a11e8f48b951e11044b`, `1000 B`), `0` `audit-check` findings (Round 04 + full repo), and validated all `6` non-blocking `P2` hardening/polish items observed in the code and report.

---

## 1. Audited Target SHA-256 Manifest (`main@ec0ba764ecfa`)

| File (`$HOME/Projects/wc-opti/` or `scratch/`) | Lines | Bytes | SHA-256 |
|---|---:|---:|---|
| `experiments/round_04_h4had16_bw16_nvfp4/PREREGISTRATION.md` | 92 | 13,372 | `22a2b6277b53763ffd06b03de176ed980fe64005bc0f940cea8c520f932ea26a` |
| `experiments/round_04_h4had16_bw16_nvfp4/REPORT.md` | 189 | 26,150 | `039eb02b2ccfb70888b9c9471344f6f0f4b492320837453166f95e435ccd7402` |
| `experiments/round_04_h4had16_bw16_nvfp4/results.json` | 17,872 | 611,689 | `c921150a79d2551d62ff55c153d00be0e3ed78a4ad78e7ad3270872b64d24119` |
| `experiments/round_04_h4had16_bw16_nvfp4/verify.py` | 1,145 | 54,285 | `ac9fe6045cd19742101d90eaf7c10730f235b22546924a573e4a5790e74782e6` |
| `experiments/round_04_h4had16_bw16_nvfp4/test_round4.py` | 925 | 54,549 | `cf3026c66c284403527c4d1fa8797cf5600a7b2bfff5655c81d47f1e83ea7516` |
| `infra/modal_round4_h200.py` | 2,599 | 141,044 | `bb48a8cf1d6b982f2553e93d5f5edffdadb49a7e4ade1e7753d807b16649c5f4` |
| `experiments/INDEX.md` | 12 | 4,510 | `6cf367e9b0e7f5e4869f0e402235c83bebe939d203d3d3fc9f697cf9de84e8ea` |
| `README.md` | 87 | 10,995 | `22885723c6fad32a4277152683783caedf579f8d96e54665ec8f1e1accc6f1a1` |
| `scratch/round4_modal_raw.json` (raw H200 JSON) | 17,872 | 611,689 | `c921150a79d2551d62ff55c153d00be0e3ed78a4ad78e7ad3270872b64d24119` |
| **Immutability & Repo Diff:** `POST_RUN_DIFF_RC=0`, `PREREG` diff=`0`, `round_01..03/` diff=`0`, `results.json` vs `f2e79f5` diff=`0` | — | — | `git status --short --ignored` clean |

---

## 2. Independent Router Deterministic Verification Receipts (CPU-Only)

All local checks ran read-only under `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1` (`nice -n 10`) with `0` local GPU launches:

- **`3x -I` Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):**
  - `experiments/round_04_h4had16_bw16_nvfp4/verify.py`: **PASS (`3/3` BIT-IDENTICAL)** (`stdout_sha256=974ccdd59a2599a5c551532d796df0e1626f844e928e7a11e8f48b951e11044b`, `1,000 B`, `wall_s=0.0561..0.0983 s`, `peak_rss_mib=25.95..26.13` on `/usr/bin/python3`; `.venvs/aletheia-gpu/bin/python3 -I -B` identical SHA-256 in `0.0477 s`, `22.16 MiB`; `arm_b_verification_scope="summary_identities_and_inequalities_only_no_raw_32768_block_vectors"`, `3/7 PROMOTE` / `4/7 FALSIFIED`).
  - `experiments/round_04_h4had16_bw16_nvfp4/test_round4.py`: **PASS (`3/3` `/usr/bin/python3` modes `0.994..1.714 s` + `.venvs/aletheia-gpu` `2.217 s`)** (`Ran 10 tests ... OK`).
- **`aletheia mutate` (`verify.py`, `--work-root ... --test-cmd "python3 -I -B test_round4.py" --workers 4 --timeout 15 --max-mutants 0`):**
  - **PASS (`100/100`, `100.0%` kill rate, `0` survived, `null_mutant: passed`, `truncated: false`)** — covers `M001..M100` across JSON hygiene, meta/budget, Arm A–D bounds, standalone `G1..G7`, and Table `0..6` + prose checks.
- **`aletheia audit-check`:**
  - `experiments/round_04_h4had16_bw16_nvfp4 --scripts verify.py test_round4.py --safety-scan --include-host-hygiene --strict-ancestors --prereg-check --plan-commit 8d0bf72f3fe7 --data-commit ec0ba764ecfa`: **PASS (`rc=0`, `0` findings, `r4_scripts_passed=2/2`, `crlf=0`, `pycache=0`, `leak=0`, `safety=0`, `ancestor_permission=0`)**.
  - Full `$HOME/Projects/wc-opti --safety-scan --include-host-hygiene --lean-audit --allow-project-import OptiEquiv`: **PASS (`rc=0`, `0` findings, `78` files, `38` py, `8` json, `2` lean, `pycache=0`, `leak=0`)**.
- **Supporting Checks (`0` GPU):**
  - `infra/modal_round4_h200.py --cpu-selftest`: **PASS (`selftest_passed: true`, `wall_s=2.53 s`)**.
  - `scripts/check_submission_readiness.py --repo $HOME/Projects/wc-opti`: **PASS (`files=77`, `total_bytes=1687415`, `manifests=2`, `errors=0`)**.
  - Weight-file scan (`*.safetensors/*.pt/*.pth/*.bin/*.gguf/*.onnx`): **`0`** files.
  - Regression: `round_01..03` `verify.py` (`3/3 RC=0`) + `pytest -q -p no:cacheprovider tests` (**`22 passed in 5.26s`**).

---

## 3. R1 Closure Verification (`3/3 P1 + 6/6 P2 = 9/9 CLOSED`)

| R1 ID | Remediation Verified at `ec0ba764ecfa` | Closure Status |
|---|---|---|
| **P1-1** | `modal_round4_h200.py:2129`, `verify.py:672`, and `test_round4.py:653-654` enforce `triton_vs_dense_f32_max_abs <= 1e-5` (testing both `1.01e-5` and actual `0.015526`); `REPORT.md:25,74` and `experiments/INDEX.md:12` explicitly disclose the dual `G3` falsification (`0.8699x < 1.25x` and `0.015526 > 1e-5`). | **CLOSED** |
| **P1-2** | `verify_arm_b` (`verify.py:335-480`) enforces `n_blocks == 32768`, `c_rate == 4.0`, `Q_16` Parseval/RMS conservation (`max_q16_rms_diff <= 1e-12`, `sig_pow_orig == sig_pow_q16`), `5`-field lattice membership (`32768/32768`), `1/32768` grid + Markov/tail bounds, `z16_scalar` bounds, `clipped_4bit_comparison`, and `paired_delta_stats`/`broken_block_count_1e6` re-derivation when emitted (`modal_round4_h200.py:803-806,873-879`); `REPORT.md:112` & `verify.py:479,1115` disclose `"summary_identities_and_inequalities_only_no_raw_32768_block_vectors"` on the frozen payload. | **CLOSED** |
| **P1-3** | `verify_report_parity` (`verify.py:781-1094`) verifies Table `0` (`7` rows), Table `1` (`7` unique rows), Table `2` (`27` rows × all `8` numeric cols), Table `3` (`21` rows × all `5` cols + `4 B/elem` header), Table `4` (`6` rows × all `6` cols), Table `5` (`24` rows × all `4` cols), Table `6` (`6` rows × all `6` cols + `output GB/s [2 B/elem]` header), duplicate-row rejection across Tables `1..6`, and `39` data-derived `prose_needles`. | **CLOSED** |
| **P2-1** | `REPORT.md:23,38` and `experiments/INDEX.md:12` updated to `-0.042..-0.108 dB` across all rotations (`-0.048..-0.093 dB` for `U_64`), verified by `prose_needles` (`verify.py:1043-1046`) and `test_round4.py:902-905`. | **CLOSED** |
| **P2-2** | `REPORT.md:17` discloses both `final_gpu_alloc_bytes = 33554944` (`32.0 MiB`) and `arm_d.post_teardown_alloc_bytes = 734659072` (`700.6 MiB`); `verify_arm_d` (`verify.py:627-631`) bounds `post_teardown_alloc_bytes`, Table `0` verifies both, and `modal_round4_h200.py:1737-1741` clears closures. | **CLOSED** |
| **P2-3** | `verify_arm_c` (`verify.py:495-535`) checks `n_cal_tokens == 2048` / `n_test_tokens == 1024` + optional `cal_prompt_item_sha256s` / `test_prompt_item_sha256s` (`modal_round4_h200.py:2514-2519`); `verify_arm_a` (`verify.py:248-256`) verifies `bf16_mid_q_proj_roundtrip`. | **CLOSED** |
| **P2-4** | `modal_round4_h200.py:1588-1589,1758`, `REPORT.md:77,167,170-174`, and `verify.py:862,920-924,980` distinguish `R+W GB/s (4 B/elem)` vs `output GB/s [2 B/elem]`. | **CLOSED** |
| **P2-5** | `_parse_float_finite` (`verify.py:85-89`) rejects `-0.0` (`NEG_ZERO_FLOAT`), and standalone `rederive_kill_gates` (`verify.py:634-778`) enforces `u64_shuffled_null` finiteness (`G2`), `all_finite`/`bf16`/`f32` (`G3`), and full `G7` row-0/R5/NVML/budget/wall clauses. | **CLOSED** |
| **P2-6** | `REPORT.md:165` and `experiments/INDEX.md:12` include `"first 8 experts ([:8] vs exact CPU reference)"` alongside full `128`-expert GPU `torch.equal` (`Δ = 0.0`). | **CLOSED** |

---

## 4. Enumerated Findings (R2 Blinded External + Router Cross-Check)

### `[P0]` Critical — None

Zero math errors, zero kernel bugs, zero raw-vs-published JSON mismatches, zero preregistration/gate drift, and zero secret/weight leaks.

### `[P1]` Significant — None

All `3` R1 `P1` blockers are closed, and the independent cross-family external audit confirmed `0 P0 | 0 P1`.

### `[P2]` Minor / Hardening Polish (`6` Non-Blocking Items)

1. **`P2-1` — Boolean `false` admitted by float-zero equality checks; `_strict_eq` list fallback (`verify.py:101-108,232,251,303,378,566-567,644,655,696,738-739`):** Python evaluates `False == 0.0` as `True`, so while `_is_int` (`type(val) is int`) rejects `bool`, float-zero gate/parity checks (`ortho[k] == 0.0`, `triton_vs_dense_bf16_max_abs == 0.0`, `row0_ref_max_abs == 0.0`, `broken_block_fraction_1e6 == 0.0`) do not reject `bool`; `_strict_eq` also falls back to `==` on `list`s (unused by `kill_gates`). Frozen payload uses genuine floats.
2. **`P2-2` — Additional defense-in-depth verifier re-derivations (`verify.py:296-332,483-548,573-582`):** `verify_arm_c` checks projection-mean parity without enforcing per-projection `out_sqnr_db ≈ -20 * log10(rel_out_l2)` (unlike Arm A at `verify.py:275-280`), `verify_arm_a` does not recompute `rw_bytes` from `shape[0]*shape[1]*4`, and `verify_arm_d` checks `caught is True` count `== 6` without asserting each fault's expected failure code string. Underlying `results.json` values satisfy all three invariants.
3. **`P2-3` — Minor runner vs verifier gate-predicate differences (`infra/modal_round4_h200.py:2115,2177,2189-2191` vs `verify.py:659,712,736-740`):** `evaluate_kill_gates` omits `len(matrices) == 21` (`G2`) and `len(failure_codes) == 0` / strict `is True` (`G7`), and guards division with `max(h16_l2, 1e-12)` (`G6`), whereas `verify.py` enforces stricter checks; both yield identical `3/7` gate dictionaries on the frozen payload.
4. **`P2-4` — Minor prose/unit-convention polish (`REPORT.md:25,28,75,125,167`):** `REPORT.md:167` writes `"within 0.2%"` for `1.64624` vs `1.64282 ms` (`results.json:17693,17723`, `0.208%`, rounds to `0.2%`); `REPORT.md:25,75` cites `"16 FLOPs/B"` (using 1-FLOP/MAC convention vs Hopper's `206 FLOPs/B` 2-FLOP/MAC ridge, where 2-FLOP/MAC density is `32 FLOPs/B`, conclusion unchanged); `"15/16"` (`REPORT.md:28,125`) groups the `4×2×2` baseline comparisons rather than `rederive_kill_gates`'s `22` atomic booleans.
5. **`P2-5` — Report parity unit-test comment & header polish (`test_round4.py:773-922`, `verify.py:781-985`):** `test_round4.py:773` says `"ALL columns"` when dedicated cell-tamper sub-tests target the 11 newly covered columns plus one column per table (though `verify_report_parity` itself checks every column of Tables `0..6` and `100/100` `mutate` kills all guards); Table `2`, `4`, and `5` headers are not explicitly asserted.
6. **`P2-6` — Runner docstring venv path & extended-schema skew (`infra/modal_round4_h200.py:15,803-806,873-879,1758,2514-2519`):** `modal_round4_h200.py:15` cites `$HOME/.venvs/...` in usage docstring (`audit-check` clean); the updated runner also emits optional fields (`paired_delta_stats`, `broken_block_count_1e6`, `cal_prompt_item_sha256s`, `gb_per_s_basis`) absent from the immutable frozen H200 `results.json` (Arm B scope is explicitly disclosed in `REPORT.md:112` and `verify.py:479,1115`).

---

## 5. Final Sign-Off

`Foundation-0/wc-opti` Round 04 (`experiments/round_04_h4had16_bw16_nvfp4/` at `main@ec0ba764ecfa`) passes blinded cross-family R2 confirmation with **`0` P0**, **`0` P1**, and **`9/9` R1 findings closed**, preserving byte-identical H200 raw telemetry (`results.json == round4_modal_raw.json`) and honest `3/7 PROMOTE` / `4/7 FALSIFIED` reporting: **`PASS` (`P0: 0 | P1: 0 | P2: 6`)**.
