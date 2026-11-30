# SOP-11 / SOP-20 R2 External 2-CLI Adversarial Audit Report — Track S232 (`Silqing-2.0` / `Flagship #1`) + HF Staging Hygiene

- **Audit Target:** `$HOME/Projects/expedition/track-s232-silqing-v2/` (`15` files) + `$HOME/hf-releases/staging-silqing-2.0/` lightweight text/JSON bundle (`8` text/JSON files in snapshot: `README.md`, `config.json`, `SHA256SUMS`, `LICENSE`, `NOTICE_UPSTREAM_LICENSE.txt`, `silqing_verification_receipt.json`, `special_tokens_map.json`, `tokenizer_config.json`; `0` `.slqi`/tokenizer binaries copied into snapshot).
- **Upstream Claimed Verdict (`STAGE1_VERDICT.json`):** `overall_status = "HONEST_PARTIAL_KILL_GATE_DISCLOSURE"`, `IN_SCRIPT_ALL_PASS = false`, `KG-SQ3-1 = false` (`WT2 +0.0124`, `Passkey 40/40`, `Countdown +0.0009`, `GSM8K +0.0258 > +0.02`), `KG-SQ3-2 = true` (`B=1 1.371e-5`, `B=2 pos=0..259 3.529e-5`, `b1_seq1031_max_logit_err 8.392e-5`, `B=16 2.131e-4`), `KG-SQ3-3 = false` (`cold_stall = 0.3439 > 0.25`), `KG-SQ3-4 = false` (`B=1 K=3 36.47 < 48.0`, `B=16 K=3 134.07 < 155.0`), `KG-SQ3-5_in_script = true` (`98` R5 probes blocked).
- **CPU-Only & Anti-Monoculture Compliance:** Strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`, `OPENBLAS_NUM_THREADS=1`, `0` GPU loads, `0` Claude invocations, `0` HF uploads), blind prompt (`AUDIT_PROMPT.txt`, zero CLI/model/vendor/tier/home-path/SOP/council names), read-only snapshot `$HOME/.cache/aletheia-snaps/s232_r2_audit/` (`0444`), cleanly deleted post-verdict.
- **Joint Adjudicated R2 Disposition:** **`FAIL_FIX_REQUIRED`** — **`CRIT=0 | HIGH=0 | MED=1 | LOW=2`** (`12/12` R1 findings **`CLOSED`**; `1` new `MED` verifier-completeness gap in `verify_staging_bundle` + `2` non-blocking `LOW` doc/comment polish items).
  - **Raw External Verdicts:**
    - `vibe` (`mistral-large-4-0`): **`NEEDS-FIX | CRIT=0 | HIGH=0 | MED=0 | LOW=2`** (hit `360s` output deadline while printing `R1-L4`; `R1-M1..R1-M4`, `R1-L2..R1-L3` confirmed `CLOSED`; `R1-L1` flagged `STILL_OPEN` — **rejected as false positive** below).
    - `qwen` (`qwen4-max`): **`NEEDS-FIX | CRIT=0 | HIGH=0 | MED=1 | LOW=2`** (`RC=0`, `20` turns, `458.7s`, `0` permission denials; `12/12` R1 `CLOSED`; `1` `MED` staging-bundle verifier gap + `2` `LOW` doc/comment items).

---

## 1. R1 Closure Matrix (`12/12 CLOSED`)

| R1 ID | Summary | R2 Status | Verified Evidence |
| :--- | :--- | :--- | :--- |
| **`S232-M1`** | Matched NVML `t_max_per_b=64` & `slot_mod` across arms | **CLOSED** | `PREREGISTRATION.json:56` (`t_max_per_b: 64`); `verify_s232_silqing_v2.py:1322-1325, 1560-1568, 3300-3380` (`NVML_HORIZON_MISMATCH`, `m1_*` probes); `silqing_engine.hpp:613-614, 3838, 3909`; `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, `staging/README.md`, and `silqing_verification_receipt.json` all updated to matched `t_max_per_b=64`. |
| **`S232-M2`** | Zero-mask `dist >= 1024` in split-KV kernels + `pos=1030` parity | **CLOSED** | `silqing_runtime_sm86.cuh:746-751, 4582-4585, 6784-6787` and `silqing_kernels_sm86.cu:1857-1862` all use `rb = 0.0f; if (... && dist < REL_EXTENT && d < D_REL)` (`REL_EXTENT=1024` at `silqing_arena.hpp:54`); live `b1_seq1031` parity check (`verify_s232_silqing_v2.py:2962-2963, 3249-3262`), verdict `b1_seq1031_max_logit_err = 8.392e-05 <= 0.001`. |
| **`S232-M3`** | Offline `--check` re-derivation (`NVML`, `unknown_bits`, `kv_alloc`, `26` anchors) + R5 probes | **CLOSED** | `validate_nvml_arm` (`verify_s232_silqing_v2.py:1289-1410`) re-derives `tok_per_s`, `nvml_hz`, `energy_*`, `unknown_bits = throttle_mask & ~0x7FF`, `kv_alloc_bytes`, `kirchhoff_imbalance == 0`; `validate_prereg_immutable_anchors` (`L1178-1234`) binds all `26` keys; `t32k` bound at `L2079`; `m3_*` R5 probes at `L2480-2513`. |
| **`S232-M4`** | AST guard hardening (`.format`/`%`/`Subscript`, `vars`/`__dict__`, nested `FunctionDef`, `math.*`) | **CLOSED** | `_const_str_expr` folds `%`/`.format`/`Subscript`; `forbidden_global_builtins` bans `vars`/`globals`/`locals`/`setattr`/`delattr`/`__dict__`/`__builtins__`; `ast.walk` scans all nested `FunctionDef`s + checks `EXACT_Q_ALLOWLIST_FUNCS` completeness; `exact_q_allowed_math_attrs` bans `math.sqrt`; R5 probes `ast_*` verified. |
| **`S232-L1`** | KV MiB rounding consistency across docs | **CLOSED** | `ARCHITECTURE_SILQING_V2_0.md` & `STAGE1_REPORT.md` use exact 3dp (`189.625` / `226.625` / `681.625` / `957.375` / `994.375`); `staging/README.md` uses consistent 2dp round-half-to-even (`189.62` / `226.62` / `681.62` / `957.38` / `994.38`). |
| **`S232-L2`** | `NvmlSampler100Hz` fail-closed throttle & `mu_` sync | **CLOSED** | `silqing_slqi.hpp:359-366` requires `f_thr_ != nullptr && throttle_ok_samples_ >= 1 && throttle_fail_samples_ == 0`; shared state protected by `mu_` (`L262, 295, 313, 371`). |
| **`S232-L3`** | `R5` probe floor alignment | **CLOSED** | `PREREGISTRATION.json:221` (`min_r5_probes_blocked = 64`), `verify_s232_silqing_v2.py:2057, 2563`, `test_s232_cpu.py:228` all aligned to `>= 64` (live `98` blocked). |
| **`S232-L4`** | `silqing_avx512.c` pool init/shutdown | **CLOSED** | `g_cold_pool_init_mu = PTHREAD_MUTEX_INITIALIZER` (`silqing_avx512.c:1592`), double-checked `ensure_init` (`L1604-1685`), destructor shutdown (`L1637-1660`), and `silq_legacy_pool_shutdown` (`L1045-1067`). |
| **`S232-L5`** | TOCTOU `st_mtim`/`st_ctim` checks | **CLOSED** | `silqing_slqi.hpp:445-448`, `verify_s232_silqing_v2.py:194-200`, and `silqing_bench_sm86.cu:412-416` compare `st_mtim`/`st_ctim` (`ns`) + `dev/ino/size`; R5 probes at `L2515-2522`. |
| **`S232-L6`** | `fp8_e4m3fn_to_f32_dev` returns `nanf("")` on `0x7F` | **CLOSED** | `silqing_runtime_sm86.cuh:6416`: `if (e == 15u && m == 7u) return nanf("");`. |
| **`S232-L7`** | Legacy `qkv_l2clip_logscale_kv_write_sm86` & `secrets.token_hex` | **CLOSED** | `silqing_kernels_sm86.cu:1744` applies `log_sc` to `rel_io`; `verify_s232_silqing_v2.py:293` uses `secrets.token_hex(4)` (`aletheia` `unseeded_rng_warning_count = 0`). |
| **`S232-L8`** | `Makefile` `clean` hardening & minor scanner checks | **CLOSED** | `Makefile:59-70` guards `${bd:?}` and `!= "/"`; `scan_c_cuda_backprop_free`, `_check_block_dup_defs`, and `forbidden_exact_*` hardened in `verify_s232_silqing_v2.py`. |

---

## 2. Adjudicated New / Remaining R2 Findings (`0 CRIT / 0 HIGH / 1 MED / 2 LOW`)

### `MED` Findings (`1`)

1. **`S232-R2-M1` [`Qwen MED-1`, Direct-Verified] — `verify_staging_bundle` hashes only 4/9 `SHA256SUMS` entries and leaves `file_sha256` and 6 receipt sections unbound to `STAGE1_VERDICT.json`.**
   - **Location:** `verify_s232_silqing_v2.py:2296-2357` (`verify_staging_bundle`).
   - **Evidence:**
     - Lines `2317-2320` iterate only `("README.md", "config.json", "silqing_verification_receipt.json", "NOTICE_UPSTREAM_LICENSE.txt")` (plus `inkling2_formb.slqi` only when `verify_weights_hash=True` at `L2325-2329`), skipping `LICENSE`, `special_tokens_map.json`, `tokenizer_config.json`, and `tokenizer.json` while returning `{"staging_files_verified": len(sums_map), "status": "PASS"}` (`9`).
     - `receipt["file_sha256"]` is never cross-checked against `sums_map`.
     - Receipt sections `parity_and_safety`, `exact_kv_algebra`, `calibrated_kv_centroids`, `compile_and_sass`, `evaluation_summary`, and `artifact` are never bound to `verdict` (only `gate_summary`, `nvml_benchmarks`, `quality`, and `t32k_arena_live` are checked at `L2337-2354`).
     - *(Actual `staging-silqing-2.0/` files on disk are consistent and `sha256sum -c SHA256SUMS` passed `9/9`; this is a latent offline verifier completeness gap.)*
   - **Fix:** Hash every non-weight entry in `sums_map` (including `LICENSE`, `special_tokens_map.json`, `tokenizer_config.json`, `tokenizer.json`), cross-check `receipt["file_sha256"]` against `sums_map`, bind the remaining 6 receipt sections to `verdict`, and add corresponding R5 negative probes.

### `LOW` Findings (`2`)

1. **`S232-R2-L1` [`Qwen LOW-1`, Confirmed] — Stale R5 banner comment in `verify_s232_silqing_v2.py:2044`.**
   - Banner reads `Comprehensive R5 Must-Fail Negative-Control Probes (>= 44 Named Codes!)` whereas the floor is `64` and `98` probes run. **Fix:** Update comment to `>= 64`.
2. **`S232-R2-L2` [`Qwen LOW-2`, Confirmed] — Stale pre-R2 numbers in `SILQING_REPO_SYNC_NOTES.md:38-42`.**
   - Non-public track sync note still cites pre-R2 figures (`+0.0190`, `3.719e-5`, `36.17`, `139.90`, `cold_stall 0.3645`) instead of final R2 figures (`+0.0124`, `3.529e-5`, `36.47`, `134.07`, `cold_stall 0.3439`). **Fix:** Refresh or mark as historical.

### Rejected False Positives (`1`)

- **`Vibe R1-L1` (`STILL_OPEN` on `staging/README.md` MiB rounding):** Rejected. `staging/README.md` uses consistent 2-decimal Python round-half-to-even (`189.625 -> 189.62`, `226.625 -> 226.62`, `681.625 -> 681.62`, `957.375 -> 957.38`, `994.375 -> 994.38`), while `ARCHITECTURE_SILQING_V2_0.md` and `STAGE1_REPORT.md` use exact 3-decimal values.

---

## 3. Independent CPU-Only Pre-Checks & Staging Hygiene

1. **`aletheia audit-check` (`--safety-scan --include-host-hygiene --strict-ancestors`):** `PASS` (`0` leaks, `0` safety findings, `0` ancestor permission findings, `0` unseeded RNG warnings across `15` track files; `0` findings across `8` staging text/JSON files).
2. **`3x -I` Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):** `PASS` with bit-identical output across all `9` runs (`verify_s232_silqing_v2.py --check`, `--check-staging`, `test_s232_cpu.py`: `r5_probes_blocked = 98`, `staging_files_verified = 9`, `freivalds_detected = 64/64`, `kv_h8_had163_ortho_err = 0.0`, `cpp_cpu_selftest = "PASS"`, `verify_cpu_selftest = "PASS"`).
3. **Staging Checksums & Dry-Run Gate:** `sha256sum -c SHA256SUMS` `9/9 OK`; `publish_hf_artifact.sh --dry-run` `PASS` (`GATE_ROOT_CONFIG=PASS`, `GATE_LICENSE=PASS`, `GATE_README_FETCH=PASS`, `GATE_INTERNAL_IDS=PASS`, `GATE_SHA256SUMS_COMPLETE=PASS`, `DRY_RUN_COMPLETE=PASS`; `0` uploads performed).
