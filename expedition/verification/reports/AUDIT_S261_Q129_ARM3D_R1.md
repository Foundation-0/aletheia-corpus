# Blinded External Audit Report — Track S261 / EXP-Q129 Arm 3D (Round 1)

- **Target:** `track-s261-transverse-interpretability/arm3d_whitened_platos_key/` (`3`-architecture Whitened/ZCA Procrustes & Readout-Weighted Alignment: `Qwen2.5-1.5B` $\leftrightarrow$ `Gemma-4-E2B` $\leftrightarrow$ `Inkling-2-Mini`; `SmolLM2` skipped, `N0`)
- **Audit Round:** `R1` (Independent Blinded External Adversarial Audit, `SOP-11` / `H4` non-Claude ML domain, strictly CPU-only / `0` GPU / `0` model weights)
- **Timestamp (UTC):** `2026-12-02T23:45:00Z`
- **Auditor Harness / Model:** `opencode` / `opencode-go/glm-5.3` (invoked via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli opencode --model opencode-go/glm-5.3 --prompt $HOME/.cache/aletheia-snaps/q129_3d_r1_audit/PROMPT_R1.md --log $HOME/.cache/aletheia-snaps/q129_3d_r1_audit/opencode_r1.log --cwd $HOME/.cache/aletheia-snaps/q129_3d_r1_audit/r1 --timeout 1200 --scope systems`, `rc=0`, `elapsed=881.3s`, `23` steps, `45` tool calls [`36` `read`, `8` `grep`, `1` read-only `sha256sum`/`wc -l`], `0` errors, `homing=ORBITING p_fail=0.21 score=+0.58`; `prompt_sha256=8ef525007af6a6d51e36751fb2a3ebd5a7293633e7cf5bc881ca257a8fbafd87`, `raw_log_sha256=b499c459475c48253c5ab15e85a551091f1f8dcec29159a2f166f0a044635f4a`, `extracted_critique_sha256=4e756ec659bba39e4ea8e43d45583ad392bca9d6f41e01330bee66b1c4738a38`; isolated read-only snapshot `chmod -R a-w` with `PYTHONDONTWRITEBYTECODE=1`, strictly blinded prompt with `0` model/vendor/tier/CLI names)
- **Audit Verdict:** **`NEEDS-FIX`** (`P0: 0 | P1: 2 | P2: 8` — external R1 returned `NEEDS-FIX` with `P0: 0 | P1: 2 | P2: 7`; router source cross-check verified both `P1` defects, rebutted the external reviewer's column-vs-row transpose sub-claims `(i)–(iii)` in `P2-1` while confirming sub-claim `(iv)`, verified `P2-2..P2-7`, added `P2-8`, and confirmed the headline Stage-1 outcome **`FAIL_INTEGRITY_OR_NULL_COLLAPSE` (`overall_pass=false`, `N0`) STANDS**)

---

## 1. Audited Target & Anchor SHA-256 Manifest (12 Target Files + 8 Untouched Anchors)

| File | Lines | Bytes | SHA-256 |
| :--- | :---: | :---: | :--- |
| `arm3d_whitened_platos_key/PREREG_Q129_ARM3D.md` | 116 | 24,575 | `6abc74050c92b9d8da927bb6aaba60b3d7f20c711b0856d614e04067d8a88b10` |
| `arm3d_whitened_platos_key/STAGE1_REPORT.md` | 145 | 13,559 | `0e0aac05b316e593febbda07e9e91e58e7ee1888c7d7aec559b39fb8ad852fde` |
| `arm3d_whitened_platos_key/STAGE1_VERDICT.json` | 6,659 | 247,441 | `3d4e2e4034e8b4c4824b4963202972d0faa23a1038efdb8c5c202696c14e18f2` |
| `arm3d_whitened_platos_key/arm3d_verify.py` | 6,089 | 294,648 | `57b145b456b56689e74d4f553555b1abe4baeb3b001c6dd18caa040a81533a28` |
| `arm3d_whitened_platos_key/metrics_extract_gemma4.json` | 184 | 3,550 | `2e4faae7cee44f8247d9f9532ffd9edeefcee392f5585e244040b88dc0e3487c` |
| `arm3d_whitened_platos_key/metrics_extract_inkling.json` | 159 | 3,260 | `3bc3d23e703cb46a8d586101c980d2b44715cfd050638b8106ff66c246ec7046` |
| `arm3d_whitened_platos_key/metrics_extract_qwen_base.json` | 184 | 3,542 | `8c67d63964c677196ed8fcf808dd32943356a70e29da9662fbf5e003e150f6dd` |
| `arm3d_whitened_platos_key/metrics_fit_bridges_cpu.json` | 14,156 | 490,656 | `9fe4c21700cf4b3706b8997448f5b8ecabbe569817acf23caa7e73db6a0871f8` |
| `arm3d_whitened_platos_key/metrics_graft_into_gemma4.json` | 3,904 | 115,532 | `158d25d07a68d267df1e8c1c468e7bb4af5862c1135f99a566bfcc618ebebe9d` |
| `arm3d_whitened_platos_key/metrics_graft_into_inkling_from_gemma4.json` | 1,011 | 28,763 | `84b1deba2827ccebb9d0ba8b6a5f61e065304b2201ded1bc6994acb8022b1141` |
| `arm3d_whitened_platos_key/metrics_graft_into_inkling_from_qwen.json` | 1,011 | 28,750 | `970880561fc79082c7b41fe4b66bd6e3d8b18dbccc4d4a3832dc471ca2609d0e` |
| `arm3d_whitened_platos_key/metrics_graft_into_qwen.json` | 3,904 | 116,354 | `9b8230d3ab41916d71e08c7ac5462b02a7f130b8bb2905e903cbc824a0753eb0` |
| **Snapshot Parity:** Pre- and post-audit `diff -r` vs target | 12 | — | `SOURCE_SNAPSHOT_SHA_PARITY_OK files=12` |

Untouched parent and sibling read-only anchors (`track-s261-transverse-interpretability/`, verified via `sha256sum`):
- `PREREG_Q129.md`: `6bde60c6e17cd03fa931ae68c4a3d83d4daf5486a6bfb2636e43e8b9e30b0d55`
- `PRIOR_ART_AND_GAP_AUDIT_Q129.md`: `d808ca3bb43ca40b9ecb4627f09f6b9ba730d643e8213b815bca1d0c4ee8518c`
- `PRIOR_ART_ADDENDUM_Q129_BOOST.md`: `92304afda20e7a287d94b6eb65360b9e384b6f7f4b05142b7fdafb30183c2bc5`
- `arm3_real_llm_tomography/STAGE1_VERDICT.json`: `3f30dfb431a8761103d9074519b5897971d944e44ab65de12820d1edae62b679`
- `arm3b_platos_key_bridge/PREREG_Q129_ARM3B.md`: `5171059dbb90124633850b36e66735030c30092e816945034a320a12fca9418d`
- `arm3b_platos_key_bridge/STAGE1_VERDICT.json`: `42fffb12ec222bd25bfb0e7077e917e313283f76004ee6b2403315cf4bb1f576`
- `arm3c_innercv_curl_and_crossfamily/PREREG_Q129_ARM3C.md`: `259e9e1d9e22c550cab71d42ee9fb8f7bb678e5ee585917fd87811baf536a1a6`
- `arm3c_innercv_curl_and_crossfamily/STAGE1_VERDICT.json`: `b09ebbfab9f8e0e09de37d6f2d6d0953ca0a5c41e799f9a0a76191e38c7bfb5d`

---

## 2. Independent Router Deterministic Verification Receipts (CPU-Only)

- **3x Isolated CPU Parity (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 $HOME/.venvs/aletheia-gpu/bin/python3` in `-I -B`, `-I -O -B`, and `-I -B -W error` on `arm3d_verify.py --check --test`):**
  - **PASS (`RCs=0/0/0`)**, **BIT-IDENTICAL** across all three modes (`stdout sha256: 0f5598c8f8e47cc92c1c90fa98f83593f53c87c46ce4683a75f15a2a756050e6`).
  - `check.check_integrity: "PASS"`, `overall_pass: false`, `scientific_outcome: "FAIL_INTEGRITY_OR_NULL_COLLAPSE"`, `kill_gates: {KG_3D_1: false, KG_3D_2: true, KG_3D_3: false, KG_3D_4: true}`, `payload_sha256: 733dd1fcbb32ba365e072979836b1b32bf8592a8590b9802feb7dfefb069f397`, `verdict_sha256: 3d4e2e4034e8b4c4824b4963202972d0faa23a1038efdb8c5c202696c14e18f2`, `report_sha256: 0e0aac05b316e593febbda07e9e91e58e7ee1888c7d7aec559b39fb8ad852fde`.
  - `test.all_passed: true`, **`21/21` R5 controls PASS** (`R5_01_json_dup_key`..`R5_17_nvml_disclaimer_tamper`, `R5_18a_staging_symlink_reject`, `R5_18b_staging_open_perms_reject`, `R5_19_hygiene_multi_defect_and_staging`, `R5_20_null_collapse_classification`).
- **CPU & Synthetic Torch Self-Tests (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 $HOME/.venvs/aletheia-gpu/bin/python3 -I -B arm3d_verify.py --cpu-selftest --torch-selftest`):**
  - **PASS (`rc=0`)**: `cpu_selftest.ast_findings: 0`, `corpus_split_tokens: {train: 5145, val: 965, test: 1115}`, `synthetic_theorem: {r2_sr: 0.107167, r2_white: 0.994, r2_ridge: 0.990598, closure: 1.003851}`, `torch_selftest: "PASS"` (`mock_dims: {qwen_base: 24, gemma4: 24, inkling: 36}`, `pairs_verified: 6`, `fisher_and_pullback_verified: true`, `staging_cleaned: true`).
- **Static & Host-Hygiene Audit (`PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check ... --scripts --safety-scan --include-host-hygiene --strict-ancestors`):**
  - **PASS (`0` findings)** on both target directory and staged snapshot (`files_scanned: 12`, `py_files_scanned: 1`, `json_files_scanned: 9`, `crlf_count: 0`, `pycache_count: 0`, `leak_count: 0`, `syntax_error_count: 0`, `bare_assert_count: 0`, `unseeded_rng_warning_count: 0`, `json_error_count: 0`, `ancestor_permission_findings_count: 0`, `safety_findings_count: 0`, `symlink_count: 0`).

---

## 3. Executive Summary

The Arm 3D Stage-1 verdict (**`FAIL_INTEGRITY_OR_NULL_COLLAPSE`**, `overall_pass=false`, `novelty_tag="N0"`, `smollm2_skipped=true`) is **honest, conservatively bounded, and arithmetically consistent** across `PREREG_Q129_ARM3D.md`, `arm3d_verify.py`, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, and all `8` raw stage receipts (`0` `P0` defects).

Key verified scientific conclusions:
1. **`KG_3D_1` (`FAIL` — `1a=False`, `1b=True`):** `whitened_procrustes` achieves **`91.8%` mean NMSE gap closure** (`0.917566`, unit `94.2%` / `0.941574`) and clears the `>= 0.80` closure threshold on **`5/6` ordered pairs** (`2/2` `Gemma4 <-> Qwen`: `99.5%`, `97.4%`; `3/4` `Inkling`: `99.4%`, `96.8%`, `83.4%`; `gemma4_to_inkling = 74.1%`, all HAC `p = 0.0` and block-bootstrap `95% CI > 0`; `qwen_to_inkling` unit `100.27%` legitimately occurs because unit Test NMSE `0.464218 < ridge 0.465051`). However, `1a` honestly **FAILS** because `whitened_procrustes` fails to clear `Holm p < 0.01` and `block_ci95_lo > 0` against `layer_perm_white_null` on all `4` `Qwen`-involving pairs (`gemma4_to_qwen` `Delta R^2=+0.0289`, `CI=[-0.0093, +0.0802]`, `holm_p=0.0884`; `inkling_to_qwen` `+0.0378`, `CI=[+0.0003, +0.0858]`, `holm_p=0.0294`; `qwen_to_gemma4` `+0.2991`, `CI=[+0.0613, +0.6675]`, `holm_p=0.0447`; `qwen_to_inkling` `+0.2783`, `CI=[+0.0412, +0.6464]`, `holm_p=0.0589`).
2. **`KG_3D_2` (`PASS` — `2a=True`, `2b=True`):** Live GPU Full-Prefix causal grafting reduces mean FP KL relative to `procrustes_sr` on **`6/6` ordered pairs** (`+25.8%`, `+78.9%`, `+38.8%`, `+54.1%`, `+67.8%`, `+19.8%`, all `holm_p = 0.0030`) and beats `random_orth_null` on `6/6` (`holm_p = 0.0030`). Standard `mknn_raw` fails to be a significant positive predictor on `5/6` pairs (`2/2` `Gemma4 <-> Qwen`, e.g., `gemma4_to_qwen` `rho = -0.550` / `-0.604`).
3. **`KG_3D_3` (`FAIL` — `0` passing `(target, metric)` pairs):** Best candidate `cka_readout_pullback` reaches `mean rho_s = +0.405` (`+0.123` lift) on `whitened_procrustes__neg_fp_kl` and `mean rho_s = +0.461` (`+0.215` lift) on `whitened_procrustes__fp_top1`, flipping negative `mknn_raw`, yet achieves only `1/2` `GQ` and `1/4` `Inkling` significant positive correlations under candidate-family Holm + HAC (`0` passing combinations).
4. **`KG_3D_4` (`PASS`):** `7/7` GPU stages wrapped in `host_resource_guard.py`, peak VRAM `1.0658..4.5158 <= 6.5 GiB`, peak CPU RSS `1.7450..2.3321 < 2.5 GiB`, `alloc_post == 0`, parent post-exit `nvidia-smi = 2.00 < 50 MiB`, real NVML telemetry complete (`poll_fail=0, thr_fail=0`), private `0700` staging cleaned, `0` weights/binaries/symlinks/CRLF.

However, **R1 returns `NEEDS-FIX` (`P0: 0 | P1: 2 | P2: 8`)** because two `P1` defects break strict preregistration compliance and block any clean rerun or positive citation of `1b`/`2a` results.

---

## 4. Enumerated Findings

### `[P0]` Critical — None

Zero fabricated metrics, zero Test-fold selection leakage, zero target leakage into donor hidden states, and zero soundness-breaking bugs were found. All core `W_white` math, Train-only covariance/scalar fitting, Val-only hyperparameter selection, block-bootstrap/HAC/Holm statistics, BF16 staging parity, and fail-closed `FAIL_INTEGRITY_OR_NULL_COLLAPSE` verdict logic are sound.

### `[P1]` Significant (2 Defects)

| ID | File:Lines | Evidence & Mechanism | Impact | Recommended Fix |
|---|---|---|---|---|
| **P1-1** | `arm3d_verify.py:1945-2065,2097-2122`; `PREREG_Q129_ARM3D.md:57` | **General-prose cross-split lexical overlap with tracked entity, target, and IOI pools.** While tracked relation pools (`:1757-1846`) are cleanly disjoint, `gen_test`, `gen_val`, and `gen_train` pass `raw_ents=()` at `:2059-2064`, bypassing `verify_corpus_strict_disjointness` (`:2097-2122`). Router verification confirmed: **`3` Test factual targets** (`dark`, `slow`, `small`), **`4` Test factual subjects** (`light`, `open`, `pine`, `tall`), and **`3` Test IOI places** (`bank`, `hall`, `room`) appear verbatim in Train `general_prose`; **`8` Test targets** (`bird`, `cold`, `dark`, `metal`, `short`, `slow`, `small`, `soft`), **`12` Test subjects**, **`3` Test IOI places**, and **`3` Test IOI objects** (`book`, `box`, `cup`) appear in Val prose; **`10` Train targets**, **`33` Train subjects**, and **`90` lowercase Train prose tokens** appear in Test prose. | Violates `PREREG_Q129_ARM3D.md:57` (*"100% strict disjointness ... closing Arm 3C R1 P1-1"*). Does not overturn `overall_pass=False` (`1a` & `KG_3D_3` still FAIL and contamination affects fitted bridges symmetrically), but taints any clean rerun or positive citation of `1b` (`91.8%` closure) or `2a` (`+19.8%..+78.9%` KL drop). | Extend `verify_corpus_strict_disjointness` to intersect lowercase word sets of every split's `general_prose` against all other splits' entity/target/foil/IOI pools (and prose-vs-prose content words if desired), replace colliding prose strings, and rerun affected stages. |
| **P1-2** | `arm3d_verify.py:3508-3532`; `PREREG_Q129_ARM3D.md:92` | **`compute_inkling_unembed_gram_f64` omits preregistered corpus-token rows.** Both `PREREG_Q129_ARM3D.md:92` (*"deterministic 16,384-row + corpus-token A16 unpack on Inkling-2"*) and docstring `:3509` specify including corpus token IDs, yet `:3515-3528` unpacks only `8` strided chunks of `2,048` rows (`16,384` total) and never unpacks corpus token rows. | `cka_readout_unembed`, `mknn_readout_unembed`, and `cka_readout_unembed_dual` on the `4` `Inkling` pairs use a different Gram than preregistered. `KG_3D_3` still fails (`rho=+0.007/-0.010`), leaving the headline verdict unchanged, but blocks apples-to-apples reruns. | Either unpack and include unique corpus token IDs (deduplicated against strided ranges or weighted consistently) in `unembed_gram_inkling.f64`, or amend `PREREG_Q129_ARM3D.md:92` and `:3509`. |

### `[P2]` Minor / Notation / Hardening / Attestation (8 Defects)

| ID | File:Lines | Evidence & Mechanism | Impact | Recommended Fix |
|---|---|---|---|---|
| **P2-1** | `PREREG_Q129_ARM3D.md:55` vs `metrics_extract_inkling.json:72-97` *(Note: external R1 sub-claims `(i)–(iii)` rebutted)* | **Prereg `Inkling` depth-set ellipsis inaccuracy (plus transpose notation clarification).** `PREREG` `:55` writes $\ell_I(i) = \operatorname{round}(47i/23) \in \{0, 2, 4, \dots, 47\}$, omitting the parity shift at $i \ge 12$ where actual `layer_map` (`metrics_extract_inkling.json:72-97`) takes odd indices `25, 27, 29, ..., 47`. *(Router cross-check rebutted external R1's `(i)–(iii)` claims: `PREREG:34,69,72,93` equations are algebraically exact in standard column-vector operator notation $y = W x$, matching `arm3d_verify.py:2851-2858,3969-3972`'s row-major `X @ W^T` transpose.)* | Minor documentation discrepancy in `PREREG:55` only; code (`round(47*i/23)`) and receipts match `PREREG`'s formula. | Update `{0, 2, 4, ..., 47}` to `{0, 2, 4, ..., 22, 25, ..., 47}` and explicitly state column-vs-row convention in `PREREG`. |
| **P2-2** | `arm3d_verify.py:350-379,382-413` | **Pre/post `fstat` omits `st_size`/`st_mtime_ns` & missing `dir_fd` `fsync`.** `read_regular_bytes_nofollow` (`:372-375`) checks `st_ino`/`st_dev` only; `atomic_write_bytes_nofollow` (`:411`) does not `os.fsync(dir_fd)` after `os.replace`. | Minor TOCTOU/durability hardening gap on local immutable receipts. | Also check `st_pre.st_size == st_post.st_size == len(data)` and `st_mtime_ns`, and `os.fsync(dir_fd)` after `os.replace`. |
| **P2-3** | `arm3d_verify.py:926-935,1061-1067`; graft receipts | **NVML throttle mask unchecked beyond `< 2^64` & silent `vram_mib = 0.0` on NVML mem failure.** `validate_nvml_receipt` accepts any 64-bit hex string (`0x404`/`0x44c` combine `0x4` SW power cap, `0x8` HW slowdown, `0x40` HW thermal slowdown, and undocumented `0x400`); `_sample_once` leaves `vram_mib = 0.0` if `nvmlDeviceGetMemoryInfo*` fails without incrementing `_poll_fail`. | Minor telemetry diagnostics gap; PyTorch `max_memory_allocated()` enforces `VRAM_CAP_GIB = 6.5` and receipts carry `UNCONTROLLED_LAPTOP_NOT_CLAIMED` + disclaimer. | Decode/log NVML throttle bit names, flag unknown bits (`mask & ~0x1FF`), and count NVML memory-getter failures. |
| **P2-4** | `arm3d_verify.py:200-205` vs `PREREG_Q129_ARM3D.md:74,81`; `metrics_graft_into_inkling_*.json:9-14` | **`GRAFT_METHODS_INKLING` omits `whitened_procrustes_unit` and `layer_perm_white_null`.** `PREREG` §3.1.4 & §3.1.7 specify logging `whitened_procrustes_unit` and grafting `layer_perm_white_null` on GPU, whereas `Inkling` recipient grafts execute only `4` methods (`procrustes_sr`, `whitened_procrustes`, `ridge_wlin`, `random_orth_null`). | Unmet recipient logging obligation for `2/6` directions; geometry-side `unit`/`lpw` are logged and `KG_3D_2` uses `W_white`, `sR`, `RandOrth` (all present). | Either add both methods to `GRAFT_METHODS_INKLING` on rerun or explicitly scope `PREREG` to full-batch recipients (`qwen_base`, `gemma4`). |
| **P2-5** | `arm3d_verify.py:2987-2990` vs `PREREG_Q129_ARM3D.md:85` | **CCA summary computed on regularized `cw` instead of unregularized covariances.** `cca_mean`, `cca_top16`, and `cca_eff_rank` take singular values of `cw` at Val-selected `(lx, ly)` (e.g. `0.5, 0.5`). | Diagnostic-only metric (does not gate `KG_3D_1a` or `1b`); slight naming imprecision. | Rename to `cca_reg_*` or compute unregularized CCA (`λ -> 0+`). |
| **P2-6** | `arm3d_verify.py:5185-5189,692-723` | **Hardcoded `True` `KG_3D_4` receipt booleans & `unlisted_files` omitted from `hyg["passed"]`.** `:5185-5189` hardcode `all_7_gpu_stages_guarded: True` etc. (currently enforced fail-closed upstream by `_validate_gpu_stage_receipt`), and `audit_arm_workspace_hygiene` (`:713-723`) excludes `unlisted_files` from `passed` (`run_check:5993` checks it separately). | Defense-in-depth fragility under future refactors. | Compute all `5` booleans directly from `stage_telemetry`, and include `len(unlisted_files) == 0` in `hyg["passed"]`. |
| **P2-7** | `STAGE1_REPORT.md:20,57-62`; `arm3d_verify.py:5227` | **`STAGE1_REPORT.md` never explicitly names `layer_perm_white_null` as the `1a` failure cause.** Table §1 lists `1a=False` and §4 shows `LayerPermW`, without stating in prose that `W_white` failed to beat `layer_perm_white_null` on `4/6` pairs (`Holm p = 0.0294..0.0884`). | Report readability nit only; `STAGE1_VERDICT.json` logs every per-null `passed=false` honestly. | Add a one-line `1a` breakdown sentence in `render_stage1_report`. |
| **P2-8** | `arm3d_verify.py:1730`; `PREREG_Q129_ARM3D.md:108` | **Stale `7,251` token count comment & un-persisted `3x -I` / `audit-check` attestation.** Section 5 banner (`arm3d_verify.py:1730`) says `7,251 Aligned Tokens` vs actual `7,225` (`5,145 + 965 + 1,115`, matching `PREREG:56`); no persisted parity/`audit-check` receipt in `arm3d_whitened_platos_key/`. | Minor comment & package-attestation gap; independently verified PASS by router. | Fix `:1730` `7,251` -> `7,225` and log parity/`audit-check` receipts externally. |

---

## 5. Verification Matrix & Remediation Checklist

| Check / Axis | Status | Exact File:Lines | Evidence |
|---|---|---|---|
| `3x -I` CPU parity + `--check` + `R5` | **PASS** | `arm3d_verify.py:5843-6027` | `RCs=0/0/0`, bit-identical `0f5598c8...`, `21/21` R5, `overall_pass=false` |
| `--cpu-selftest` + `--torch-selftest` | **PASS** | `arm3d_verify.py:5448-5641` | `ast_findings=0`, `closure=1.003851`, `6` unequal-dim mock pairs PASS |
| `aletheia audit-check` static/hygiene | **PASS** | all `12` target files + snapshot | `0` leaks/safety/asserts/symlinks/CRLF/ancestor issues |
| Anchors (`8` parent/sibling + `PREREG`) | **PASS** | `arm3d_verify.py:739-760` | All `9` SHA-256 hashes verified exact before & after audit |
| Train/Val/Test split disjointness | **FAIL (`P1-1`)** | `arm3d_verify.py:1945-2065,2097-2122` | Tracked pools disjoint, but `general_prose` leaks `3` Test targets & `4` Test subjects into Train prose (`90` shared prose words) |
| `Inkling` unembed Gram `G_U` | **FAIL (`P1-2`)** | `arm3d_verify.py:3508-3532` | `16,384` strided rows only; omits preregistered corpus-token rows (`PREREG:92`) |
| `W_white` math, nulls, HAC/Holm, grafting | **PASS** | `arm3d_verify.py:2206-3159,4096-4647` | Train-only fit, Val-only grid/hyperparams, exact trace scalar, zero target leak, `bos=2` + `sliding_window=512` verified |
| `STAGE1_REPORT.md` <-> `STAGE1_VERDICT.json` parity | **PASS** | `arm3d_verify.py:4653-5326` | Byte-exact deterministic render, `FAIL_INTEGRITY_OR_NULL_COLLAPSE` honest (`P2-7` clarity nit) |
| `PREREG` / `fstat` / NVML / `KG_3D_4` / comment nits | **WARN (`P2-1..8`)** | `PREREG:55,74,81`; `arm3d_verify.py:200,372,926,1061,1730,2987,5185` | `Inkling` ellipsis; `fstat` size/mtime + `dir_fd` fsync; NVML bits; `Inkling` graft methods; `cca_reg`; hardcoded flags; `7,251` comment |
