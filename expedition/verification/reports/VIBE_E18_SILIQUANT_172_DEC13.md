# Blinded Adversarial Audit Report — `Moissanite-Labs/siliquant#172` (`VIBE-E18`)

- **Target PR:** `Moissanite-Labs/siliquant#172` (`feat/gemma4-26b-a4b-usws-rem-pcwsc`, `studies/gemma4-26b-a4b-usws-rem-pcwsc/`)
- **Audited Commit:** `c46bbf9f92a0f3131beb93f66e66dbc886c84567` (`state=OPEN`, `15` added files)
- **Audit Date (UTC):** `2026-12-13`
- **Blinded Reviewer:** `vibe/mistral-large-4-0` (`--model mistral-large-4-0 --thinking low --enabled-tools read_file --auto-approve --max-turns 35 --time-limit 360 --output text`, 0 bash [1 denied attempt], 100% blinded prompt with 0 model/vendor/tier/CLI/internal-ID hints; `27` steps, `rc=0`, elapsed `3m50.7s`, `2,635,686` total tokens [`2,622,382` input, `13,304` output, `2,405,376` cached])
- **Snapshot Lifecycle:** Extracted exact `c46bbf9f92a0f3131beb93f66e66dbc886c84567` tree (`15` files) into `$HOME/.cache/aletheia-snaps/sq172_audit/` (`chmod -R a-w`, `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`); completely deleted (`chmod -R u+w`, `rm -rf`, `rmdir`) post-verdict.
- **Live GitHub CI (`gh pr checks 172 --repo Moissanite-Labs/siliquant`):** **12/12 PASS** (`0` failing, `0` pending, `0` cancelled, `0` skipped) — including `Verify Gemma-4-26B-A4B-it MoE USWS, FWHT x PC-WSC+DRQ & REM Study` (`7s`), `CodeQL/Analyze (actions, c-cpp, python)` + `CodeQL`, `CI/cpu-parity-and-hygiene` (`3` jobs), `site hub check/hub-check` (`7s`), and sibling verifiers.

---

## 1. Verdict & Blockers

- **VERDICT:** **`PASS_WITH_NITS`** (`0` blockers; every numerical claim in `STUDY.md` matches the sealed JSON receipts to the reported digit; `G0`, `G1`, `20/20` `G2` arms, `post_g2_zero_drift_verified=True`, `10 Hz` NVML telemetry, and honest `G3` deferral framing are backed verbatim; `6/6` `SHA256SUMS`, `14/14` genuine mutants, `0` bare `assert`s, `WEIGHTS=0`, and `0` leaks verified; `3` low prereg/docstring nits + `3` info observations).
- **BLOCKERS:** `None`

---

## 2. Independent Mechanical Reproduction (Offline CPU, `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`)

Executed `check.sh` on a clean writable copy of commit `c46bbf9f92a0f3131beb93f66e66dbc886c84567` (gates 1–5):
- **`[1/5]` `SHA256SUMS` integrity:** `6/6` entries `OK` (`hf_job_execution_metadata.json`, `hf_job_stdout.log`, `stage_g0_baseline.json`, `stage_g1_usws_moe.json`, `stage_g2_quant_rem.json`, `summary.json`).
- **`[2/5]` Preregistration & runner SHA-256 locks:** `PREREG_GEMMA4_26B_A4B_USWS_REM_PCWSC.json` (`018113cfd0e3a21e11a75def2a7201e73b54099aa1fbcb8ad9ecac1c77549d96`) and `python/run_gemma4_26b_a4b_study.py` (`8bd1799d0acd4e2a14f95a02b2aac76f661f6ac52fa8171e13619770397fb887`) both `OK`.
- **`[3/5]` In-memory compile under `-I -B -W error`:** All `3` Python files (`run_gemma4_26b_a4b_study.py`, `verify_gemma4_26b_a4b_receipts.py`, `test_mutants.py`) compiled cleanly with zero warnings or bytecode artifacts.
- **`[4/5]` 3-mode isolated verifier parity:** `verify_gemma4_26b_a4b_receipts.py` produced byte-identical `status="PASS"` outputs across `-I -B`, `-I -O -B`, and `-I -B -W error` (`py_files_ast_verified=3`, `receipts_verified=6`, `stages_completed=["G0","G1","G2"]`, `stages_deferred=["G3"]`, `weights_sha256_zero_drift_post_g2="67f53c92b4d08433e469ba0c8b406b3e371b1a24e442b2462ef67789984ae80d"`).
- **`[5/5]` 14-mutant tamper & AST suite (`test_mutants.py`):** **`14/14` mutants killed (`100.0%`, `status="PASS"`)** — `M01`–`M13` receipt/metadata/budget/hygiene/G3-forgery tamper mutants + `M14_bare_assert_ast`. *(Note: running `check.sh` directly on a `chmod -R a-w` snapshot fails in `[5/5]` `M01_corrupt_sha256sums` with `PermissionError` because `shutil.copytree` preserves read-only permissions on the temp copy; on a standard writable checkout, `5/5` gates pass.)*
- **Independent AST & leak scan (`15/15` files):** `0` bare `assert` statements across all `3` Python files; `WEIGHTS=0` (total tree size `546,796` B across `15` files; `.gitignore` blocks `*.safetensors`, `*.bin`, `*.pt`, `*.pth`, `*.gguf`, `*.slqw`); `0` internal tracking IDs (`Track S*`, `EXP-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `#45xx`), `0` `/home/` or `/Users/` host paths, `0` AI/vendor/CLI attribution names, `0` `WC_PRIV`/secret leaks.

---

## 3. Nits & Observations (Blinded Reviewer + Independent Cross-Check)

| Severity | Source | Location | Finding & Exact Evidence |
| :---: | :---: | :--- | :--- |
| **low** | Blinded + Mech | `PREREG_GEMMA4_26B_A4B_USWS_REM_PCWSC.json:50,82` | Pre-execution constant `moe_uniform_macro_half_coact_pct` is `99.3834` (and `G1a` criteria says `vs 99.3834%`), whereas exact `1 - 2*C(64,8)/C(128,8) = 99.380827%` (`99.3808%`), which `stage_g1_usws_moe.json` and `STUDY.md:33` correctly report. Verifier recomputes via `math.comb`; prereg-internal pre-run estimate only (kept locked under SHA `018113cf...`). |
| **low** | Blinded + Mech | `PREREG_GEMMA4_26B_A4B_USWS_REM_PCWSC.json:43` | `dense_mlp_bf16_pct_of_gpu: 2.0734` vs measured `2.0742` (`535,265,280 / 25,805,933,872`) in `stage_g0_baseline.json` and `STUDY.md:20`. Pre-run prereg estimate only; receipts and `STUDY.md` agree. |
| **low** | Blinded + Mech | `python/test_mutants.py:2-4` | Docstring reads `"Genuine 13-mutant ... (13/13 killed)"`, whereas the code runs `13` receipt mutants (`M01`–`M13`) plus `M14_bare_assert_ast` = **`14`** total (`test_mutants.py:137-180`, CLI description at `:194`, `check.sh:43`, and `STUDY.md:153` all say `14`). Docstring-only nit. |
| **info** | Mech | `PREREG_GEMMA4_26B_A4B_USWS_REM_PCWSC.json:103` | `G2b_fwht_3b_transfer` criteria lists `13.68 GiB, BF16 attn+vis`, whereas the measured 3-bit footprint in `stage_g2_quant_rem.json` and `STUDY.md:67-71` is `14.169 GiB`. Pre-run prereg estimate vs measured census; gate logic checks relative KLD (`<= 0.90 * k_3b`), not GiB. |
| **info** | Blinded | `STUDY.md:90` | Estimate `"~$3.15"` for a `~38`-min H200 run (`38/60 * $5.00 = $3.17`); tilde-qualified approximation. |
| **info** | Blinded | `receipts/hf_job_stdout.log:93-95` | H200 continuation run printed a quick resume re-probe (`raw_bos PPL=69269.2092`, `chat_assistant PPL=47.1085`, `chat_WT2_PPL=57.9034`); `STUDY.md` consistently cites the sealed A100 `stage_g0_baseline.json` values (`65081.6343`, `46.9641`, `57.6479`). Also `STUDY.md:3,54-62` prints `4.910` bpw for `4.9105` in `summary.json:169` / `stage_g2_quant_rem.json` (consistent 3-decimal truncation/half-to-even). |

---

## 4. Verification Matrix (Digit-by-Digit Parity, Stage Backing & Hygiene)

| Check Area | `STUDY.md` / Artifact Claim | Sealed Receipt / Code Evidence | Status |
| :--- | :--- | :--- | :---: |
| **Prereg & Budget** | Prereg SHA `018113cfd0...`, `$8.216 / $8.50` cap (`$0.284` rem), continuation `6b1f1aea83f78225c4a35b8e` (`29.22` min, `$2.435`) | `hf_job_execution_metadata.json:5,8-10,31-38,82`: `3.604+2.435+0.0+0.03+0.55+1.597+0.0 = 8.216 <= 8.50`; `1753.0s / 60 = 29.2167m` | **MATCH** |
| **Stage G0 & Census** | `25,805,933,872` params (`meta_params=0`), `48.067` GiB, `3,840` experts (`88.499%`), `305` attn+vis (`6.4263%`, `4.302%` + `2.1243%`), `738,197,504` embed (`2.8606%`), `90` dense MLP (`2.0742%`), other (`0.0977%`), `30` routers (`0.0422%`); softcap diff `0.0`, `mode1/2` `65081.6343`, `mode4` `46.9641`, `mode5` `41.7114`, `wt2_ppl=57.6479`, `wt2_nll=4.054353`, `raw_wt2_ppl=46066.5578`, `12/12` OCR (`erank=153.996`, `frob=1405.6468`), `12/12` prompts, `DreamAmp=0.537383`, `AdvAmp=5.682025`, `90`-site REM (`5.122e-08`, `7.291x` leak ratio `0.022341/0.003064`), autograd grads (`385.871552`, `0.350665`, `0.000963`, `0.035369`) | Matches `stage_g0_baseline.json` (`param_census`, `g0b_chat_template_parity`, `autograd_parity`, `bf16_baseline`, `rem_calibration`) verbatim; component sum == `25,805,933,872` | **MATCH** |
| **Stage G1 USWS** | `7/2032` (`0.0034448819`), `7/127` (`0.0551181102`), `99.3808%`, `max_mean_pair_err=4.337e-19`, active pair `0.37887`, Gini `0.90401`, macro-half `99.3275%`, Fiedler beats rand `30/30` bin (`0.83687 -> 0.69812`) & `29/30` wt (`0.8371 -> 0.66645`), sliding `25/25` bin & `25/25` wt, full `5/5` bin & `4/5` wt | Matches `stage_g1_usws_moe.json` (`combinatorial_reference`, `summary_all_30`, `summary_sliding_25`, `summary_full_5`) and `verify_gemma4_26b_a4b_receipts.py` `Fraction` re-derivation verbatim | **MATCH** |
| **Stage G2 (`20/20` arms)** | All `20` arm rows in `STUDY.md:52-71`; `G2b_4b_fwht_pcwsc_drq` `14.752` GiB, `4.584` non-emb bpw, `3.26x` comp (`48.067/14.752=3.2583`), `KLD=0.060035`, `PPL=59.0543`, `rtr_repl=0.03776`, `raw_KLD=1.46312`, `12/12` OCR, `12/12` prompts; `-17.9222%` vs unrot DRQ (`0.073144`), `-7.236%` vs Haar (`0.064718`), `-5.1984%` vs `4b_rtn` (`0.063327`, `2.076` GiB larger), `-16.18%` rtr vs Haar (`0.04505`); `REM(2.0)` `19.2408x` cliff (`0.544630/0.028306`); `3b RTN WT-NREM` `0.494990` (`+109.1266%` vs `0.236694`) | All `20/20` arms in `stage_g2_quant_rem.json` match cell-for-cell (`wt2_chat`, `wt2_raw_diagnostic`, `ocr`, `exact_prompts`, `dream_and_adv`); all derived ratios recomputed exact; `P1c` exclusion satisfied (`0` WT-NREM + PC-WSC/DRQ arms) | **MATCH** |
| **Zero-Drift & 10 Hz NVML** | `post_g2_zero_drift_verified=True` (`67f53c92b4d08433e469ba0c8b406b3e371b1a24e442b2462ef67789984ae80d`); G0 A100 (`5,348`, `9.86` Hz, `91.867/317.877` W, `13.83535` Wh, `2.071591` J/tok, `0.4827` tok/J, `56.502` GiB), G1 A100 (`5,953`, `9.67` Hz, `91.142/317.877` W, `15.5828` Wh, `2.333239` J/tok, `0.4286` tok/J, `56.502` GiB), G2 H200 (`9,342`, `9.92` Hz, `139.589/258.271` W, `36.49863` Wh, `3.654025` J/tok, `0.2737` tok/J, `63.676` GiB) + board-only PUE disclaimer | Matches `stage_g0_baseline.json`, `stage_g1_usws_moe.json`, `stage_g2_quant_rem.json`, and `summary.json` verbatim; `jpt * tpj = 1.0` within tolerance | **MATCH** |
| **Honest G3 Deferral** | `G3a`, `G3b`, `G3c`, `G3_zero_drift` `DEFERRED`; disjoint cal (`2.634 -> 3.634/1.999`, `dwell=2`, `175.47 -> 178.47`), `V_ctrl` (`97,795`, `0.000379%`, `24` steps), static probes (`27.938`/`22.875`/`0.0171` & `0.0`/`0.0`/`0.0057`) | Matches `summary.json:35-72`, `hf_job_stdout.log:109-118`, and `verify_gemma4_26b_a4b_receipts.py:379-384` (hard-blocks forging G3 `VERIFIED` without `stage_g3_schmitt_zero_drift.json`, tested by `M12`) | **MATCH** |
| **Integrity, Mutants, Hygiene** | `6/6` `SHA256SUMS`, `14/14` genuine mutants, `0` bare `assert`s, `WEIGHTS=0`, `0` leaks | `SHA256SUMS` covers all `6` `REQUIRED_RECEIPTS`; `M01`–`M14` all target distinct real defects (`14/14` killed); AST `0` bare `assert`s; `.gitignore` + CI `check.sh`; `0` internal-ID/host-path/AI-name/`WC_PRIV` leaks | **MATCH** |
