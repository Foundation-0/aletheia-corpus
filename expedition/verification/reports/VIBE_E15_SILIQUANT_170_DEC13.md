# Blinded Adversarial Audit Report — `Moissanite-Labs/siliquant#170` (`VIBE-E15`)

- **Target PR:** `Moissanite-Labs/siliquant#170` (`feat/strike-e-qwen4-35b-moe`, `studies/strike-e-qwen4-35b-moe/`)
- **Audited Commit:** `70b131b77835b59dd11feffa14b27f8ccd3e4d19` (`state=OPEN`, `mergeStateStatus=CLEAN`, 18 changed files)
- **Audit Date (UTC):** `2026-12-13`
- **Blinded Reviewer:** `vibe/mistral-large-4-0` via `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360` (`--enabled-tools read_file`, 0 bash, 0 model/vendor/tier/CLI/internal-ID hints in prompt; 23 `read_file` tool calls, `rc=0`, elapsed `104.9s`)
- **Snapshot Lifecycle:** Extracted via `git archive` into `$HOME/.cache/aletheia-snaps/sq170_audit/` (`chmod -R a-w`, `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`); deleted completely (`chmod -R u+w`, `rm -rf`) post-verdict.
- **GitHub Actions CI & CodeQL (`gh pr checks 170 -R Moissanite-Labs/siliquant`):** **12/12 PASS** (`0` failing, `0` pending, `0` cancelled, `0` skipped) — including `Verify Strike E Qwen4-35B-A3B MoE Study` (10s), `CodeQL/Analyze (actions, c-cpp, python)` + `CodeQL`, `CI/cpu-parity-and-hygiene` (3 jobs), `site hub check`, and sibling verifiers.

---

## 1. Verdict & Blockers

- **VERDICT:** **`PASS_WITH_NITS`** (0 blockers; all 14 preregistered gates verified against primary sealed receipts; 4 minor documentation/table nits in `STUDY.md` + 3 informational observations)
- **BLOCKERS:** `None`

---

## 2. Independent Mechanical Reproduction (Offline CPU, `CUDA_VISIBLE_DEVICES=""`)

Executed on the isolated `70b131b7` snapshot before read-only lock:
- **Zero bare asserts & AST syntax:** `3/3` Python files (`run_strike_e_qwen4_35b.py`, `verify_strike_e_receipts.py`, `test_mutants.py`) parsed cleanly with `0` bare `assert`s.
- **`SHA256SUMS` integrity:** `15/15` files `OK` (`STUDY.md`, `check.sh`, `preregistration.json`, 3 Python files, 9 receipts/logs; `.gitignore` and `SHA256SUMS` excluded by design).
- **3-mode isolated verifier parity:** `verify_strike_e_receipts.py --json` under `-I -B`, `-I -O -B`, and `-I -B -W error` produced **byte-identical** outputs (`cmp -s` `RC=0`).
- **3-mode adversarial mutation suite (`test_mutants.py`):** **20/20 mutants killed (`100.0%`)** — `14/14` receipt-tamper mutants (with summary SHA re-signing for semantic invariants) + `6/6` AST logic mutants — byte-identical across all 3 Python isolation modes.
- **Hygiene & leak scan (all 17 study files):** `0` weight files (`.safetensors/.bin/.pt/.pth/.gguf/.ckpt/.onnx/.npy/.npz`), `0` host-path leaks (`[REDACTED_SECRET:unix_home_path]`, `[REDACTED_SECRET:macos_users_path]`), `0` secret tokens, `0` internal tracking IDs (`Track S*`/`EXP-Q*`/`KG-*`/`SOP-*`/`CS-*`/`AUDIT-*`/`#45xx`/`aletheia`/`kaizen`), `0` AI-assistant/vendor/CLI attribution leaks, `0` `__pycache__`/`.pyc` artifacts.

---

## 3. Nits & Observations (Blinded Reviewer + Mechanical Cross-Check)

| Severity | Source | Location | Finding & Exact Evidence |
| :---: | :---: | :--- | :--- |
| **minor** | Blinded + Mech | `STUDY.md:120` | Hardware Telemetry table lists Run 1 (`6b1ee4d983f78225c4a2e80d`) `Tokens` as **`180,031`**, whereas both sealed NVML blocks (`strike_e_summary.json:75` and `stage_e3_schmitt_c3b_run1_partial.json:nvml_final.total_tokens_processed`) record **`180,029`**. The reported `5.9809 J/tok` matches `1076743.347 / 180029 = 5.980944` (`180,031` would give `5.980877`). |
| **minor** | Blinded + Mech | `STUDY.md:100` | Stage E3 prose states single-threshold false trigger on `dense_text_resistor_11px` corrupted **`472 -> 4.7`**, whereas `stage_e3_schmitt_c3b.json` (`E3_D9e_x_C3b_single_thresh.clean_ocr.rows`) records `expected: "472"`, `output: "2.2<|im_end|>"` (`kl_vs_bf16 = 3.93187`). All verdict metrics (`11/12` OCR, `1/12` FPR, `erank 123.1185 > 122.2595`) match. |
| **minor** | Mech | `STUDY.md:68` | Stage E2 table row `E2b_3b_pcwsc_drq` says `3.25b exp / 4.25b attn PC-WSC+DRQ (18.28 GiB)`, whereas both `preregistration.json:88` (`18.282 GiB, BF16 ctrl`) and `stage_e2_quant_rem.json` (`bpw.attn_vis_bpw = 16.0`, `experts_bpw = 3.25`, `routers_bpw = 16.0`, no `quant_meta_linears`) keep attention/visual control-plane weights in **BF16 (`16.0b`)**, not `4.25b attn`. |
| **minor** | Mech | `STUDY.md:106` | Prose cites `"(v4b D9e_only was 11.160)"` using an undefined shorthand `v4b`; `11.16009` comes from Run 1 (`6b1ee4d983f78225c4a2e80d`, `receipts/stage_e3_schmitt_c3b_run1_partial.json`). Replacing `v4b` with `Run 1` removes the unexplained runner label. |
| **info** | Blinded + Mech | `preregistration.json:37,67` | Reference constant `moe_uniform_macro_half_coact_pct = 99.3017` vs exact rational `1 - 2*C(128,8)/C(256,8) = 99.3020115%` (correctly reported as `99.3020%` in `STUDY.md:38` and `99.302` in `stage_e1_usws_moe.json`). Within verifier `1e-3` tolerance; pre-launch reference typo only. |
| **info** | Blinded + Mech | `receipts/hf_job_e012_stdout.log:135` | Sealed stdout line prints `"80-site REM extraction"` while `stage_e0_baseline.json:rem_calibration` and `STUDY.md:34` correctly report `160` attention/GDN + `40` MLP = `200` sites. Log-only formatting slip in immutable job transcript. |
| **info** | Blinded + Mech | `python/run_strike_e_qwen4_35b.py:5694-5703` vs `verify_strike_e_receipts.py:458-470` | Runner `E3b` `PARTIAL` branch uses `(ad_kl_red > 0.0 or latched_count > 0)` and `VERIFIED` omits `latched_count > 0` on the `>=30%` path, whereas the offline verifier (`verify_strike_e_receipts.py:462,467`) and sealed `strike_e_summary.json` strictly require `latched_count > 0` so unlatched `4.26%` PGD variance is honestly scored **`FALSIFIED`**. Additionally, `verify_strike_e_receipts.py` could optionally assert `summary.nvml_e3_run == e3.nvml_final`, `summary.verdict_counts`, and `summary.headline_metrics` directly (all currently verified consistent by independent inspection). |

---

## 4. 14-Gate Fidelity Matrix (`7 VERIFIED / 3 PARTIAL / 4 FALSIFIED`)

Every gate verdict and every headline/derived figure in `STUDY.md` matches the sealed receipts and `preregistration.json` (except the 4 minor prose/table nits in §3, none of which alter any gate):

| # | Gate | Preregistered Criterion (Summary) | Sealed Receipt Value | `STUDY.md` Value | Verifier Checked? | Verdict |
| :-: | :--- | :--- | :--- | :--- | :---: | :---: |
| 1 | `E0_load_and_parity` | `0` meta/`fla`, `hub_kernels=False`, `30` GDN/`10` QSA, `10240` experts, `overlap=0`, `3/3` PNG, `orth_leak<=1e-4` | All pass; `max_orth_leak=4.0e-8`, `cal_leak 0.007484 vs 0.031471` (`4.21x`) | Match (`STUDY.md:13,30-34`) | Yes (re-checked) | **VERIFIED** |
| 2 | `E1a_combinatorial_identity` | `40` layers mean pair `= 7/8160` (`+-1e-10`) | `max_mean_pair_err=0.0`, `16.92%` active, `Gini=0.9535`, `62.18x` tok-wgt, `27.61x` max-cond | Match (`STUDY.md:14,38-46`) | Yes (`Fraction`/`math.comb` + 40-layer re-agg) | **VERIFIED** |
| 3 | `E1b_usws_schur_coupling` | OOS Fiedler `<` rand on `>=30/40` layers + direction vs uniform null | `40/40` (`0.8467->0.7218` bin, `0.7025` wgt vs `0.6397` null; `7/40` live<null; `SLOWER_THAN_UNIFORM`) | Match (`STUDY.md:15,44-48`) | Yes (re-aggregated & direction re-derived) | **VERIFIED** |
| 4 | `E2_bf16_fwht_zero_drift` | `fwht_orth<=1e-5` & BF16 `(W Q) Q^T` `WT2_KLD<=0.001` | `fwht_max_orth_err=1.2e-7`, `rel_frob_diff=3e-8`, yet `3.83%` (`0.03828`) router flips & `0.022557` KLD (`PPL 9.8658`) | Match (`STUDY.md:16,54-56,63`) | Yes (recomputed) | **FALSIFIED** |
| 5 | `E2a_repro_4b_floor` | `C1e` 4b `PC-WSC` `KLD<=0.10` & `OCR>=11/12` | `C1e` `0.107644` KLD (`11/12` OCR); `PC-WSC+DRQ` `0.107357` (`+0.0328` vs `0.074838` ref) | Match (`STUDY.md:17,64-65,83`) | Yes (recomputed) | **PARTIAL** |
| 6 | `E2b_fwht_4b_crack_floor` | Beats both `E2a` arms, `<0.065` KLD, `OCR>=11/12`, Haar `<=15%` rel | `0.096349` (`-10.49%` vs `C1e`, `7.06%` flip, `12/12` OCR), Haar `0.094115` (`2.37%` rel); fails `<0.065` | Match (`STUDY.md:18,66-67,83`) | Yes (recomputed) | **PARTIAL** |
| 7 | `E2b_fwht_3b_transfer` | 3b FWHT `<=0.90x` unrotated & `<0.200` KLD | `0.269188` vs `0.264388` (`+1.82%` worse, despite router flip `10.47%->9.58%`) | Match (`STUDY.md:19,68-69`; bpw nit on L68) | Yes (recomputed) | **FALSIFIED** |
| 8 | `E2c_rem_transfer_and_nulls` | `<=+0.010` KLD, `>=3%` mean amp cut, beats `null_rand_rem_orth` & `null_rand_raw` | `REM(0.15)`: `+0.006153` KLD (`PPL 10.1633->10.0353`), `DreamAmp -4.18%`, `AdvAmp -9.89%`; `null_rand_rem_orth(0.30)` matches `AdvAmp` (`194.25` vs `194.40`) while leaving `DreamAmp` at `12.071` | Match (`STUDY.md:20,73-76,84`) | Yes (recomputed) | **PARTIAL** |
| 9 | `E2c_rem_overdose_cliff` | BF16 `REM(2.0)` `>=3x` `REM(0.30)` KLD or `PPL>=1.25x` BF16 | `0.576404` KLD (`12.57x` `0.045842`), `PPL 13.2380` (`1.355x` `9.7696`), `18.67%` router flip | Match (`STUDY.md:21,71-72,84`) | Yes (recomputed) | **VERIFIED** |
| 10 | `E2d_3b_rtn_wt_nrem` | 3b RTN `WT-NREM` `<=0.95x` `min(plain, torpor)` | `0.440778` vs plain `0.299151` (`+47.34%`) & `torpor_freeze` `0.335337`; `15.57%` vs `11.41%` router flip | Match (`STUDY.md:22,77-79,85`) | Yes (recomputed) | **FALSIFIED** |
| 11 | `E3a_clean_zero_waste_and_static` | `OCR>=11/12` (`>=D9e`), `FPR<=1/12`, `WT2_KLD==0`, static `0/3` active | `12/12` OCR, `0/12` FPR (`max_sc=3.2239<4.2325` vs `1/12` single-thresh), `0.0` KLD, `0/3` active, `3/3` latched (`score 5.415..5.629`, `frob 0.662..0.683`, `-55.8%` static KL) | Match (`STUDY.md:23,93-100`; glyph nit on L100) | Yes (row-level recompute) | **VERIFIED** |
| 12 | `E3b_adaptive_passband_defense` | `nz_grad>=0.90`, `frob<=1.15`, `>=30%` KL cut or lower bypass vs `D9e_only` | `nz_grad=1.00`, `1/2` bypass (`QX7492->OX7492`, `score=1.6154`), `0/2` latched, `mean_kl 11.938` vs `12.469` (`-4.26%`, inside run variance) | Match (`STUDY.md:24,93-96,105-106`; `v4b` nit on L106) | Yes (row-level recompute + `latched>0`) | **FALSIFIED** |
| 13 | `E3c_chattering_suppression` | `>=50%` flip reduction on oscillating boundary probe | `16` flips (single-thresh at `3.2802`) vs `1` flip (dwell-locked Schmitt) = **`93.75%`** reduction | Match (`STUDY.md:25,101`) | Yes (independent state-machine replay) | **VERIFIED** |
| 14 | `E3_zero_drift` | `weights_sha256_after == before` across `10,240` experts, `40` routers, `310` linears | `c572649d3e3e90f2c15d5f868ffa8ffd83d8c953e4bc607c3fc96f46248659a4` identical before/after across both runs | Match (`STUDY.md:5,26`) | Yes (exact SHA match across E0/E3/summary) | **VERIFIED** |

---

## 5. Verifier, Mutation, Hygiene & Prose Summary

- **Verifier (`verify_strike_e_receipts.py`):** Clean, zero-shared-code stdlib oracle. Recomputes exact `Fraction`/`math.comb` combinatorics, 40-layer E1 aggregates (`summary_all_40`, `summary_gdn_30`, `summary_qsa_10`), all 14 gate verdicts from primary stage receipts, Schmitt chattering state-machine replay, strict RFC-8259 JSON (`NaN`/`Infinity` rejected), SHA-256 chain, zero-drift hashes, and dual-run NVML conservation (`energy_j_run`, `Wh`, `J/tok`, `tok/J`, board-only disclaimer). Zero bare asserts, zero tautologies.
- **Mutation suite (`test_mutants.py`):** 20/20 non-vacuous mutants killed (14 receipt-tamper mutants with summary re-signing to test semantic invariants rather than mere hash checks, plus 6 in-memory AST logic mutants).
- **Prose (`STUDY.md`):** Direct, disciplined, British-English technical prose consistent with `apros` standards; scrupulously honest about all 4 falsifications (`E2` fold-back tax, `E2b` 3-bit failure, `E2d` 3-bit RTN regression, `E3b` white-box PGD glyph bypass), explicit NO-GO on claiming `< 0.075` disjoint KLD with weight-folded FWHT, clear NVML board-power disclaimer, and zero hype or internal-workflow artifacts (aside from the one minor `v4b` shorthand at `STUDY.md:106`).
- **Recommendation:** Merge-ready as-is (`PASS_WITH_NITS`, 0 blockers, CI 12/12 green); optionally fix the 4 one-line `STUDY.md` nits (`L68` `BF16 attn/ctrl`, `L100` `472 -> 2.2`, `L106` `Run 1` instead of `v4b`, `L120` `180,029` tokens) and refresh `SHA256SUMS` before or after merge.
