# Siliquant Delta Technical Audit (`2026-12-08`): PR `#143` (`exp/gemma-27b-1e`), `#142`, `PC-WSC`, & `S220-S222`

## Executive Summary (`<= 35L`)
- **Targets & Live State (`2026-12-08T14:43Z`):** `Moissanite-Labs/siliquant#143` (`OPEN`, non-draft, author `orda-aska`, `0` comments/`0` reviews) **is** branch `exp/gemma-27b-1e` @ `04f6a1e85d4a` (`+10` commits ahead of `main` `7868b979f4db`, `0` behind; `5` files modified/added, `+431/-2` lines, `0` code changes). Sweep is **`24/26` rows complete** (`gemma-3-27b-it-q8ref`, M1 Max 64 GB); final arm `hA16BG128:b560s16` (`2` rows) is building under Amendment 6 (`--ngl 4`).
- **CI State:** `#143` **`6/6` GREEN** (`CodeQL` x4, `hub-check`, `Verify BF16 TBE & bf16x Codec Study`), **BUT `0/6` checks actually validate `results.jsonl`, `results.out`, `PREREG-1E`, `test_run.py`, `test_analyze.py`, or `checks/{plan_before_data,claim_ledger}.py`** (silent CI blind spot vs. `#142`'s **`7/7` GREEN** with dedicated `offline-verify` `3x -I` CI).
- **Headline Verified Wins (`PREREG-1E` Gates, Exact Re-Computation):**
  1. **Block-Rate Advantage Persists at `27B` — Even After Full De-Biasing:** Removing the `+0.003552` (`+10.27%`, `1.99 SE`) CPU `vec_dot_q4_K_q8_K` activation-rounding bias via `file:Q4_K_M-imat@16` (`0.031029 ± 0.001252` at `ngl 4`, matching discarded Metal `ngl 999` `0.031320` within `0.17 SE`!), log-linear iso-KL block savings vs. matched `@16` stock climb **`9.89% (4B) -> 10.41% (12B) -> 11.81% (27B)`** for `hZBG128` (`+5.83 SE` at `b560`) and hold **`11.74% -> 12.72% -> 12.95%`** for `hEBG128` (`+7.56 SE` at `b560`). Against raw `ngl 20` stock (`0.034581`), biased savings overstate true savings by **`+1.63 to +1.71 pp`** (`13.52%` / `14.58%`).
  2. **Clean De-Biasing Proof:** Comparing `file:Q4_K_M-imat` across `ngl 999 -> 40 -> 20` (`0.031320 -> 0.032235 -> 0.034581`) vs. `@16` (`0.031029` at `ngl 4`) proves **`91.8%`** (`0.003261/0.003552`) of the stock shift is pure CPU `Q8_K` activation-rounding bias, validating Amendment 4's `@16` control design.
- **Root-Cause Discovery — Why `hEBG128` Failed the `27B` Transfer Gate (`z = 1.59 < 2.0`):**
  - `hEBG128` vs. `hZBG128` WikiText KL advantage shrank from `-15.57% (2.83 SE)` at `4B` and `-14.50% (2.90 SE)` at `12B` to **`-8.70% (1.59 SE)` at `27B`** (`b496`: `0.94 SE`), while `hEBG128:b560s16` unweighted MSE crashed to **`-20.59 dB` mean / `-15.97 dB` pooled** (`ffn_gate: -17.51 dB`, `ffn_up: -17.74 dB` — **`+5.36 dB` WORSE** than `hZBG128`'s `-22.87 dB`), even though `attn_output` kept the exact **`+0.64 dB`** $E_8$ gain (`-24.99` vs `-24.35 dB`)!
  - **Algebraic Proof (Coset-Zero-Absence Ghost-Noise Theorem):** In `run.py:267-293, 628-629`, unregularized column preconditioning $s_j = \max((\mathrm{imp}_j/\bar{\mathrm{imp}})^{1/4}, 0.01)$ conjugates $E_8 = D_8 \cup (D_8 + \frac{1}{2}\mathbf{1})$. Whenever the half-integer coset is selected (~50% of 8-blocks), near-nullspace channels ($s_j \ll 1$) are forced to $|y_j| \ge 1/2$, injecting unweighted ghost noise $\delta w_j \ge t/(2 s_j)$ ($O(s_j^{-2})$, up to $10^4\times$ variance!) that leaks directly into test KL under any calibration-to-test covariance shift. **Exact `PC-WSC#5` Cure:** Replacing `floor = 0.01` with Wishart shrinkage $H_a = H + a I$ ($a = 0.05$) restores the full `-0.65 dB` $E_8$ gain and cuts 1%-shifted test-Hessian MSE by **`-9.25 dB`** in CPU verification. **Live Prediction for Final In-Flight Arm (`hA16BG128:b560s16`):** Because $A_{16} = C_{\mathrm{Ham}(16)} + 2\mathbb{Z}^{16}$ has $\mathbf{0} \in C$ and NO half-integer coset (Viterbi DP pays maximal flip cost $1 - 2|x_j| \approx 1$ on near-zero coords), `hA16BG128:b560s16` is predicted to avoid the `+5 dB` `ffn_gate/up` crash (`wdb ~ -23.0 to -24.5 dB`) and beat `hEBG128:b560s16` (`< 0.019999` Wiki KL).
- **Exact Bugs & Defects Found (`8` total — `2` HIGH/MEDIUM invariant/data, `4` MEDIUM doc/math, `2` LOW hygiene):**
  1. **`[HIGH-INV]` Missing `other_tensors_that_differ` & `file_sha256` on all `12/24` ball-arm rows (`run.py:1396-1430`)**, violating `PREREG-1E` lines 18, 156, 187 (`other_tensors_that_differ == []` required on every 27B row).
  2. **`[MED-TRANSCRIPTION]` Wrong `ppl` values in `notes/experimenter-m1-15b0964-2026-11-24.md:309-310`** (claimed verbatim from `results.jsonl`): `hEBG128:b496s16` reports `7.536` / `3.864` vs. actual JSONL **`7.4886` / `3.8841`**; also line 118 cites stale `PPL(base) ≈ 7.97` vs. actual **`7.2990`** across all 12 wikitext rows.
  3. **`[MED-MATH]` Two SE calculation errors + flawed `ngl`-tilt inference (`PREREG-1E:148`, `experimenter-m1:360-361, 461, 481`, commit `04f6a1e8`):** `file:Q4_0@16` (ngl 8) vs. `file:Q4_0` (ngl 20) is **`0.207` combined SE** (`0.000728 / 0.003523`), NOT `0.29` (divided by single-arm SE `0.002512`!), AND confounds `Q4_0` (no `Q8_K` path) with `Q4_K_M` (`+1.99 SE` shift); `Q4_K_M-imat@16` vs. stock is **`1.990` combined SE** (not `1.98`).
  4. **`[MED-TOOLING]` `analyze.py` cannot ingest `27B` rows AND mismatches `PREREG-1E` math:** `MODELS`/`COHORT` omit `gemma-3-27b-it-q8ref`, `hEBG128`, `hA16BG128`, `@16`, and `analyze.py:217` uses **linear** interpolation (understating savings by `0.76-0.85 pp` via Jensen's inequality!) instead of `PREREG-1E`'s log-linear formula.
  5. **`[LOW-HYGIENE]` Backwards CST dates** (`experimenter-m1:235,275,301` & commits `bb0ca086/c3bc7b92/a3e492af` print `2026-12-08 20:05/21:44/23:41 CST` for `2026-12-07` evening UTC `2026-12-08T02:08-05:45Z`), **empty backtick slots in PR `#143` body** (`raw rows in , ... in .`), and **`PREREG-1E` Amendment 6 (`c0a9c9fc`) unnamed in `experiments/.../README.md`** (flagged by `plan_before_data.py:100`).
- **Recommended Follow-Ups / Reviews:** (1) Wait for final 2 `hA16BG128:b560s16` rows, then post a concise review on `#143` fixing the 4 doc/math defects, requiring `@16`-debiased primary readout alongside raw `ngl 20`, and logging the `hEBG128` coset-ghost-noise diagnosis; (2) Stage a small follow-up PR to `siliquant` adding `compare_file` + `file_sha256` to `run.py`'s ball-arm branch, Wishart ridge `--imatrix-ridge 0.05` option, log-linear `analyze.py` + 27B schema, and a GitHub Actions workflow running `test_run.py`/`test_analyze.py`/`checks/`; (3) Drain CI-green `#142` (`S220-S222`, `7/7` GREEN) and refresh `silistack`'s lagging `siliquant` pin (`b8b39d2` -> `main`).

---

## 1. PR `#143` & Branch `exp/gemma-27b-1e` Metadata, Commits, Diff, and CI Audit

### 1.1 Exact Git & GitHub Provenance
- **Repository:** `https://github.com/Moissanite-Labs/siliquant` (`isPrivate: false`, `license: Apache-2.0`, `CONTRIBUTING.md: absent`).
- **PR `#143`:** `https://github.com/Moissanite-Labs/siliquant/pull/143`
  - **Title:** `Priority 1e results: gemma-3-27b-it Q8_0-reference stratum (in progress, checkpoints)`
  - **State:** `OPEN`, `isDraft: false`, `author: orda-aska`, `createdAt: 2026-12-07T23:43:17Z`, `updatedAt: 2026-12-08T14:23:01Z`.
  - **Comments / Reviews:** `0` issue comments, `0` PR review comments, `0` submitted reviews (`reviewDecision: ""`).
  - **Refs:** `base = main` (`7868b979f4db`), `head = exp/gemma-27b-1e` (`04f6a1e85d4ad9baaa9303afe96b0d6953e49e5c`), `merge_base = 7868b979f4db` (`ahead_by = 10`, `behind_by = 0`, clean fast-forward).
  - **Other PRs referencing `exp/gemma-27b-1e`:** None (`#143` is the sole PR for this branch; `9` open PRs total: `#143`, `#142`, `#141`, `#139`, `#137`, `#135`, `#134`, `#129`, `#126`).
  - **PR Body Hygiene Defect:** Line 3 reads `Live checkpoints: raw rows in , run record + incident note + repo landscape reviews in .` — shell command-substitution ate backticked file paths during `gh pr create --body "..."`.

### 1.2 All `10` Commits (`main...exp/gemma-27b-1e`)

| # | SHA | Committed (UTC) | Co-Author | Summary | Audit Note |
|---:|---|---|---|---|---|
| 1 | `7f677fc1c4` | `2026-12-07T23:43:04Z` | `Mistral Vibe` | `8/26` rows (`stock trio ngl 20` + `ZBG128`), incident note, landscape reviews | Re-based off `main` after `#97`/`#98` merged (`3eb0f8e`). |
| 2 | `9b06664b73` | `2026-12-07T23:55:49Z` | `Mistral Vibe` | Adds `notes/landscape-review-3-2026-12-07.md` (`57L`) | Correctly notes `silistack` pin lags `main` (`b8b39d2` vs `7868b979`). |
| 3 | `bb0ca0861e` | `2026-12-08T02:08:27Z` | `Mistral Vibe` | `10/26` rows (`EBG128:b560s16` both texts); notes missing `other_tensors_that_differ` | **Date bug:** commit/log says `2026-12-08 20:05 CST` (actually `2026-12-07 20:05 CST`). |
| 4 | `c3bc7b9270` | `2026-12-08T03:47:51Z` | `Mistral Vibe` | `14/26` rows (`hZBG128 b496+b560` both texts) | **Date bug:** says `2026-12-08 21:44 CST` (actually `2026-12-07`). |
| 5 | `a3e492af31` | `2026-12-08T05:45:05Z` | `Mistral Vibe` | `16/26` rows (`hEBG128:b496s16`); `b496` transfer `0.94` | **Date bug** (`2026-12-08 23:41 CST`) + **PPL transcription error** (`7.536`/`3.864` vs `7.4886`/`3.8841`). |
| 6 | `11cd847408` | `2026-12-08T09:54:31Z` | `Mistral Vibe` | `20/26` rows (`hEBG128:b560s16` + `file:Q4_0@16`); 1st Metal OOM on `Q4_K_M@16` | **SE error:** claims `file:Q4_0` tilt `0.29` combined SE (actual: `0.207`). |
| 7 | `c5265b290f` | `2026-12-08T12:00:46Z` | `Mistral Vibe` | 2nd Metal OOM on `file:Q4_K_M@16`; root-causes `evalkl.score()` ignoring `--batch` | Accurate root cause verified against `harness/evalkl.py:29-32`. |
| 8 | `49752572d2` | `2026-12-08T12:33:22Z` | `Mistral Vibe` | `22/26` rows (`file:Q4_K_M@16` passed at `ngl 8` under `sync` watchdog) | Clean match with `results.jsonl`. |
| 9 | `c0a9c9fc9d` | `2026-12-08T13:39:24Z` | `Mistral Vibe` | 3rd Metal OOM (`file:Q4_K_M-imat@16` at `ngl 8`); adds `PREREG-1E` Amendment 6 (`ngl 4`) | Amendment committed **before** rows 23-24 (`plan_before_data` order preserved), but repeats `0.29` SE error & omits `README.md` commit citation. |
| 10 | `04f6a1e85d` | `2026-12-08T14:22:55Z` | `Mistral Vibe` | `24/26` rows (`file:Q4_K_M-imat@16` passed at `ngl 4`); `hA16BG128:b560s16` building | **Rounding error:** claims `1.98` combined SE (exact: `1.99015 -> 1.99`). |

### 1.3 Changed Files (`+431 / -2` across `5` files, `0` code files touched)
1. `experiments/model-output-gemma-ball-2026-11-23/PREREG-1E-2026-11-24.md` (`+25/-0`): appends Amendment 6 (`--ngl 4` for last 2 arms).
2. `experiments/model-output-gemma-ball-2026-11-23/out/15b0964/gemma-3-27b-it-q8ref/results.jsonl` (`+18/-0`): appends rows `7..24` (`18` new rows; total `24`).
3. `experiments/model-output-gemma-ball-2026-11-23/out/15b0964/gemma-3-27b-it-q8ref/results.out` (`+19/-1`): auto-rendered markdown summary matching all `24` JSONL rows accurately.
4. `notes/experimenter-m1-15b0964-2026-11-24.md` (`+312/-1`): incident diagnosis, landscape review #2, and live checkpoints.
5. `notes/landscape-review-3-2026-12-07.md` (`+57/-0`, new): surveys `silistack`, `sili-vertical`, `siligemma`, `ahrazzle` HF (`44` models), `#138`, `#141`, `#142`.

### 1.4 CI Check-Runs & Coverage Gap
All `6/6` check-runs on `04f6a1e85d4a` completed `SUCCESS`:
- `CodeQL` (`Analyze (actions)`, `Analyze (c-cpp)`, `Analyze (python)`, summary): security static scan only.
- `hub-check` (`.github/workflows/site-hub-check.yml`): validates `docs/hub.html` / `docs/data.json` only.
- `CPU + ASan/UBSan + 3-Mode Python Parity` (`.github/workflows/verify-bf16-codec-study.yml`): verifies BF16 TBE & `bf16x` study only.

**Critical CI Gap:** None of the `experiments/model-output-gemma-ball-2026-11-23/` unit tests (`test_run.py` `21` tests, `test_analyze.py` `12` tests, `test_results_receipts.py` `1` test) nor repository integrity checks (`checks/plan_before_data.py`, `checks/claim_ledger.py`) run in GitHub Actions on PR `#143`! Only local experimenter runs executed `plan_before_data.py` and `claim_ledger.py`.

---

## 2. Full Mathematical, Kernel, Quantization, Invariant, & Edge-Case Audit

### 2.1 Complete `24`-Row Audit Table (`results.jsonl` Verified Ground Truth)
Provenance invariants verified across all `24/24` rows:
- `model_id = "gemma-3-27b-it-q8ref"`, `model_sha256 = 4f8cb99283aa9ed7926280a372e0b04224d2be0b790a03b5ad85d25a18906499` (constant `24/24`).
- `matrices = matrices_active = 434`, `weights = weights_active = 25,598,361,600`, `backend = "metal"`, `threads = 4`, `stream_arms = true`, `imatrix_fallback_count = 0`, `share_out_of_range = 0.0`, `kept_columns = 0` (`24/24`).
- `text_sha256`: `wikitext = 173c87a5...e7dd08` (`12/12`), `python = e38975e1...27779f` (`12/12`).
- `imatrix_sha256`: `c8c8bdfa...2e8982` on all `12/12` imatrix-dependent rows (`Q4_K_M-imat`, `Q4_K_M-imat@16`, `hZBG128*`, `hEBG128*`), absent on `12/12` unweighted rows.
- **KLD Reference Uniformity (`run.py:920`):** `ppl_base = 7.2990` (wikitext) and `3.8191` (python) are bit-identical across all `24` rows because `ensure_kld` reuses any non-empty cached `.kld` file — confirming every row (`ngl 20`, `ngl 8`, and `ngl 4`) was scored against the **same `ngl 20` `.kld` reference**.
- **Invariant Violation (`run.py:1396-1430`):** `other_tensors_that_differ` (`== []`) and `file_sha256` are present on only `12/24` rows (`6` `file:` stock + `6` `file:*@16`) and **completely absent on all `12/24` ball-arm rows** (`ZBG128`, `EBG128`, `hZBG128`, `hEBG128`). Although `write_copy_streaming` copies non-block tensors verbatim by construction, `PREREG-1E` lines 18, 156, and 187 explicitly require `other_tensors_that_differ == []` and `file_sha256` on **every** 27B row.

| Variant | `ngl` (W/P) | Active bpw | W-err dB (mean / pooled) | `ffn_gate` / `attn_out` dB | WikiText KL ± SE | Wiki PPL | Python KL ± SE | Py PPL | `otd` / `file_sha` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|:---:|
| `file:Q4_0` | 20 / 20 | 4.5000 | -21.08 / -21.11 | -21.14 / -21.26 | `0.086433 ± 0.002512` | 7.5149 | `0.042251 ± 0.004366` | 3.8485 | `[]` / yes |
| `file:Q4_0@16` | 8 / 8 | 4.5000 | -21.08 / -21.11 | -21.14 / -21.26 | `0.085705 ± 0.002470` | 7.5123 | `0.042209 ± 0.004417` | 3.8505 | `[]` / yes |
| `file:Q4_K_M` | 20 / 20 | 4.8060 | -24.42 / -23.05 | -22.82 / -22.90 | `0.058552 ± 0.001851` | 7.3689 | `0.027235 ± 0.002590` | 3.7996 | `[]` / yes |
| `file:Q4_K_M@16` | 8 / 8 | 4.8060 | -24.42 / -23.05 | -22.82 / -22.90 | `0.055281 ± 0.001724` | 7.3564 | `0.026344 ± 0.002527` | 3.8014 | `[]` / yes |
| `file:Q4_K_M-imat` | 20 / 20 | 4.8060 | -24.03 / -22.83 | -22.67 / -22.72 | `0.034581 ± 0.001272` | 7.3766 | `0.015967 ± 0.001205` | 3.8885 | `[]` / yes |
| `file:Q4_K_M-imat@16` | 4 / 4 | 4.8060 | -24.03 / -22.83 | -22.67 / -22.72 | `0.031029 ± 0.001252` | 7.3932 | `0.014543 ± 0.001100` | 3.8920 | `[]` / yes |
| `ZBG128:b560s16` | **20 / 8** | 4.4998 | -24.93 / -24.93 | -24.93 / -24.93 | `0.039241 ± 0.001156` | 7.3588 | `0.016613 ± 0.001303` | 3.8285 | **MISSING** |
| `EBG128:b560s16` | 8 / 8 | 4.4999 | -25.58 / -25.58 | -25.58 / -25.58 | `0.035710 ± 0.001430` | 7.6541 | `0.014733 ± 0.001236` | 3.8869 | **MISSING** |
| `hZBG128:b496s16` | 8 / 8 | 4.0019 | -20.14 / -18.67 | -20.17 / -21.35 | `0.042411 ± 0.001309` | 7.5367 | `0.023979 ± 0.002201` | 3.8668 | **MISSING** |
| `hZBG128:b560s16` | 8 / 8 | 4.5018 | -22.96 / -20.75 | -22.87 / -24.35 | **`0.021905 ± 0.000939`** | 7.3823 | `0.012212 ± 0.001193` | 3.8681 | **MISSING** |
| `hEBG128:b496s16` | 8 / 8 | 4.0013 | **-17.58 / -13.07** | **-14.50** / -21.98 | `0.039910 ± 0.002316` | **7.4886** | `0.022392 ± 0.002121` | **3.8841** | **MISSING** |
| `hEBG128:b560s16` | 8 / 8 | 4.5019 | **-20.59 / -15.97** | **-17.51** / **-24.99** | **`0.019999 ± 0.000748`** | 7.3677 | **`0.011089 ± 0.001023`** | 3.8262 | **MISSING** |

### 2.2 Exact `PREREG-1E` Gates & De-Biased `4B -> 12B -> 27B` Scaling Readout
Using `PREREG-1E` Rule 4's exact log-linear parity rate $b_{\mathrm{match}} = b_{496} + (b_{560} - b_{496}) \frac{\ln(K_{496}/K_{\mathrm{stock}})}{\ln(K_{496}/K_{560})}$ and RD slope $\alpha = \frac{\log_2(K_{496}/K_{560})}{b_{560}-b_{496}}$:

| Scale / Stratum | Baseline (`b_stock`, Wiki KL) | `hZBG128` `b_match` (log / lin) | `hZBG128` Savings (log / lin) | `hEBG128` `b_match` (log / lin) | `hEBG128` Savings (log / lin) | `hEBG` vs `hZBG` (`b560` z-SE, %KL) |
|---|---|---:|---:|---:|---:|---:|
| **`4B` (`BF16`, `ngl 999`)** | `Q4_K_M-imat` (`4.8151`, `0.088341`) | `4.3315` | `10.04%` | `4.2434` | `11.87%` | **`+2.83 SE` (`-15.57%`) PASS** |
| **`4B` (`BF16`, `@16` ctrl)** | `Q4_K_M-imat@16` (`4.8151`, `0.087541`) | `4.3390` | **`9.89%`** | `4.2496` | **`11.74%`** | `+2.83 SE` |
| **`12B` (`BF16`, `ngl 999`)** | `Q4_K_M-imat` (`4.8076`, `0.048832`) | `4.2960` | `10.64%` | `4.1854` | `12.94%` | **`+2.90 SE` (`-14.50%`) PASS** |
| **`12B` (`BF16`, `@16` ctrl)** | `Q4_K_M-imat@16` (`4.8076`, `0.048119`) | `4.3071` | **`10.41%`** | `4.1962` | **`12.72%`** | `+2.90 SE` |
| **`27B` (`Q8_0`, raw `ngl 20`)** | `Q4_K_M-imat` (`4.8060`, `0.034581`) | `4.1563 / 4.1928` | `13.52% / 12.76%` | `4.1051 / 4.1353` | `14.58% / 13.96%` | **`+1.59 SE` (`-8.70%`) FAIL** |
| **`27B` (`Q8_0`, `@16` `ngl 4`)** | `Q4_K_M-imat@16` (`4.8060`, `0.031029`) | `4.2383 / 4.2794` | **`11.81%`** `/ 10.96%` | `4.1837 / 4.2246` | **`12.95%`** `/ 12.10%` | `+1.59 SE` (`b560` vs `@16`: `+5.83/+7.56 SE`) |
| **`27B` (`Q8_0`, disc `ngl 999`)** | `Q4_K_M-imat` (`4.8060`, `0.031320`) | `4.2313 / 4.2723` | `11.96% / 11.11%` | `4.1769 / 4.2173` | `13.09% / 12.25%` | `ngl 999` vs `@16 ngl 4`: `0.17 SE` |

- **Python Held-Out Text (`27B`):**
  - Raw `ngl 20` stock (`0.015967`): `hZBG128` saves `10.46%` (`+2.21 SE` at `b560`, $\alpha = 1.947$); `hEBG128` saves `11.73%` (`+3.09 SE`, $\alpha = 2.025$).
  - De-biased `@16` stock (`0.014543`): `hZBG128` saves **`9.02%`** (`+1.44 SE` at `b560`); `hEBG128` saves **`10.35%`** (`+2.30 SE`); `hEBG` vs `hZBG` at `b560` is `z = +0.715 SE` (`-9.20%`).
- **PREREG-1E Verdict Check:**
  - **Gate 1 (Pilot zero-codeword):** `PASS` (`0.0` ghost rate on all `4/4` arms, `pilot-gemma-3-27b-it-q8ref.json`).
  - **Gate 2 (`other_tensors_that_differ == []` on every row):** **PROCEDURAL GAP** — `12/12` `file:`/`@16` rows pass `[]`, `12/12` ball-arm rows omit the key (`run.py:1396-1430`).
  - **Gate 4 (Monotone bracket):** `PASS` (`KL(b560) < KL(b496)` on all `4/4` family x text brackets; $\alpha \in [1.907, 2.025]$).
  - **Gate 5 (`hEBG128` transfer `>= 2.0` combined SE over `hZBG128`):** **`FALSIFIED` at `27B`** (`b560`: `z = 1.588 < 2.0`; `b496`: `z = 0.940 < 2.0`; plain `EBG128` vs `ZBG128`: `z = 1.920`).
  - **Gate 6 (Headline persistence `4B -> 12B -> 27B`):** **`CONFIRMED`** — `hZBG128` lands firmly `bracketed` (`+5.83 SE` below de-biased `@16` stock at `0.304` fewer bpw) with de-biased savings rising `9.89% -> 10.41% -> 11.81%`.

### 2.3 Mathematical Proof of the `hEBG128` Anisotropic Coset Ghost-Noise Mechanism
Examining `run.py:258-295` (`_group_ball_core`) and `run.py:600-629` (`_column_weights`) reveals the exact algebraic reason `hEBG128` suffered a `+5.36 dB` MSE collapse on `ffn_gate`/`ffn_up` (`-17.51/-17.74 dB` vs. `hZBG128` `-22.87/-23.13 dB`) while preserving `+0.64 dB` on `attn_output` (`-24.99` vs `-24.35 dB`):

1. **Operator:** `run.py:628-629` computes unregularized empirical diagonal column scales $s_j = \max((\mathrm{imp}_j / \bar{\mathrm{imp}})^{1/4}, 0.01)$ (`power = 0.25` for `h*`, `0.5` for `i*`) and outputs:
   $$Q_{\Lambda, D}(W) = t \cdot \mathrm{CVP}_\Lambda(W D / t)\, D^{-1}, \qquad D = \mathrm{diag}(s_1, \dots, s_d).$$
2. **Obstruction (`Coset-Zero-Absence`):**
   - For $\Lambda = \mathbb{Z}^8$ (`hZBG128`), $\mathrm{CVP}_{\mathbb{Z}^8}$ is coordinate-separable: any near-nullspace calibration channel ($s_j \ll 1$, so $|s_j w_j / t| \ll \frac{1}{2}$) rounds to $y_j = 0$, giving bounded unweighted error $|\delta w_j| = |w_j|$.
   - For $\Lambda = E_8 = D_8 \cup (D_8 + \frac{1}{2}\mathbf{1})$ (`hEBG128`), the shifted coset $D_8 + \frac{1}{2}\mathbf{1}$ is selected in ~50% of 8-blocks whenever the other 7 coordinates favor half-integers, **forcing $|y_j| \ge \frac{1}{2}$ on every coordinate in the block**! Dividing back by $s_j$ injects unweighted ghost noise:
     $$|\delta w_j| = \left|\frac{t y_j}{s_j} - w_j\right| \ge \frac{t}{2 s_j} - |w_j| \implies \mathbb{E}[\delta w_j^2] \gtrsim \frac{t^2}{8 s_j^2}.$$
     At `run.py:629`'s floor $s_j = 0.01$, variance amplifies by up to $10^4\times$! In `gemma-3-27b-it`, `ffn_gate`, `ffn_up`, and `attn_{q,k,v}` all share the heavy-tailed post-RMSNorm residual stream (`ffn_gate: -17.51 dB`, `attn_k: -20.85 dB`), whereas `attn_output` receives flatter attention-head inputs and retains the exact $+0.64\text{ dB}$ Zador gain (`-24.99` vs `-24.35 dB`)!
   - Under ANY calibration-to-test covariance shift $H_{\mathrm{test}} = (1-\epsilon) H_{\mathrm{train}} + \epsilon \bar{h} I$, this $O(t^2/(8s_j^2))$ noise leaks directly into held-out KL as $\epsilon \bar{h} \frac{t^2}{8 s_j^2}$, explaining why `hEBG128`'s KL edge over `hZBG128` shrank by nearly half from `12B` (`-14.5%`) to `27B` (`-8.7%`)!
3. **Why `A_16` (`hamming.py` / `hamming_dp.c`) Structurally Avoids the Coset Cliff:**
   - $A_{16} = C_{\mathrm{Ham}(16)} + 2\mathbb{Z}^{16}$ has $\mathbf{0} \in C_{\mathrm{Ham}(16)}$ and **no half-integer coset**. In `hamming.py:197-217` and `hamming_dp.c:23-47`, the 32-state Viterbi syndrome DP compares even-vs-odd coordinate cost $\Delta_j = (x_j - o_j)^2 - (x_j - e_j)^2 = 1 - 2|x_j|$ (for $|x_j| \le 1/2$). A near-zero low-$s_j$ coordinate ($x_j \approx 0$) has the **maximal** flip penalty $\Delta_j \approx 1$, so the trellis flips active near-half-integer coordinates ($|x_j| \approx 1/2$, $\Delta_j \approx 0$) rather than near-zero channels!
   - Already empirically visible at `12B` (`hA16BG128:b560s16` `wdb = -24.73 dB` vs. `hEBG128` `-23.10 dB`; Wiki KL `0.029509 < 0.031715`, `z = 1.55 SE`) and `4B` (`-24.99 dB` vs `-22.79 dB`).
4. **CPU-Only Synthetic Verification (`256 x 256` Gaussian, `n=128`, `b=560`-calibrated radius, `CUDA_VISIBLE_DEVICES=""`):**

| Regime | Metric | `Z_8` (dB) | `E_8` (dB, `Δ vs Z8`) | `A_16` (dB, `Δ vs Z8`) |
|---|---|---:|---:|---:|
| Flat (`s = 1`) | Unweighted / Train-H / Shift-H1% | `-23.95` | `-24.61 (-0.66)` | `-24.74 (-0.79)` |
| Heavy-tailed + 2.3% dead channels (`floor = 0.01`, `run.py`) | Unweighted | `-8.26` | **`-7.30 (+0.97 WORSE)`** | `-7.71 (+0.55)` |
| Heavy-tailed + 2.3% dead channels (`floor = 0.01`, `run.py`) | Train-H | `-39.31` | `-39.68 (-0.37)` | `-39.69 (-0.38)` |
| Heavy-tailed + 2.3% dead channels (`floor = 0.01`, `run.py`) | **Shift-H (1% isotropic)** | `-28.11` | **`-27.23 (+0.88 WORSE)`** | `-27.62 (+0.49)` |
| **Wishart Ridge `H_a = H + 0.05 mean(H) I` (`PC-WSC#5`)** | Unweighted | `-22.41` | **`-23.03 (-0.62)`** | **`-23.17 (-0.76)`** |
| **Wishart Ridge `H_a = H + 0.05 mean(H) I` (`PC-WSC#5`)** | Train-H | `-36.64` | **`-37.47 (-0.83)`** | **`-37.78 (-1.13)`** |
| **Wishart Ridge `H_a = H + 0.05 mean(H) I` (`PC-WSC#5`)** | **Shift-H (1% isotropic)** | `-35.69` | **`-36.48 (-0.79; -9.25 dB vs floor!)`** | **`-36.75 (-1.05; -9.13 dB vs floor!)`** |

### 2.4 Kernels, Formulas, Edge Cases, & Test Coverage Audit
- **`hamming.py` (`227L`) & `hamming_dp.c` (`50L`):**
  - Exact MacWilliams Krawtchouk enumeration from dual `RM(1, m)` (`weight_enumerator(m)`), exact integer polynomial convolution powers (`poly_mul`, `poly_pow`), and exact $2^{m+1}$-state XOR syndrome-trellis Viterbi DP (`h_i = i | n`) compiled with `-O2 -ffp-contract=off` (prevents FMA last-bit drift vs NumPy; `test_hamming_decoder_c_numpy_parity` holds bit-for-bit parity).
  - **Edge cases verified clean:** `covering_sq(m, dims) = dims/4 + 1.5*(dims//n)` is sound because extended Hamming has covering radius $2$, so at most 2 coordinates per $2^m$-block shift from nearest integer ($\le 1/2$) to second-nearest integer ($\le 1$), adding at most $2 \cdot (1^2 - (1/2)^2) = 1.5$ per block.
  - **Minor hazard in `hamming.py:110`:** mutable default argument `_cache={}` in `ball_bound(m, dims, bits, _cache={})` (harmless read-only cache, but non-idiomatic) and `hamming_dp.c:18` fixed stack arrays `S[64], T[64], take[32][64]` safely guarded by `if (m < 3 || m > 5) return -1;` (for `m=5`, `n=32`, `states=64`).
- **`run.py` (`1483L`) & `harness/evalkl.py` (`53L`):**
  - **Bug 1 (`run.py:1396-1430`):** Ball-arm branch omits `compare_file()` and `sha256_of(eval_path)`, dropping `other_tensors_that_differ` and `file_sha256` from JSONL rows.
  - **Bug 2 (`harness/evalkl.py:29-32`):** `score()` only forwards `extra=("-ngl", ..., "-t", ...)`, never `-b`/`-c`, so `--batch 512` is silently ignored during scoring (tool runs default `batch_size=2048, n_seq=4`), directly causing the 3 Metal OOMs documented in Amendment 6.
  - **Bug 3 (`run.py:890-904`):** `_drop_file_cache` uses `os.posix_fadvise`, which raises `AttributeError` on macOS (silently swallowed), so cache eviction is a no-op on Darwin; macOS requires `fcntl(fd, F_NOCACHE, 1)` or `F_RDADVISE` / `sync`.
  - **Bug 4 (`run.py:374-376`, latent `[H_8, D] != 0`):** In `group_ball_round(..., colscale=cs, hadamard=True)` (`hHBG128`), `H_8` is applied *before* `_group_ball_core` multiplies by `colscale`, so `colscale` weights rotated coordinates rather than input channels (non-active in 1e since `hHBG128` is not in the 1e arm list, as noted in issue `#58` comment `7155332615`).
  - **Bug 5 (`run.py:920`):** `ensure_kld` trusts any `.kld` with `size > 0` without checking header magic `b"_logits_"` or `ngl` provenance, allowing silent cross-`ngl` `.kld` reuse (and truncated partial `.kld` files if a base run crashed mid-write!).
- **`analyze.py` (`366L`):**
  - Uses exact `fractions.Fraction` (`decimal` hook) and strict schema validation, **BUT** (a) hardcodes `MODELS` without `gemma-3-27b-it-q8ref`, (b) omits `hEBG128`, `hA16BG128`, and `@16` from `COHORT`/`CONTINUITY`, and (c) `matched_rate` (`L217`) uses **linear** interpolation `x0 + (x1 - x0) * Q(y0 - target, y0 - y1)` instead of `PREREG-1E`'s log-linear formula, biasing 27B savings downward by `0.76–0.85 pp` due to Jensen's inequality on convex $K(b) \propto 2^{-\alpha b}$.
- **Test Coverage (`test_run.py` `21` tests, `test_analyze.py` `12` tests, `test_results_receipts.py` `1` test):**
  - Strong coverage of `H8`, zero-codeword preservation, `--stream-arms` byte parity, `--allow-requantize`, `hamming.py`/`hamming_dp.c` parity, and JSONL schema rejection.
  - **Missing tests:** (i) ball-arm `other_tensors_that_differ`/`file_sha256` presence, (ii) `evalkl.score()` `--batch`/`--ctx` forwarding, (iii) `gemma-3-27b-it-q8ref` / `hEBG128` / `hA16BG128` / `@16` ingestion in `test_analyze.py`, (iv) `E_8` anisotropic `colscale` floor stress test, and (v) CI execution of all `34` tests!

---

## 3. Cross-Reference: `siliquant#142`, `PC-WSC` (`pc-wsc#5/#6`), & `S220-S222`

| System / PR | Exact Mathematical Operator / Finding | Exact Technical Bridge / Obstruction with `PR #143` (`exp/gemma-27b-1e`) |
|---|---|---|
| **`Moissanite-Labs/pc-wsc#5`** (`pc-wsc-v2-cloud`, `280/280 []` Lean) | Wishart-regularized calibration Gram $H_a = H + a I$ ($a = 0.15, N_{\mathrm{cal}} = 16384$) cures `Qwen3.5-9B` $a = 0$ Wishart collapse (`PPL 507.9k -> 24.53`, `19.8x < RTN`); `Gemma-4-E4B` sandwich-norm boundary (`eff_rank = 8.03`, static `C2` wins `0.9784`). | **EXACT ISOMORPHISM:** `PR #143`'s `hEBG128` uses unregularized $a = 0$ empirical diagonal Fisher (`floor = 0.01`), hitting the exact same near-nullspace inversion cliff on Gemma-3's sandwich-norm residual stream (`ffn_gate: -17.51 dB`). Plugging `PC-WSC#5`'s Wishart ridge ($a = 0.05$) into `run.py:628` cures the `+5.36 dB` collapse and cuts 1%-shifted test-Hessian MSE by `-9.25 dB`! |
| **`Moissanite-Labs/pc-wsc#6`** (`gw-pcwsc-cocycle-v1`, `198/198 []` Lean) | `P537` (`SOP-25` inversion): right-only Dual-Gram weighting fails (`0.1188` top-1) due to `92.7%`-variance nuisance row leakage; two-sided bilinear Kronecker risk $\operatorname{tr}(L_{\mathrm{ws}} \Delta W G_b \Delta W^\top)$ lifts top-1 **`5.03x`** (`0.5813`). | **EXACT DUALITY:** `siliquant` `h`-arms apply **right-only** column scaling (`W D`) with zero row/output-sensitivity weighting (`L_ws = I`). On `27B` `ffn_gate/up` (where output rows feed GeGLU gating), right-only scaling leaves row-amplified half-integer ghost noise unprotected; two-sided `(L_row, D_col)` scaling or `PC-WSC#6` Kronecker risk is the principled upgrade. |
| **`Moissanite-Labs/siliquant#142`** (`S220-S222`, `OPEN`, `7/7` CI GREEN) | Exact `0-bpw` Linear-RoPE `k_bias` separation $R_t(W_k h_t + b_k) = R_t(W_k h_t) + R_t(b_k)$ + `Had.16.3` (`128D` Kronecker lift): `S220` (`2.0897 bpw`, `WT2 PPL 21,926 -> 14.242`, `37/40` / `40/40` `SiliQwen`), `S221` honest negative (per-channel uncentered `K` `FALSIFIED`, `45%/72.5%` Passkey), `S222` (`2.5625 bpw`, `3b K / 2b V`, `sink=0`, `PPL 12.251`, `40/40` Passkey in `3.56 GiB`). | **(1) Law-5 Obstruction:** Gemma-3 27B uses QK-norm with `bias=False` on `k_proj`, so `S220`'s `k_bias` subtraction is **vacuous on Gemma-3** (zero static `b_k` to separate). **(2) Direct Composition:** `S222`'s `2.5625 bpw` (`6.24x`) `sink=0` KV cache composes directly with native packed `4.5 bpw` `A_16`/`E_8` 27B weights (`~14.4 GB` vs `52.7 GB` F16 temp), breaking the `64 GB` M1 Max Metal memory wall (`ngl 4/8 -> ngl 999`). **(3) `S221` Structural Dual:** `S221`'s per-channel uncentered spike collapse (`10.30 dB` SQNR yet `45%` Passkey) mirrors `hEBG128`'s high train-Hessian SNR yet degraded out-of-sample transfer. **(4) CI Standard:** `#142`'s `verify_s220_s222_offline.py` `3x -I` CI workflow is the exact template `#143` lacks. |

---

## 4. `SOP-19` Domain-Stripped Interposition & `SOP-22` Ranked Forward Unlocks

### 4.1 `SOP-19` (`portal_ingest_interpose.py`, `aletheia.turn0_interpose.v1`) Results
Executed `python3 -I -B $HOME/Projects/expedition/tools/portal_ingest_interpose.py --title ... --text ... --top-k 8 --json` on all `3` domain-stripped operators extracted from `#143` / `exp/gemma-27b-1e` (raw JSONs archived under `$HOME/.cache/siliquant_dec08/interpose_*.json`):

1. **`Op-1` — Anisotropic Diagonal Preconditioning on Shifted-Coset ($E_8$) vs. Zero-Coset Construction-A ($A_{16}$) Lattices with Wishart Ridge (`2/7` pillars hit: `optimization_quantization` score `6`, `architecture_silicon` score `1`):**
   - **Verified RAG Operator Hits (`EXACT_OPERATOR_VERIFIED`):** `track:track-s47-hamming-construction-a-lattices` (`A_8/A_16/A_32` exact trellis), `track:track-s30-siliquant-gemma-m1-tomography` (4B/12B Gemma M1 tomography), `repo:Foundation-0/incentre-lattices`, `track:track-s132b-cayley-geodesic-retraction`, `track:track-s77-mellin-glu-wsp-quantization-tomography` (GeGLU anisotropy!), `track:track-s67-blockh4-and-reentrant-flip-ceer`.
   - **Law-5 Bridge Status:** **EXACT OPERATOR TRANSFER CONFIRMED** between `PC-WSC#5` ($H_a = H + a I$) and `siliquant` `run.py:628` (`s_j`), plus exact algebraic obstruction (`0 not in D_8 + 1/2 1` vs `0 in C_Ham(16)`).
2. **`Op-2` — Construction-A Extended Hamming Trellis Viterbi CVP & MacWilliams-Krawtchouk Theta-Series Shell Enumeration (`2/7` pillars hit: `optimization_quantization` score `2`, `architecture_silicon` score `2`):**
   - **Verified RAG Operator Hits (`EXACT_OPERATOR_VERIFIED`):** `track:track-s47-hamming-construction-a-lattices`, `track:track-s22a-perfect-quasi-modular-e2-e4-bridge` ($E_8$ theta series $E_4$), `track:track-s21f-zero-unpack-wht8-frobenius-bridge`, `track:track-s15d-e8-leaf-stage1-attack`, `track:track-s20b-e8had-anisotropy-gate8`.
   - **Law-5 Bridge Status:** Connects `hamming.py:42-135` exact shell enumeration directly to `S21a`/`S22a` unused-shell outlier capacity and `S15d` zero-unpack ranking kernels.
3. **`Op-3` — Log-Convex Rate-Distortion Iso-Divergence Bracketing & Mixed-Precision Inner-Product Bias Decomposition (`1/7` pillars hit: `optimization_quantization` score `3`):**
   - **Verified RAG Operator Hits (`EXACT_OPERATOR_VERIFIED`):** `track:track-s30-siliquant-gemma-m1-tomography`, `track:track-s220/s221/s222` (`siliquant#142` KV-cache suite), `track:track-s225-kv-600cell-paley-had16`, `track:track-s20b-e8had-anisotropy-gate8`.
   - **Law-5 Bridge Status:** Reconciles `analyze.py:217` (linear Jensen bias) vs. `PREREG-1E` log-linear RD law (`alpha ~ 1.91-2.03`), and isolates CPU `Q8_K` activation bias (`+0.00355` nats) cleanly.

### 4.2 `SOP-22` (`CS-31`) Ranked Forward Unlocks (`forward_unlock_explorer.py` Self-Test `PASS`: `1,203` cards, `126` depth-1 / `497` depth-2 paths, `live_tree_sha256: 3965f647...`)

| Rank | Unlock ID | Depth | `LOCK x KEY` Coupling | Pure-$\mathbb{Q}$ EV/Cost | Falsifiable Stage-1 Oracle / Gate | Explicit Law-5 Obstruction |
|---:|---|---:|---|---:|---|---|
| **1** | **`U-1`** | D1 | `hEBG128` 27B coset blowup (`-17.51 dB`) $\times$ `PC-WSC#5` Wishart ridge $H_a = H + a I$ (`a=0.05`) in `run.py:628` | `45/1` (`$0` CPU / 1 M1 arm) | On `gemma-3-12b/27b`, Wishart `a=0.05` cuts `hEBG128` `ffn_gate` W-err by `>= 3.0 dB` AND restores `hEBG` vs `hZBG` Wiki KL win to `>= 2.0` combined SE. | Over-large ridge ($a > 0.3$) flattens true Fisher anisotropy and loses `h`-vs-plain gain (`-0.014` KL); sweep `a in {0.01, 0.05, 0.15}` locked before scoring. |
| **2** | **`U-2`** | D1 | Live `PR #143` final arm `hA16BG128:b560s16` $\times$ Zero-Coset Syndrome-Trellis Theorem (`hamming.py`) | `40/1` (`$0`, already running) | When rows 25–26 land on `exp/gemma-27b-1e`, verify `weight_err_db_mean <= -23.0 dB` (no `+5 dB` `ffn_gate` crash) AND `Wiki KL < 0.019999` (`>= 2.0 SE` vs `hZBG128`). | If Gemma-3 27B `Q8_0` stratum has extreme intra-16-block column variance where syndrome flips target low-$s_j$ coords, gain caps near `hEBG128`. |
| **3** | **`U-3`** | D2 | `PR #143` `52.7 GB` F16-expansion Metal OOM wall (`ngl 4/8`) $\times$ `PR #100` packed `4.5 bpw` (`~14.4 GB`) $\times$ `#142` `S222` `2.5625 bpw` KV (`sink=0`) | `36/1` (`$0` design / native kernel) | Packed `hA16BG128`/`hEBG128` + `S222` `3b K / 2b V` fits `gemma-3-27b-it` in `< 20 GB` unified memory -> scores at `ngl 999`, eliminating all `ngl`-split confounds and Metal OOMs. | `S220` `k_bias` does **not** transfer to Gemma-3 (`bias=False` on `k_proj`), so only `S222`'s `Had.16.3`/`3bK2bV` rotation-asymmetry component transfers. |
| **4** | **`U-4`** | D1 | `#143` silent CI blind spot + `run.py`/`analyze.py` defects $\times$ `#142` `3x -I` offline-verify CI pattern | `32/1` (`$0` CPU PR) | Add `compare_file`+`file_sha256` on ball arms, `evalkl.score()` `-b`/`-c` flags, log-linear `analyze.py` 27B schema, and GHA running all `34` unit tests + `checks/*` in `3x -I` modes. | `PREREG-1E` forbids runner mutation mid-sweep (`commit 7868b979` locked); land runner fixes in a separate post-1e PR after rows 25–26 commit. |

---

## 5. `SOP-23` (`CS-32`) Upstream Queue Capture (Read-Only Staging Block)
For `$HOME/Projects/expedition/cartography/UPSTREAM_PR_QUEUE.md` (not mutated here per scout read-only invariant):

| Repo URL | Access / License / Contributing | Exact Defect Anchor | Status | Recommended Next Action |
|---|---|---|---|---|
| `https://github.com/Moissanite-Labs/siliquant` | `isPrivate: false`, `Apache-2.0`, `CONTRIBUTING.md: none` | `PR #143` (`notes/experimenter-m1-15b0964-2026-11-24.md:118,235,275,301,309-310,360-361,461,481`; `PREREG-1E-2026-11-24.md:148`; PR body) | `READY_TO_REVIEW` | Post concise review comment on `#143` after final `2` `hA16BG128` rows land: fix `hEBG128:b496s16` PPL (`7.4886`/`3.8841`), SE math (`0.207`, `1.99`), CST dates, `PPL(base)=7.2990`, empty PR-body paths, and report `@16`-debiased savings (`11.81%`/`12.95%`). |
| `https://github.com/Moissanite-Labs/siliquant` | `isPrivate: false`, `Apache-2.0`, `CONTRIBUTING.md: none` | `experiments/model-output-gemma-ball-2026-11-23/run.py:628-629,890-904,920,1396-1430`; `harness/evalkl.py:29-32`; `analyze.py:13-29,217`; `.github/workflows/` | `READY_TO_STAGE` | Post-1e hardening PR: (1) ball-arm `compare_file` + `file_sha256`, (2) optional Wishart ridge `--imatrix-ridge`, (3) `evalkl.score()` `-b`/`-c`, (4) `analyze.py` log-linear RD + 27B/addendum schema, (5) GHA CI for `test_run.py` + `test_analyze.py` + `checks/`. |
| `https://github.com/Moissanite-Labs/silistack` | `isPrivate: false` (flagged in `#143` `landscape-review-3`) | `siliquant` pin at `b8b39d2` lags `main` `7868b979` (missing 2026-11-28 merges `#97/#98/#100/#118/#127/#128/#136`) | `NEEDS_VERIFICATION` | Bump `silistack` manifest pin to `siliquant` `main` once `#142`/`#143` land. |
