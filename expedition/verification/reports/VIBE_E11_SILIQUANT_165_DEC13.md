# Blinded European Adversarial Audit (`VIBE-E11`) — `Moissanite-Labs/siliquant#165`

- **Audit ID:** `VIBE-E11`
- **Target PR:** `Moissanite-Labs/siliquant#165` (`feat/sleep-consolidation-nanbeige43-part2`)
- **Target Commit:** `bfbb008b47bc21a1d61ff483719c6128ea1a4036`
- **Blinded Reviewer:** `vibe/mistral-large-4-0` via `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360` (`rc=0`, `130.6 s`, `0` vendor/model/tier/CLI/internal-ID identifiers in blinded prompt, isolated read-only snapshot `$HOME/.cache/aletheia-snaps/sq165_audit/` cleaned up post-verdict)
- **Date (UTC):** `2026-12-13`
- **Verdict:** **`PASS_WITH_NITS`** (`0` blockers, `2` minor reviewer nits + `3` non-blocking corroboration notes)

---

## 1. CI & CodeQL Status on `bfbb008b47bc21a1d61ff483719c6128ea1a4036`

- **GitHub Actions CI (`gh pr checks 165 -R Moissanite-Labs/siliquant`):** **12/12 PASSED** (`0` failing, `0` cancelled, `0` skipped, `0` pending; PR state `OPEN`, `MERGEABLE`).
  - `Verify Sleep-Consolidation Nanbeige4.3-3B Part 2 Study` (`26 s`): `PASS`
  - `CodeQL/Analyze (python)` (`2m32s`), `CodeQL/Analyze (c-cpp)` (`1m10s`), `CodeQL/Analyze (actions)` (`35 s`), `CodeQL` (`2 s`): `PASS` (*"No new alerts in code changed by this pull request"*)
  - `CI/cpu-parity-and-hygiene` (3 jobs), `Verify H8-D Commutator`, `Verify BF16 TBE & bf16x`, `Verify Gemma Ball Runner`, `site hub check`: all `PASS`
- **CodeQL Alert `#6` (`py/clear-text-logging-sensitive-data`):** **`FIXED`**
  - Originally flagged on prior commit `64dd4a81c1339b66fb9d0376ebb6ba902fd63d22` at `studies/sleep-consolidation-nanbeige43-part2/python/verify_sleep_part2_receipts.py:1395`.
  - GitHub API (`repos/Moissanite-Labs/siliquant/code-scanning/alerts/6/instances`) reports `state: "fixed"` on `refs/pull/165/head`, resolved by commit `bfbb008b47bc21a1d61ff483719c6128ea1a4036` (renaming `billing_usd` / `verify_billing_and_unrun_stages` to `compute_spend_usd` / `verify_compute_spend_and_unrun_stages` and updating `SHA256SUMS`).
  - Repo-wide open CodeQL alerts: **`0`**.
- **Independent Local Verification on Read-Only Snapshot (`bash check.sh`, `PYTHONDONTWRITEBYTECODE=1`):** **`ALL CHECKS PASSED`** (`16 s`)
  - `[1/5]` `0` bare `assert`s in `verify_sleep_part2_receipts.py`
  - `[2/5]` `8/8` `SHA256SUMS` entries `OK`
  - `[3/5]` 3-mode isolated verifier parity (`-I -B`, `-I -O -B`, `-I -B -W error`): byte-identical
  - `[4/5]` Adversarial mutation suite: **`96/96` AST mutants killed** (`80` positive + `16` negative, `0` survivors) and **`54/54` receipt tamper mutants killed** (`27` RAISE `F01..F27` + `27` FLIP `FL01..FL27`, `0` survivors)
  - `[5/5]` Bytecode-free tree verified

---

## 2. Objective-by-Objective Audit Summary

| # | Audit Objective | Blinded Reviewer Status | Corroborated Assessment |
| :-: | :--- | :--- | :--- |
| 1 | Exact Mathematical & Numerical Fidelity | **PASS** | All 28 percentages, ratios, NVML counters, compute spend, and Theorem-4 AM–GM algebra match verbatim logs & `stage_p0_baseline.json` to rounding precision. |
| 2 | Honest Disclosure of Caveats & Unrun Stages | **PASS** | `null_unif_aggr` BF16 win, `6/16 -> 5/16` 4-bit prompt drop, 3-bit gap vs Part-1 hard-SHY (`2.33749` vs `1.6794`), missing runner script hash split, and `P1c/P2a/P2b/P3` `UNRUN` + `weights_sha256_after: null` are disclosed cleanly without spin. |
| 3 | Verifier, Mutation Suite & Packaging Rigor | **PASS_WITH_NITS** | `0` bare asserts, `96/96` AST + `54/54` tamper mutants empirically verified, `SHA256SUMS` valid, `0` weights/secrets/host-paths/internal IDs. Minor nits on `>=48` floor vs `96` claim and minor unasserted fields. |
| 4 | Security & Static-Analysis Audit | **PASS** | CodeQL alert `#6` resolved (`0` open alerts); CI workflow has `permissions: contents: read`, SHA-pinned actions, `persist-credentials: false`, path-scoped triggers, `timeout-minutes: 10`; `check.sh` uses `set -euo pipefail`, `mktemp -d` with trap cleanup, safe quoting. |

---

## 3. Exact Mathematical & Numerical Verification

1. **Operator & AM–GM Contraction Bound:**
   - $W_{\mathrm{WT}}(a, \gamma) = W\bigl(I - (1-\gamma)\,a(H+aI)^{-1}\bigr)$ reduces to $W$ at $\gamma = 1$.
   - Writing $\Delta W = -(1-\gamma)\,W\,a(H+aI)^{-1}$, $\operatorname{tr}(\Delta W H \Delta W^\top) = (1-\gamma)^2 \operatorname{tr}\!\bigl(W\,a^2 (H+aI)^{-1} H (H+aI)^{-1} W^\top\bigr)$. For every eigenvalue $\lambda \ge 0$ of $H \succeq 0$, AM–GM gives $(\lambda + a)^2 \ge 4 a \lambda \implies \frac{a^2 \lambda}{(\lambda + a)^2} \le \frac{a}{4}$, yielding $\operatorname{tr}(\Delta W H \Delta W^\top) / \|W\|_F^2 \le (1-\gamma)^2 a / 4$.
   - Across all 10 grid configs in `receipts/hf_job_stdout.log:71-80`, $\max \texttt{amgm\_max\_r} = 0.8173 \le 1.001$.
2. **Gibbs Spike Elimination:**
   - Baseline `global_max_abs = 1.414062` (`stage_p0_baseline.json:173`, `hf_job_stdout.log:59`).
   - Across all 10 `WT-NREM` grid points, `8/10` hold `1.4141` verbatim and worst `2/10` (`wt_a5e-2_g0.50`, `wt_a1.5e-1_g0.50`) reach `1.4219` (`+0.5516%` vs `1.4141`), strictly below `1.45` and eliminating Part 1's hard-cutoff spike (`2.296875`, `+62.43%`).
3. **BF16 Selectivity & Aggressive-Dose Caveat (`hf_job_stdout.log:76-94`):**
   - `wt_safe_1` (`wt_a1e-2_g0.75`): KLD `0.04752` (`9/16`) vs `null_unif_frob` `0.08252` (`-42.414%`, claimed `-42.41%`) and `null_rand_spd` `0.15294` (`-68.929%`, claimed `-68.93%`).
   - Aggressive BF16 caveat honestly reported (`STUDY.md:16,66,73`): `null_unif_aggr` beats `wt_aggr` in BF16 (`0.69412`, `6/16` vs `0.94594`, `4/16`).
4. **4-Bit & 3-Bit RTN Showdown (`hf_job_stdout.log:83-94`):**
   - **4-bit RTN:** `base` KLD `0.47453` (`PPL 35.2420`, `6/16`); `wt_safe_1` KLD `0.45929` (`-3.2116%`, claimed `-3.21%`, `PPL 35.7735`, `5/16`); `wt_safe_2` KLD `0.46102` (`-2.8470%`, claimed `-2.85%`, `PPL 34.3582`, `5/16`); all 4 nulls worse (`>= 0.49421`: `+4.15%`, `+12.33%`, `+102.45%`, `+283.75%` — all exact). Caveat (`6/16 -> 5/16` prompt drop while `null_rand_spd` hits `8/16`) explicitly reported (`STUDY.md:17,92`).
   - **3-bit RTN:** `base` KLD `3.59069` (`PPL 467.2556`, `0/16`); `wt_aggr` KLD `2.33749` (`-34.9014%`, claimed `-34.90%`, `PPL 137.7744`, `3.3915x` lower, `1/16`), beating all 4 nulls (`>= 3.21750`: `-10.18%`, `-10.39%`, `-6.97%`, `+16.61%` — all exact). Gap vs Part-1 hard-SHY (`1.6794`) honestly disclosed (`STUDY.md:18,95`).
   - **Bit-width scaling:** Optimal `a_rel` shifts `5e-2 / 1e-2 = 5.0x` upward from 4-bit to 3-bit (directionally tracking $4^{-3}/4^{-4} = 4.0\times$ on the discrete 5-point grid; appropriately qualified in `STUDY.md:3,94-95`).
5. **Stage `P0` NVML Telemetry & Compute Spend (`stage_p0_baseline.json:286-303`, `hf_job_execution_metadata.json:2-16`):**
   - `12613.232 / 3600 = 3.503676 Wh` (claimed `3.50368 Wh`); `12613.232 / 148477 = 0.084951 J/tok`; `148477 / 12613.232 = 11.771527 tok/J`; `55.406 * 227.65 = 12613.176 J` (`rel_err = 4.4e-6`).
   - `1676 * 0.80 / 3600 = $0.372444`; `1680 * 0.80 / 3600 = $0.373333`.
   - `P1c`, `P2a`, `P2b`, `P3`, and `P3_zero_weight_drift` strictly labeled `UNRUN` (`weights_sha256_after: null`), zero fabricated/extrapolated values.

---

## 4. Findings (`BLOCKER` / `NIT` / `NOTE`)

### Blockers
- **None (`0`).**

### Nits (Non-Blocking)
1. **Verifier AST Mutant Threshold vs. Advertised Count** (`python/verify_sleep_part2_receipts.py:1255,1347,1374` vs. `STUDY.md:122`, `.github/workflows/sleep-consolidation-part2-ci.yml:33`):
   - The verifier asserts `len(sites) >= 48` as its floor guard while `STUDY.md` and CI advertise `96/96`. Live `check.sh` execution confirms the exact count is indeed `96/96` (`80` positive + `16` negative, `0` survivors), so there is no falsity, only a looser floor check than the documented count.
2. **Unverifiable Approximate Speedup Claim** (`STUDY.md:31`):
   - *"roughly `6x` faster than full `eigh`"* references Part 1's timing, which is not archived inside the Part-2 receipts (clearly hedged as *"roughly"*).

### Notes (Observations & Provenance Scope)
1. **GPU Execution Script Not Committed in PR #165:** The runner script referenced by `script_sha256 = 6b9b63002237c1e6908f1fe8ab20a03b8bd48a7a188df16b80c36ac383dd4301` (`run_lpi59_sleep_part2.py`) is not included among the 11 files in PR #165, so only its provenance hash — not its source code — can be verified from the PR tree. `STUDY.md:11,25` and `preregistration.json:35,189` disclose the provenance split honestly; including a sanitized copy in a follow-up completion PR would close the full source-to-receipt loop.
2. **Minor Verifier Coverage Observations:**
   - `parse_stdout_log` extracts `p0_line["global_max_abs"]` (`verify_sleep_part2_receipts.py:159`), but `verify_log_crosscheck` (`lines 608-618`) does not assert it against `stage_p0_baseline.json:173` (both are `1.414062`).
   - `check_neutral_bytes` (`lines 1384-1388`) guards the 5 JSON/log files but skips `STUDY.md` (independent scan confirmed `STUDY.md` has zero path/secret/internal-ID leaks).
   - `AST_MUTATION_TARGET_FUNCS` (`lines 1145-1153`) covers the 5 core grading/integrity functions (excluding helper parsers `parse_stdout_log`, `select_wt_configs_deterministic`, and `check_neutral_bytes`).
3. **Blinded Reviewer Transcript Auditability:** All 11 snapshot files were verified read in full via parallel `read_file` tool calls (`VIBE_E11_SQ165_RAW.log`); one attempted bash tool call was cleanly rejected by the read-only sandbox. Note that Vibe's line-number citations for `hf_job_stdout.log` (`110–132`) reflect `\r`-split tqdm carriage-return lines versus `\n`-only line numbering (`71–95`); all quoted numerical values match identically.

---

## 5. Blinded Reviewer Verbatim Final Report

Saved at `scratch/VIBE_E11_SQ165_FINAL_MSG.md` (raw JSON transcript at `scratch/VIBE_E11_SQ165_RAW.log`):
- Verdict: **`PASS_WITH_NITS`** (`0` blockers; Objectives 1, 2, 4 `PASS`; Objective 3 `PASS_WITH_NITS`).
