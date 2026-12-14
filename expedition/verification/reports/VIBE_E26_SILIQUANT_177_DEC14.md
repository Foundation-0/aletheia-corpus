# Blinded Adversarial RO Audit Report — `Moissanite-Labs/siliquant#177` (`VIBE-E26`)

- **Target PR:** [`Moissanite-Labs/siliquant#177`](https://github.com/Moissanite-Labs/siliquant/pull/177) (`feat/silinkling-3-0-compound-study`, strictly add-only `17` files: `.github/workflows/silinkling-3-0-compound-ci.yml` + `16` files under `studies/silinkling-3-0-compound/`)
- **Audited PR Commit:** `2a8a58b6a0d366993287b0462351a6bdb37d2cea` (`state=OPEN`, `mergeable=MERGEABLE`, `isDraft=false`, `17` added files, `11,040` additions, `0` deletions, strictly add-only, `WEIGHTS=0`; all `17/17` exported files git-blob-SHA verified against GitHub PR files API)
- **Live HF Ancestry & NO-GO Honesty (Metadata-Only, Zero Weight Downloads):**
  - Parent [`ahrazzle/SilInkling-2-Mini-FormA`](https://huggingface.co/ahrazzle/SilInkling-2-Mini-FormA): live `sha = 5c3f5a3cbcacfecc98e491e77d762a510f211bb8` (`5c3f5a3cbc` exact match; `private=false`, `gated=false`, `disabled=false`).
  - Sibling [`ahrazzle/SilInkling-2.0`](https://huggingface.co/ahrazzle/SilInkling-2.0): live `sha = 72792978f55a44b7625a73a808d2f6435db8736a` (`72792978f5` exact match; `private=false`, `gated=false`, `disabled=false`).
  - Public `ahrazzle` `SilInkling` listing returns solely `SilInkling-1.0`, `SilInkling-2.0`, and `SilInkling-2-Mini-FormA` — **zero** `SilInkling-3*` checkpoint published, confirming honest fail-closed `NO-GO` (`HELD_FAIL_CLOSED`).
- **Audit Date (UTC):** `2026-12-14`
- **Blinded Reviewer:** `vibe/mistral-large-4-0` (`vibe 3.2.1`, `--model mistral-large-4-0 --thinking low --enabled-tools read_file --auto-approve --max-turns 35 --time-limit 360 --output text`, `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `0` bash/shell/write calls, 100% blinded `6,528 B` prompt mechanically verified `0` model/vendor/tier/CLI/internal-ID/host-path leaks; `VIBE_RC=0`, `outcome=finished`, `100.4s`, `steps=10`, `807,259` input / `647,168` cached / `7,150` output tokens, `cost_usd=0.0`, `25` unique `file_system.read_file` calls inspecting all `18/18` snapshot files end-to-end)
- **Snapshot Lifecycle:** Exported exact `2a8a58b6a0d366993287b0462351a6bdb37d2cea` PR tree (`17/17`) + `PR_177_BODY.md` (`18` files / `466,624 B` total) into `$HOME/.cache/aletheia-snaps/sq177_audit/` (`chmod -R a-w`); post-verdict cleaned up via `chmod -R u+w` + `rm -rf "$HOME/.cache/aletheia-snaps/sq177_audit"` (non-empty parent `$HOME/.cache/aletheia-snaps` held an active sibling audit dir and was safely left intact by `rmdir`).
- **Live GitHub CI (`gh pr checks 177 --repo Moissanite-Labs/siliquant`):** **12/12 GREEN** (`0` failing, `0` pending, `0` cancelled, `0` skipped) — `Verify SilInkling-3.0 Ancestry-First Compound Study` (`9s`), `CI/cpu-parity-and-hygiene` (`3` jobs), `CodeQL/Analyze (actions, c-cpp, python)` + `CodeQL`, `site hub check/hub-check` (`6s`), and `3` sibling study verifiers.

---

## 1. Verdict & Blockers

- **OVERALL VERDICT:** **`PASS_WITH_NITS`** (**`0` blockers**, **`0` majors**, **`1` minor**, **`4` info**).
- **Blinded Reviewer (`vibe/mistral-large-4-0`) Verdict:** **`PASS_WITH_NITS`** (`0` blockers, `0` majors, `1` minor, `2` info; all `18/18` snapshot files read in full via `25` `file_system.read_file` calls, `0` bash/write calls).
- **BLOCKERS:** `None`

---

## 2. Independent Mechanical Reproduction (Offline CPU + Live HF Metadata Check)

Executed on an isolated temporary writable copy prior to `chmod -R a-w` (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, `HF_HUB_OFFLINE=1` for local checks, `<200 MiB` RAM, temporary copy removed immediately post-check):

- **Study `SHA256SUMS`, `WEIGHTS=0` & 3-Mode R4 Parity (`bash check.sh`, `RC=0`):**
  - `14/14` `SHA256SUMS` entries `OK` (all study files except `.gitignore` and `SHA256SUMS` itself); `WEIGHTS=0` confirmed (`0` `.safetensors`/`.bin`/`.pt`/`.pth`/`.slqw`/`.gguf`/`.ckpt`/`.onnx`/`.npy`/`.npz`); `0` `__pycache__`/`.pyc` artifacts created.
  - `python/verify_silinkling3_receipts.py` produced byte-identical `2,430 B` JSON stdout (`status="VERIFIED_FAIL_CLOSED_NOGO"`, `final_ship_verdict="NO-GO"`, `gate_a_keep_loop_rem=false`, `gate_b_ship_go=false`, `d_min_exact=2`) and `0 B` stderr across `-I -B`, `-I -O -B`, and `-I -B -W error` (`RC=0` in all 3 modes).
  - `python/test_mutants.py` produced byte-identical `790 B` JSON stdout (`status="ALL_MUTANTS_KILLED"`, `mutants_killed=7`: `M1_prereg_sha_tamper`, `M2_arm3_item_forgery`, `M3_forged_go_verdict`, `M4_delta_sha_tamper`, `M5_gate_boundary_checks` [`KILLED_ALL_3_BOUNDARIES`], `M6_schmitt_invalid_thresholds`, `M7_ast_zero_bare_asserts`) and `0 B` stderr across all 3 modes (`RC=0`).
- **AST & Hygiene Scan (`18/18` snapshot files):**
  - `0` bare `assert` (`ast.Assert`) across all `5` Python files (`configuration_siliquant_inkling2.py` `32L`, `modeling_siliquant_inkling2.py` `3,018L`, `run_silinkling3_compound.py` `3,594L`, `test_mutants.py` `184L`, `verify_silinkling3_receipts.py` `366L`).
  - `0` internal IDs (`Track S*`, `EXP-*`, `LPI-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `KG-*`, `VIBE-E*`, `#45xx`, `#7xxx`), `0` host paths (`/home/`, `/Users/`, username), `0` secrets/tokens, `0` AI-vendor/CLI/swarm names, `0` `WC_PRIV`/`HOLD_PRIVATE_TOS` leaks, `0` `TODO`/`FIXME`/`XXX`/`HACK` markers.
- **Real `10 Hz` NVML Energy Telemetry & Verbatim Disclaimer (`5/5` GPU Stage Receipts):**
  - All `5/5` GPU stage receipts on `NVIDIA A100-SXM4-80GB` (driver `595.112.13`) record real `~10 Hz` NVML (`nvml_available=true`, `nvml_samples/nvml_wall_secs` = `9.88–9.97 Hz`, `nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`, `peak_vram_nvml_gib`):
    - `stage0_v2_baseline.json`: `96.097 W`, `4.556532 J/tok`, `0.219465 tok/J`, `23.05858 Wh` (`8,533` samples / `863.82s` = `9.88 Hz`).
    - `stage1_loop_rem_sweep.json`: `98.804 W`, `4.356645 J/tok`, `0.229534 tok/J`, `86.78680 Wh` (`31,390` samples / `3,162.15s` = `9.93 Hz`).
    - `stage2_arm_v2_baseline.json`: `233.643 W`, `10.860381 J/tok`, `0.092078 tok/J`, `46.52768 Wh` (`7,146` samples / `716.90s` = `9.97 Hz`).
    - `stage2_arm_v2_schmitt_pac.json`: `226.776 W`, `10.989372 J/tok`, `0.090997 tok/J`, `41.20404 Wh` (`6,515` samples / `654.10s` = `9.96 Hz`).
    - `stage2_arm_v2_loop_rem.json`: `111.439 W`, `4.495727 J/tok`, `0.222433 tok/J`, `20.59792 Wh` (`6,630` samples / `665.41s` = `9.96 Hz`; lower power & higher `22.65 tok/s` throughput under refactored hoisted `index_copy_` scatter path).
  - Verbatim uncontrolled-variable energy disclaimer (`"Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits)."`) confirmed in `run_silinkling3_compound.py:51-53` and all `5/5` GPU receipts (`STUDY.md` and `PR_177_BODY.md` do not make energy-savings claims).

---

## 3. Findings & Nits (Blinded Reviewer + Independent Mechanical Verification)

| # | Severity | Source | Verified Location | Finding & Concrete Evidence |
| :---: | :---: | :---: | :--- | :--- |
| **F1** | **minor** | Blinded + Mech | `studies/silinkling-3-0-compound/STUDY.md:21` vs `receipts/stage0_v2_baseline.json` (`rem_extraction`) & `python/run_silinkling3_compound.py:2000-2003, 2842-2844` | **Mislabeled leak metric in prose (`cal_leak_delta = 3.00e-8`):** `STUDY.md:21` writes `cal_leak_delta = 3.00e-8`, whereas `stage0_v2_baseline.json` records `"max_orth_leak": 3e-08` (alongside `"mean_cal_leak_rem": 0.0007626`, `"mean_cal_leak_rand_rem": 0.00055848`, `"mean_cal_leak_rand_raw": 0.01363566`). In `run_silinkling3_compound.py:2842-2844`, `cal_leak_delta` is the cross-stage re-extraction drift log message (`< 1e-3`), not the serialized `3e-08` orthogonality leak. Underlying `3e-08` value is exact; label should read `max_orth_leak = 3.00e-8`. |
| **F2** | **info** | Blinded + Mech | `studies/silinkling-3-0-compound/STUDY.md:56` vs `python/run_silinkling3_compound.py:3167-3193` | **No live Stage 2 Arm 4 (`v3_compound`) receipt:** Arm 4 (`v2_loop_rem + active Schmitt-PAC`) was skipped under remaining wall budget (`run_silinkling3_compound.py:3193`), leaving shadow monitoring (`shadow_latched=['p12']`) as the evidence for opt-in guard precision on Arm 3. Honest and non-blocking because Gate A already failed on `v2_loop_rem` (`19/20 < 20/20`) independently of Arm 4, and the shadow substitution is disclosed. |
| **F3** | **info** | Blinded + Mech | `python/verify_silinkling3_receipts.py:90-176` vs `python/run_silinkling3_compound.py:450-550` | **Simplified offline gate re-derivation:** `recompute_fail_closed_gates()` omits the optional `v3_compound_20p` (`beats_compound_vs_spac` / `spac_default_on_safe`) branch present in runtime `evaluate_release_gates()`. On the sealed data (where `v3_compound_20p` is `None`), both functions execute identical conditions and independently evaluate `gate_a_keep_loop_rem=False`, `gate_b_ship_go=False`, `selected_arm="v2_plus_schmitt_pac_only"`. |
| **F4** | **info** | Mech (+ Blinded note) | `STUDY.md:32, 66`, `PR_177_BODY.md`, `receipts/silinkling3_nogo_verdict.json:66` vs `verify_silinkling3_receipts.py:283, 340` | **`DreamRed` null ratio rounding (`9.76x` vs `9.77x`):** Exact rational ratio is `(6.286531 - 6.177972) / (6.286531 - 6.275415) = 108559 / 11116 = 9.76601...` (`9.766` in verifier output -> rounds to `9.77x`; dividing 3-decimal displayed percentages `1.727 / 0.177 = 9.757` yields `9.76x`). Cosmetic rounding only; conservative (`9.76 < 9.766`). |
| **F5** | **info** | Mech | `python/verify_silinkling3_receipts.py:267-269` vs `receipts/silinkling3_nogo_verdict.json:3-7` | **Offline conservation-hash cross-equality & NVML presence not asserted in verifier:** `verify_silinkling3_receipts.py` validates 64-hex length on Stage 0 hashes and SHA-256 seals of all 5 input receipts, without explicitly asserting `s0[*_sha256_before] == verdict["conservation_baselines"][*]` or NVML disclaimer presence. Mechanical verification confirmed exact bit-for-bit equality across `s0`, `verdict`, and `STUDY.md`, plus `5/5` NVML disclaimers; easy future hardening. |

---

## 4. Digit-by-Digit Parity Matrix (`PR_177_BODY.md` vs `STUDY.md` vs `preregistration.json` vs Sealed Receipts)

| Metric / Claim | Sealed Receipts / Live HF API | `STUDY.md` | `PR_177_BODY.md` | Status |
| :--- | :--- | :--- | :--- | :---: |
| Parent & sibling HF ancestry | `SilInkling-2-Mini-FormA@5c3f5a3cbcacfecc98e491e77d762a510f211bb8`; `SilInkling-2.0@72792978f55a44b7625a73a808d2f6435db8736a`; `0` `SilInkling-3*` published | Exact | Exact | EXACT |
| Preregistration SHA-256 | `40167d01368e842eb993270e4b50f7fb4ddb458c8d55d76e1ef18330828ae869` (all `6/6` receipts + `SHA256SUMS`) | Exact | Exact | EXACT |
| Conservation baseline SHAs | Router `8413cbd0a19b9a46...`; packed `d8e78f259a009d74...`; loop `e5809096f48bddeb...` -> delta `46dbca20b828bbaa...`; `48` BF16 `down_proj` (`14,155,776` params); `0/24` routers & `0` experts modified | Exact | Exact (`14.16M`) | EXACT |
| Stage 0 baseline (`stage0_v2_baseline.json`) | `syndrome_rows_init=1448`, `WT2 PPL=8.0434`, `DreamAmp=6.286531`, `AdvAmp=3.695837`, `concise_12=9/12`, `trap8@256=2/8`, `max_orth_leak=3e-08` | Exact (`F1` label) | — | EXACT (`F1`) |
| Stage 1 `loop_rem(0.75)` vs matched nulls | `WT2 KLD=0.001540` (orth `0.001370`, raw `0.002640`); `DreamRed=+1.7269%` (`9.766x` orth `+0.1768%`, raw `-0.385%`); `AdvAmp=-14.6493%` (`5.248x` orth `-2.791%`, raw `-3.896%`); `concise_12=9/12` (raw `8/12`); `trap8@256=3/8` (orth `3/8`, raw `2/8`) | Exact (`F4` `9.76x`) | Exact (`F4`) | EXACT (`F4`) |
| Stage 1 inner core pass ratio | `dream_core_p3_over_p1`: `0.806358 -> 0.846325` (`0.8064 -> 0.8463`) | Exact | — | EXACT |
| Stage 2 `v2_baseline` (`20p @ 2048`) | `20/20` (`4/4` clean, `16/16` trap), `0/20` stalls, `0` cutoffs, `0/4` clean FPR, `0` dwell viol., `14,001` tokens, `max_len=1,889` (`p15`); replay chatter `-50.0%` (`1` vs `2`) / `-96.552%` (`1` vs `29`) | Exact | Exact | EXACT |
| Stage 2 `v2_schmitt_pac` (default-on) | `18/20` (`4/4`, `14/16`, `-10 pp`), `0/20` stalls, `2` cutoffs (`p04` cut@`538`, peak `0.50767`, `8!=12`; `p12` cut@`798`, peak `0.51255`, `1!=30`), `0/4` clean FPR, `0` dwell viol., `12,076` tokens (`-13.75%`) | Exact | Exact | EXACT |
| Stage 2 `v2_loop_rem` (`eps=0.75`) | `19/20` (`4/4`, `15/16`, `-5 pp`), `1/20` stall (`p12` `2048` tok, peak `0.73531`, `12!=30`), `0` cutoffs, `0/4` clean FPR, `0` dwell viol., `15,072` tokens (`+7.65%`); per-prompt shifts `p02 375->1049 (+179.7%)`, `p04 970->982 (peak 0.45157)`, `p07 420->216`, `p13 1354->1124`, `p15 1889->1637`, `p16 1617->2042 (+26.3%)` | Exact | Exact | EXACT |
| Shadow `Schmitt-PAC` on `v2_loop_rem` | `shadow_latched=['p12']` (`1/1` precision & recall), `0/4` clean FPR, `0` dwell viol., `-85.714%` vs `single_high` (`1` vs `7`), `-97.674%` vs `single_mid` (`1` vs `43`) | Exact | Exact | EXACT |
| Fail-closed release gates & verdict | `gate_a_keep_loop_rem=False` (`total_non_regression_ok=False`), `gate_b_ship_go=False` (`total_ok=False`, `measurable_gain=False`), `final_ship_verdict=NO-GO`, `hf_publish_action=HELD_FAIL_CLOSED`, `shipped_eps=0.0` | Exact | Exact | EXACT |
| Real `10 Hz` NVML + disclaimer | `5/5` GPU receipts (`9.88–9.97 Hz`), verbatim uncontrolled-variable disclaimer in all `5/5` + `run_silinkling3_compound.py:51-53` | — (no energy claims) | — | EXACT |
| Verification harness & `7/7` mutants | `check.sh` 6/6 PASS, `14/14` `SHA256SUMS`, 3-mode byte-identical parity (`2,430 B` / `790 B`), `7/7` genuine mutants killed, `0` bare `assert`s across `5/5` `.py`, `WEIGHTS=0`, `12/12` live CI GREEN | Exact | Exact | EXACT |

---

## 5. Blinded Reviewer Raw Summary Excerpt (`vibe/mistral-large-4-0`)

> **VERDICT: PASS_WITH_NITS** (`0` Blockers, `0` Majors, `1` Minor, `2` Info)
>
> All 18 manifest files read in full (large Python files read in 750-line slices, `modeling_siliquant_inkling2.py` 3,018 lines and `run_silinkling3_compound.py` 3,594 lines fully covered).
>
> Every quantitative claim in `PR_177_BODY.md` and `STUDY.md` traces to exact receipt fields, and I independently recomputed all headline ratios, token totals, and percentage deltas without discrepancy. The fail-closed `NO-GO` is genuine: both the runtime gate and the independent stdlib re-derivation reject both candidate stacks, conservation hashes are enforced at runtime and re-verified offline, and the mutation suite meaningfully kills tampered receipts. The only nits are one mislabeled field name in `STUDY.md` prose (`F1`) and two transparency notes (`F2` Arm 4 shadow-proxy substitution, `F3` non-identical gate re-derivation) — none affect the verdict's validity. **PASS_WITH_NITS**.
