# Blinded External Audit Report — `EXP-P387-H4-HAD16-LIFT` (Round 1)

- **Target:** `$HOME/Projects/expedition/studies/p387_h4_had16_lift/` (`102/102` Pure-`Init` Lean `4.36.0` theorems in `H4Had16Lift.lean`, exact-$\mathbb{Q}$ oracle + IEEE-754 BF16 orthogonality probe + 5-seed CPU quantizer benchmark in `verify_h4_had16_lift.py`, `results.json`, `REPORT.md`; `Law 4: N0`)
- **Audit Round:** `R1` (Independent Blinded External Adversarial Audit, `SOP-11` / `H4` strictly non-Claude domain, CPU-only / `0` GPU / `0` edits to target study files)
- **Timestamp (UTC):** `2026-12-03T12:21Z`
- **Auditor Harness / Model:** `commandcode` / `deepseek-v4-pro` (invoked via `python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli commandcode --model deepseek-v4-pro --read-only --scope pure-lean --timeout 1200 --cwd $HOME/.cache/aletheia-snaps/p387_h4_had16_lift_audit/r1 --prompt $HOME/.cache/aletheia-snaps/p387_h4_had16_lift_audit/PROMPT_R1.md --log $HOME/.cache/aletheia-snaps/p387_h4_had16_lift_audit/commandcode_r1.log`, `rc=0`, `elapsed=677.5s`, `durationMs=676,846`, `2` turns, `15` read-only `read_file` tool calls [`0` shell/write/edit calls], `stopReason=end_turn`, `usage={inputTokens: 130,894, outputTokens: 53,844, cacheReadTokens: 27,264}`; `prompt_bytes=7,616` `prompt_sha256=ce9cda5fab7e1541d1c5a2114a24365d01411cdfca232abefe50d4a682d1769d`, `raw_log_bytes=481,306,046` `raw_log_sha256=aaf39cf7ba933835a9949ded145932ba035ce7c2d0f5c35f1bcaae6131cda5fc`, extracted critique saved at `$HOME/Projects/expedition/scratch/BLIND_AUDIT_P387_H4_HAD16_LIFT_R1_COMMANDCODE.md` [`94` lines, `9,822 B`, `sha256:b4591b8bc17e9d4243b77089c99d7a49be3f17f9b05ca6d453d22b9c34f592e6`]; isolated read-only snapshot `chmod -R a-w` with `PYTHONDONTWRITEBYTECODE=1`, strictly blinded prompt with `0` model/vendor/tier/CLI names)
- **Audit Verdict:** **`NEEDS-FIX`** (`P0: 0 | P1: 1 | P2: 6` — external blinded R1 returned `NEEDS-FIX` with `P0: 0 | P1: 2 | P2: 5`; independent router cross-check verified `0` `P0` defects across all `102/102` Lean proofs, exact-$\mathbb{Q}$ oracle, CVP, BF16 probe, and 5-seed `PROMOTE` arithmetic, **confirmed `P1-1`** [ext. `P1-2`: `25`-seed diagnostic figures in `REPORT.md:171` lack a CLI flag or `results.json` payload inside the study directory, though router reproduced `-2.484%`/`13/25`, `-2.984%`/`15/25`, `-66.303%`/`25/25` live on `seeds=100..124`], **downgraded** ext. `P1-1` → **`P2-6`** after independent live replay passed `lake build`, `VerifyAxioms.lean`, `leanchecker --fresh`, `6/6` zero-env `3x -I` parity, and `aletheia audit-check`, and **confirmed all `5` external `P2`s (`P2-1..5`)**)

---

## 1. Audited Target SHA-256 Manifest (`8` Target Files, `4,322` Lines)

| File | Lines | Bytes | SHA-256 |
| :--- | :---: | :---: | :--- |
| `p387_h4_had16_lift/H4Had16Lift.lean` | 1,974 | 91,230 | `bf9c1ff5cedd79e3cd7e43df529d2688cf7706d85b9aaef1d7637db8f2e1b774` |
| `p387_h4_had16_lift/VerifyAxioms.lean` | 104 | 4,815 | `63d34255a8a97c0a097cfb412a2722994a10288cba674b208496a90310550168` |
| `p387_h4_had16_lift/lakefile.toml` | 8 | 148 | `cd75ab64535db5e2ce572d3b7f9df947f2cd0c4c9e9c0490cf5e4b4b5c7f6531` |
| `p387_h4_had16_lift/lake-manifest.json` | 4 | 93 | `bba5bf67ce7cd51f8bf4450509066fff4c8f9815518eaf96e2ba2b0956e252d2` |
| `p387_h4_had16_lift/lean-toolchain` | 1 | 25 | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `p387_h4_had16_lift/REPORT.md` | 184 | 20,914 | `6dccb8f0eb8075806c409e9302b5ab08fb75ea2d6aded490946fe3420bcb71d8` |
| `p387_h4_had16_lift/results.json` | 839 | 34,399 | `a0d6ae666f63cdddb11dffe9002dff1d78f00d704e895ed997562b6f22669a39` |
| `p387_h4_had16_lift/verify_h4_had16_lift.py` | 1,208 | 52,826 | `03e993583aac4e4d07b2fb58751b6b80f107cd4eddb9d4417b075a3adcee01c5` |
| **Snapshot Parity:** Pre- and post-audit `diff -rq` vs target | 8 | 204,450 | `SNAPSHOT_PARITY_RC=0` (`0` `.lake`, `0` `__pycache__`) |

---

## 2. Independent Router Deterministic Verification Receipts (CPU-Only)

- **Standalone Lean `4.36.0` Kernel & Axiom Replay (isolated copy `lean_verify/`):**
  - `lake build`: **PASS** (`7/7` jobs, `0` warnings).
  - `lake env lean VerifyAxioms.lean`: **PASS** (`102/102` public theorems covered in exact 1-to-1 declaration order with `H4Had16Lift.lean`: `3` `[]`, `12` `[propext]`, `87` `[propext, Quot.sound]`; **`0` `Classical.choice`, `0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.trustCompiler`**).
  - `lake env leanchecker --fresh H4Had16Lift`: **PASS (`RC=0`)**.
  - `lake env leanchecker --fresh VerifyAxioms`: **PASS (`RC=0`)**.
  - Keyword hygiene grep (`sorry|admit|axiom |opaque |native_decide|implemented_by|unsafe |ofReduceBool|trustCompiler|Classical\.choice`): `0` code uses (`1` comment line at `H4Had16Lift.lean:10`).
- **Zero-Env `3x -I` Python Parity (`env -u OPENBLAS_NUM_THREADS -u OMP_NUM_THREADS -u MKL_NUM_THREADS -u NUMEXPR_NUM_THREADS`, `$HOME/.venvs/aletheia-gpu/bin/python3`, `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`):**
  - Full 5-seed (`-I -B`, `-I -O -B`, `-I -B -W error`): **PASS (`3/3` BIT-IDENTICAL)** (`canonical_sha256=5a23fda72be9afe19889f5ee6bcc917f07f450307c0ebe34a0cd057ed1516425`, `rss=53.805 / 56.473 / 53.578 MiB <= 100.0 MiB`, `wall=2.5474 / 2.5359 / 2.5966 s`; internal script pins at `verify_h4_had16_lift.py:26-29` keep OpenBLAS single-threaded out-of-the-box).
  - Selftest (`-I -B`, `-I -O -B`, `-I -B -W error`, `seeds=[100,101], n_rows=128`): **PASS (`3/3` BIT-IDENTICAL)** (`canonical_sha256=04e7182ac618290c3a95c853483bff63461702a194795d7e672f3c4444573e3d`, `rss=51.766 / 51.621 / 49.914 MiB <= 100.0 MiB`, `wall=0.6975 / 0.6826 / 0.7020 s`; expected `verdict=FALSIFIED` on truncated 2-seed slice).
  - Live canonical JSON parity vs disk `results.json`: **`LIVE_VS_DISK_EXACT_MATCH: True`**; recomputed `canonical_sha256` matches disk `5a23fda72be9afe19889f5ee6bcc917f07f450307c0ebe34a0cd057ed1516425`.
  - Programmatic `REPORT.md` ↔ `results.json` parity (`§3.1–§3.4` tables): **`186/186` cells exact match (`0` mismatches)**, plus exact match on all `§2`, `§4`, and `§5` derived percentages/deltas.
  - Independent 25-seed diagnostic replay (`run_benchmark(tuple(range(100, 125)), 512)`): reproduces `REPORT.md:171` (`heavy_tail_1pct: -2.484%`, `13/25` wins; `heavy_tail_5pct: -2.984%`, `15/25` wins; `walsh_resonant_1pct: -66.303%`, `25/25` wins).
- **Static & Host-Hygiene Audit (`PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine $HOME/.venvs/aletheia-gpu/bin/python3 -B -m aletheia audit-check ... --lean-audit --allow-project-import H4Had16Lift --safety-scan --include-host-hygiene --strict-ancestors --scripts .../verify_h4_had16_lift.py`):**
  - **PASS (`rc=0`, `0` findings)** on `$HOME/Projects/expedition/studies/p387_h4_had16_lift/` (`files_scanned: 8`, `py_files_scanned: 1`, `json_files_scanned: 2`, `lean_files_checked: 2`, `lean_findings_count: 0`, `lean_notices_count: 1` [benign `LEAN4_EXISTS_IMPLICATION_NOTICE` on existential `def inBW16` at `H4Had16Lift.lean:1073`], `r4_scripts_passed: 1/1`, `crlf_count: 0`, `pycache_count: 0`, `leak_count: 0`, `syntax_error_count: 0`, `bare_assert_count: 0`, `unseeded_rng_warning_count: 0`, `json_error_count: 0`, `safety_findings_count: 0`, `symlink_count: 0`, `ancestor_permission_findings_count: 0`).

---

## 3. Executive Summary & Core Mathematical Verification

The mathematical, formal, and primary 5-seed empirical results of `EXP-P387-H4-HAD16-LIFT` (`N0`) are **sound, non-vacuous, and free of any `P0` defects**:
1. **Pure-`Init` Lean `4.36.0` (`102/102` theorems SOUND):** Universal integer-vector proofs (`Fin 64 -> Int`, `Fin 16 -> Int`, `Fin 4 -> Int`; `0` Mathlib, `0` forbidden axioms) establish:
   - Exact Kronecker identity $H_4 \otimes H_{16} = H_{64}$, right/left orthogonality and Parseval scaling $\| (H_4 \otimes H_{16}) x \|^2 = \| (H_4 \otimes \mathrm{Had.16.3}) x \|^2 = 64 \|x\|^2$, $\pm 1$ entry bounds (`±2^{-3}` after `/8`), and strict non-symmetry / non-involutivity of `Had.16.3` and $H_4 \otimes \mathrm{Had.16.3}$ (requiring $U^T$ on inverse).
   - Universal Cooley–Tukey / Kronecker factorization `fwht64 x = (H_4 ⊗ H_16) x = H_64 x` (`fwht64_eq_H4_kron_H16_matVec`, `fwht64_eq_H64_matVec`).
   - Blockwise automorphism `(1/4)(I_4 ⊗ H_16)` on $(BW_{16}^{\mathrm{int}})^4$ (`I4_kron_H16_automorphism_BW16_4`, involutive), `(1/4)(H_4 ⊗ H_16)` scaling invariance, `(1/8)(H_4 ⊗ H_16)` congruent sublattice preservation (`blockCongruent64`), and the exact 3-tier algebraic obstruction of `(1/8)(H_4 ⊗ H_16)` on $(BW_{16}^{\mathrm{int}})^4$ (Tier 1 non-integrality mod 8, Tier 2 non-`RM(1,4)` weight 2, Tier 3 odd $D_{16}$ parity) plus `Had.16.3` non-invariance and R5 perturbed-$H_4$ orthogonality controls.
   - Walsh cross-coherence cap $|\mathrm{Had.16.3} \cdot H_{16}^T|_{r \ge 9} \le 8$ and mode-9 crest separation (`16` vs `<= 8`).
2. **Exact-$\mathbb{Q}$ Oracle, CVP Exactness, BF16 Probe, & `PROMOTE` Kill Gate:** Bareiss exact determinants ($|\det B_{16}| = 4096$, $|\det(B_{16}^{-1} Q_{16} B_{16})| = 1$), exact-`Fraction` CVP optimality (`64/64`), fixed points (`64/64`), Voronoi balls (`32/32`), membership (`256/256`), dropped-parity & naive self-inverse R5 controls (`-0.497 dB`), `0.0` BF16 orthogonality error, and all primary kill-gate clauses (`99.504%` / `96.666%` gap closure, pooled `98.085%`; `-16.753%` / `-4.132%` drift, pooled `-9.525%`) are strictly verified (`PROMOTE`), alongside Walsh diagnostic `+3.679 dB` / `-65.370%` drift (`5/5` wins).
3. **Why `NEEDS-FIX` (`0 P0 | 1 P1 | 6 P2`):** One self-containment `P1` blocks immediate R1 `PASS`: `REPORT.md:171` cites quantitative 25-seed diagnostic numbers (`-2.5%` to `-3.0%`, `13/25` & `15/25` wins, `-66.3%`, `25/25` wins) that have no CLI flag in `verify_h4_had16_lift.py` and no persisted entry in `results.json` (even though router reproduced them live on `seeds=100..124`). Six minor `P2` items cover FP8 E4M3 terminology, a `div4`/`div8` private theorem name, §6 `"Consequently"` docstring wording, `gaussian_4bit` JSON key naming, 6-dp vs unrounded pooled drift rounding, and absent local logs / host-run RSS range (`49.91–56.47 MiB` vs `51.81–56.23 MiB`).

---

## 4. Enumerated Findings

### `[P0]` Critical — None

Zero Lean soundness loopholes, zero forbidden axioms, zero CVP or quantization bugs, zero target/leakage errors, and zero discrepancies in `REPORT.md` table cells (`186/186` exact match with `results.json`).

### `[P1]` Significant (`1` Defect)

| ID | File:Lines | Evidence & Mechanism | Impact | Recommended Fix |
|---|---|---|---|---|
| **P1-1** *(Ext. P1-2)* | `REPORT.md:171`; `verify_h4_had16_lift.py:1140-1174`; `results.json:720-726` | **Cited 25-seed diagnostic metrics lack a CLI path and `results.json` artifact in the study directory.** `REPORT.md:171` reports `"an extended 25-seed diagnostic check confirms a modest -2.5% to -3.0% statistical edge (13/25 and 15/25 wins ...), whereas on Walsh-structured outliers the advantage is structural (-65.4% drift, 5/5 wins; -66.3%, 25/25 wins)"`. `verify_h4_had16_lift.py` exposes only `full_5seed` (`DEFAULT_SEEDS=(100..104)`) and `--selftest`, and `results.json` stores only `seeds=[100..104]`. *(Router independently ran `run_benchmark(tuple(range(100, 125)), 512)` and confirmed the numbers are real: `-2.484%` [`13/25`], `-2.984%` [`15/25`], and `-66.303%` [`25/25`].)* | Quantitative benchmark figures published in `REPORT.md` cannot be reproduced from the script's documented CLI or verified against `results.json`. | Add a `--include-25seed` (or default persisted `diagnostic_25seed` summary) mode in `verify_h4_had16_lift.py` and persist `seeds=[100..124]` summary stats in `results.json` (or cite `seeds=[100..124]` explicitly as an ad-hoc check outside `results.json`). |

### `[P2]` Minor / Precision / Hygiene (`6` Defects)

| ID | File:Lines | Defect Summary & Evidence | Recommended Fix |
|---|---|---|---|
| **P2-1** | `verify_h4_had16_lift.py:634-641`; `REPORT.md:88` | `quant_fp8_e4m3_scale` docstring correctly describes an `"Approximate IEEE/OCP FP8 E4M3"` scale quantizer (exponent clamped `[-9, 8]`, allows `1.875 * 2^8 = 480` which is OCP `NaN`, uniform mantissas in subnormal band), whereas `REPORT.md:88` writes `"FP8 E4M3 micro-block scales"` without `"approximate"`. | Add `"approximate"` before `FP8 E4M3` in `REPORT.md:88` (or clamp max normal mantissa to `1.75` at `exp=8`). |
| **P2-2** | `H4Had16Lift.lean:1238-1242` | Private helper `H16_rm14_div4_in_2D16` actually proves divisibility by `8` and even sum after `/ 8`, not `/ 4` (its caller `H16_rm14_div4_BW16` at `:1244` scales to `/ 4`). | Rename private helper to `H16_rm14_div8_in_2D16` (cosmetic). |
| **P2-3** | `H4Had16Lift.lean:989-1054`; `REPORT.md:52` | `Had163_walsh_cross_coherence_half` (`L990`) bounds rows `r ∈ 9..15` of `Had163 · H16^T`, whereas `H4_kron_Had163_walshMode9_capped` (`L1043`) proves the mode-9 cap using `Had163_walshMode9_16_capped` (`L1037`, column `9` across all rows `0..15`). Because `Had163` is non-symmetric, `"Consequently"` in `REPORT.md:52` blurs two distinct verified facts. | Reword `REPORT.md:52` from `"Consequently..."` to `"Independently verified on mode k=9..."` (or derive from transpose/column bound). |
| **P2-4** | `verify_h4_had16_lift.py:696-698`; `results.json:32,40` | When `outlier_mask is None` (`gaussian_4bit`), `compute_metrics` writes full-data MSE and max squared error into keys `outlier_mse` and `worst_outlier_sq_err` in `results.json` (`REPORT.md` §3.3 relabels them accurately as `MSE` / `Worst SqErr`). | Add `"has_outlier_mask"` or schema note clarifying full-tensor MSE/max semantics when `outlier_mask is None`. |
| **P2-5** | `verify_h4_had16_lift.py:1044-1047,1083-1084`; `results.json:816-818` | `evaluate_kill_gate` pools the 6-dp rounded per-regime drifts (`0.013114` & `0.017573` → `0.0153435` rounded half-to-even to `0.015343`) instead of unrounded `8`-dp/`f64` means (`0.01534366` → `0.015344`; relative delta `-9.5251%` vs `-9.525%`). | Compute pooled means from `arms[...]["cov_spectral_drift_mean"]` before final rounding. |
| **P2-6** *(Downgraded ext. P1-1)* | `REPORT.md:5,23-31,180-184` | External read-only CLI could not verify `lake build`, `3 [] / 12 [propext] / 87 [propext, Quot.sound]`, `leanchecker --fresh`, `selftest` SHA `04e7182a...`, or `audit-check` without retained logs inside `studies/p387_h4_had16_lift/`. *(Router independently executed and passed all gates in §2; minor telemetry note: `REPORT.md:5,182` states `"<= 56.23 MiB"` / `"51.81–56.23 MiB"` from author's host run whereas router measured `49.914–56.473 MiB` across the 6 modes.)* | Note host-dependent RSS range (`~50–57 MiB <= 100 MiB`) and reference reproducible verification commands / receipt pointer cleanly in `REPORT.md:180-184`. |

---

## 5. External `102`-Theorem Lean Audit Matrix Summary (`commandcode` / `deepseek-v4-pro`)

All **`102 / 102`** public theorems in `H4Had16Lift.lean` were inspected across all 9 sections (`BLIND_AUDIT_P387_H4_HAD16_LIFT_R1_COMMANDCODE.md:57-73`) and replayed live via `lake build` + `VerifyAxioms.lean` + `leanchecker --fresh`:
- **§1 (`#1–#18`, `sumRange_*` / `sumFin_*` algebra):** `18/18` **SOUND**.
- **§2 (`#19–#32`, `matVec_*` / `dot_*` / `kron4x16_*`):** `14/14` **SOUND**.
- **§3 (`#33–#44`, base `4×4` & `16×16` + `Had163` non-symmetry/non-involutivity):** `12/12` **SOUND** (witnesses `(1,9)` and `(1,1)` verified).
- **§4 (`#45–#68`, `64D` Kronecker `H_4 ⊗ H_16 = H_64` & `H_4 ⊗ Had.16.3`, roundtrip `U^T`, `±1` entries):** `24/24` **SOUND** (witness `(9,1)` verified).
- **§5 (`#69–#74`, Cooley–Tukey `fwht4/16/64` = `matVec`, involutivity & Parseval):** `6/6` **SOUND**.
- **§6 (`#75–#77`, Walsh cross-coherence `<= 8` & mode-9 peak/cap):** `3/3` **SOUND** (`P2-3` docstring dependency note).
- **§7 (`#78–#91`, `BW_16^int` closure, `H16_automorphism_BW16`, `I_4 ⊗ H_16`, `/4`, congruent sublattice):** `14/14` **SOUND** (`P2-2` private helper naming note).
- **§8 (`#92–#97`, 3-tier obstruction witnesses & integrality / `RM(1,4)` / `D_16` parity breaks):** `6/6` **SOUND** (non-vacuous witnesses proved `∈ inBW16_4`).
- **§9 (`#98–#102`, `Had.16.3` / `H_4 ⊗ Had.16.3` obstruction + R5 perturbed-$H_4$ controls):** `5/5` **SOUND**.

---

## 6. Required Remediation Sequence Before R2 Sign-Off

1. Fix **`P1-1`**: Add a CLI flag (e.g. `--include-25seed`) or persisted `diagnostic_25seed` block in `verify_h4_had16_lift.py` + `results.json` so every number quoted in `REPORT.md:171` (`-2.484%`, `13/25`; `-2.984%`, `15/25`; `-66.303%`, `25/25`) is directly backed inside the study artifact (or qualify it explicitly as an external ad-hoc seed sweep `100..124` outside `results.json`).
2. Address **`P2-1..P2-6`**: Qualify `"approximate FP8 E4M3"` in `REPORT.md:88`, rename `H16_rm14_div4_in_2D16` → `H16_rm14_div8_in_2D16`, clarify §6 `"Consequently"` wording in `REPORT.md:52`, clarify `gaussian_4bit` metric keys, pool unrounded drift means before rounding in `evaluate_kill_gate`, and note host-dependent RSS (`<= 57 MiB <= 100 MiB`).
3. Re-run `lake build`, `VerifyAxioms.lean`, `leanchecker --fresh`, `env -u` `3x -I` parity, and `aletheia audit-check`, then re-audit in R2.
