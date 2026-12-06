# Blinded 2-Arch H4 Audit Report — `astra-braid-wave3` (`290/290` Pure-`Init` Lean `4.36.0`: `B1`/`B2`)

- **Audit ID:** `AUDIT-ASTRA-BRAID-W3-DEC05`
- **Date (UTC):** `2026-12-06T04:23Z`
- **Auditor:** `council-braid-w3` (`#6987`, `SOP-11` / `SOP-20`, strict `H4` Zero-Claude, `$0.00` GPU/API spend, `<350 MiB` budget, study targets untouched read-only)
- **Audited Targets:** `$HOME/Projects/expedition/studies/astra-braid-wave3/` (`16` files across `b1_chantless_feistel/` & `b2_orthnull_gate_white/`, `16/16` SHA-256 verified, `0` `.lake/`, `PYCACHE=0`) + receipt `$HOME/Projects/expedition/scratch/ASTRA_BRAID_WAVE3_RECEIPT.md` (`124` lines, `19,385 B`, `sha256:902cfe757d30e16adb1df149d80b71684f5c9e83b410eb94678d232e74940aca`)
- **Overall Verdict:** **`BLINDED_PASS` (`P0: 0 | P1: 0 | P2: 4`)**
  - **Per-Track Disposition:** **`B1` (`PARTIAL / CONDITIONAL_BRAID_WIN`, `142/142` Pure-`Init`) = `BLINDED_PASS (0 P0 | 0 P1)`**, **`B2` (`PARTIAL / CONDITIONAL_BRAID_WIN`, `148/148` Pure-`Init`) = `BLINDED_PASS (0 P0 | 0 P1)`** — **cleared for `SOP-14` archival.**
- **Executive Summary & Adjudication:**
  - **All Formal Kernel, Oracle, & Empirical Verification Gates PASS (`0 P0 | 0 P1`):** Isolated `lake build` (`0` warnings across `2/2` packages), live `VerifyAxioms.lean` (`290/290` Pure-`Init` theorems: `142` B1 + `148` B2; `54 []`, `56 [propext]`, `4 [Quot.sound]`, `176 [propext, Quot.sound]`; `0` `Classical.choice`/`sorryAx`/`Lean.ofReduceBool`, `0 B` stderr), `4/4` `leanchecker --fresh RC=0`, Pure-`Init` `lemma` rejection test (`RC=1`), `3x -I` Python matrix (`-I -B`, `-I -O -B`, `-I -B -W error`: `6/6 RC=0`, `0 B` stderr, bit-exact `b1_results.json` `90362d2b...` & `b2_results.json` `15c572d5...`, `18/18` R5 negative controls, `0` bare `assert`s, host peak RSS `35,084 KiB` = `34.26 MiB` B1 / `27,080 KiB` = `26.45 MiB` B2), full `16/16` JSON/report cross-artifact parity (closing the external panel's single-line JSON truncation limits), and `aletheia audit-check --lean-audit --safety-scan --include-host-hygiene --strict-ancestors --strict-unseeded PASS` (`16/16` files, `0` findings, `0` notices).
  - **Blinded 2-Arch Panel Adjudication (`0 P0 | 0 P1 | 4 P2`):**
    - **Panel A (`vibe`, `mistral-large-4-0`, `87.9s`, `rc=0`):** Read `14/16` files in full plus `59.5 KB` single-line prefixes of `b1_results.json`/`b2_results.json` (`22` RO `file_system.read_file` calls, `1` denied `bash`) and returned **`PASS` (`P0: 0 | P1: 0 | P2: 0`)**.
    - **Panel B (`hermes`, `deepseek/deepseek-v4.1-flash-1017`, `539.8s`, `rc=0`):** Read `14/16` files in full plus `b1_results.json`/`b2_results.json` prefixes/literal searches and returned **`PASS` (`P0: 0 | P1: 0 | P2: 4`)** (`P2-1..P2-4`, all verified on source as non-blocking polish/defense-in-depth items).
  - **Snapshot Isolation:** Staged read-only at `$HOME/.cache/aletheia-snaps/braid_w3_audit/` (`16` files `0444` / dirs `0555`, `diff -rq` = `0`, `aletheia audit-check PASS`), audited with blinded prompt `sha256:fd8f04d49ff60d4f718bffbe94132910fb39cf1289133de240f81f8f210a301a` (`0` model/vendor/tier/CLI/host-path tokens), and cleanly deleted post-audit (**`SNAP_GONE=1`**).

---

## 1. Host Independent Verification Matrix (`$0.00`, CPU-Only, Targets Untouched)

| Gate | Scope & Method | Observed Result |
|---|---|---|
| **Isolated `lake build`** | Separate temp copy `/tmp/braid_w3_verify2.*` (`LEAN_NUM_THREADS=1`, `leanprover/lean4:v4.36.0`, `"packages": []`, auto-cleaned) | **`2/2` `RC=0`**, `7` jobs/pkg, **`0` errors, `0` warnings** |
| **Live `VerifyAxioms.lean`** | `lake env lean VerifyAxioms.lean` on `B1` & `B2` + 1-to-1 AST declaration parity | **`290/290` Pure-`Init` (`0` `Classical.choice`/`sorryAx`/`Lean.ofReduceBool`, `0 B` stderr):** `B1` `142/142` (`42 []`, `35 [propext]`, `2 [Quot.sound]`, `63 [propext, Quot.sound]`); `B2` `148/148` (`12 []`, `21 [propext]`, `2 [Quot.sound]`, `113 [propext, Quot.sound]`); exact 1-to-1 name & order match |
| **Independent Kernel Replay (`leanchecker --fresh`)** | `lake env leanchecker --fresh <Mod>` on all `4/4` modules | **`4/4 RC=0`**: `ChantlessFeistelCert` (`44.52s`), `B1 VerifyAxioms` (`50.85s`), `OrthGateWhiteCert` (`49.23s`), `B2 VerifyAxioms` (`46.09s`) |
| **Pure-`Init` & Banned-Token Audit** | AST/regex scan + live `lean` `lemma` test (`leanprover/lean4:v4.36.0`) | `290` top-level `theorem`s (`0` `lemma`/`example`/`private`/`axiom`/`sorry`/`admit`/`native_decide`/`unsafe`/`partial`/`opaque`/`noncomputable`/`implemented_by`/`macro`/`syntax`/`elab`/`set_option`); sole `import Init`; `lemma` rejected (`RC=1`) |
| **`3x -I` Python Matrix (`B1`, `B2`)** | `-I -B`, `-I -O -B`, `-I -B -W error` on `verify_b1_crossover.py` & `verify_b2_orthgate.py` in isolated `/tmp` copies | **`6/6 RC=0`**, **`0 B` stderr**, bit-exact JSON (`B1: 90362d2b...`, `B2: 15c572d5...`), bit-exact stdouts (`B1` `-I -B` w/o `--report-rss`: `02cdd735...`, `965 B`; `B2` `3/3`: `fad09d23...`), **`18/18` R5** (`6+12`), **`0` bare `assert`s**, host peak RSS `35,084 KiB` (`34.26 MiB`) B1 / `27,080 KiB` (`26.45 MiB`) B2 (`< 200 MiB`) |
| **`16/16` SHA-256 & Cross-Artifact Parity** | Hash check vs `ASTRA_BRAID_WAVE3_RECEIPT.md` + full `b1_results.json` / `b2_results.json` table reconciliation | **`16/16` SHA-256 match** + receipt `902cfe75...`; every table, decile, crossover tally (`21/19/19` of `45`, `123/135`, `135/135`, `26` one-sided, `9` two-sided), `60/60` sweep (`6/60`, `0/5` `A vs D`), `128-D` suppression/drift/sweep/storage, and `64-D` bank/transport value reconciles to last printed digit |
| **`aletheia audit-check`** | `--lean-audit --allow-project-import ChantlessFeistelCert --allow-project-import OrthGateWhiteCert --safety-scan --include-host-hygiene --strict-ancestors --strict-unseeded` | **Study (`16/16`):** `PASS` (`0` findings, `0` notices); **Snapshot (`16/16`):** `PASS` (`0` findings, `0` notices); **Outputs:** `PASS` |

---

## 2. Track-by-Track Mathematical, Empirical & Law-4 Scope Verification

### Track B1 (`b1_chantless_feistel/`, `ChantlessFeistelCert.lean` `142/142` Pure-`Init` — `BLINDED_PASS`)
- **Verified Lean `4.36.0` Mathematics (`0 P0 | 0 P1`):**
  - Universal MoE decomposition (`routed_true_sub_approx_pointwise`, `orthogonal_decomposition`, `dataset_error_energy_decomposition`), constructive Cauchy-Schwarz (`gramDet_nonneg`, `cauchy_schwarz`), one-sided (`robust_prune_gap_noise_bound`) and two-sided (`two_sided_dataset_cross_bound`) dataset cross-term envelopes.
  - Switch erasure (`zero_kept_gates_erasure`, `dataset_switch_erasure`, `zero_kept_gates_erasure_concrete`) and dead-tail converse (`dataset_dead_tail_energy`, `dead_tail_prune_wins`, `dead_tail_prune_wins_80_5_8_24`).
  - Exact storage budgets (`bitBudget_half_experts_double_bits`, `bitBudget_chantless_256_128`, `bitBudget_stage1_32_16`, `totalStorage_pruned_exact` `36,896`, `totalStorage_full_exact` `40,960`, `totalStorage_totmatched_exact` `36,864 <= 36,896`) and exact `iff` crossover (`CrossoverRates`, `crossover_rates_exact`, `full_lt_prune_iff` i.e. `rho* = (alpha_lo - alpha_hi)/(1 - alpha_lo)`, witnesses `1/24` and `1/4` below/at/above verified).
  - Clean-room asymmetric switched `Had.16.3` (`hadamard_row_gram`, `hadamard_column_gram`, `HEntry_not_symmetric`, `negative_control_offdiagonal_nonzero`, `orthogonal16_parseval`, `hadamard_parseval`, `had16_spike_peak_eq_input_energy`) and universal `BitVec 32` Feistel bijection (`unperm32_perm32`, `perm32_unperm32` for all `x : BitVec 32`, `perm32_vectors` matching Python on all 5 vectors).
- **Verified Python Stage-1 Benchmark & Calibration-Shift Sweep (`0 P0 | 0 P1`):**
  - Real packed byte roundtrip (`pack_model`/`unpack_model`), `0` inference parameters for encoder-only `ActGram-EF`, strict ID + SHA-256 activation `split_check`, `9` regimes × `5` seeds × `7` arms match `B1_SUMMARY.md` & `ASTRA_BRAID_WAVE3_RECEIPT.md` exactly: `D_totmatched` (`36,864 b <= 36,896 b`) beats `A`/`B`/`B_EF` on `5/5` seeds in `zipf_0.0` (`6.70` vs `2.97/3.02/3.05`) and `zipf_0.7` (`6.99` vs `4.97/5.00/5.07`), `4/5` in `zipf_1.1`, `3/5` in `switch` (`7.61` vs `7.26/7.48/7.65`), and `0/5` in `dead` / `near_dead` / `zipf_2.0` / `zipf_3.0`.
  - Switch deciles reconcile exactly: `91/91` switch tokens have `0` kept gate mass (`0.00 dB` total erasure on `A/B/B_EF`); Arm-A common worst 10% (`C = 4.127`, `D_noEF = 5.435`, `D = 5.435`, `D_totmatched = 5.485 dB`) and within-arm worst 10% (`C = 1.365`, `D_noEF = 1.780`, `D = 1.780`, `D_totmatched = 1.379 dB`) match.
  - Crossover accounting (`135/135` exact gap, `123/135` cal-rate+test-`rho`, `26` one-sided, `9` two-sided) and frozen `Zipf 1.1` sweep (`60/60` empirical crossings, `6/60` in bracket, `0/5` `A vs D` in bracket; `cal rho*` `0.06802..0.09516` vs exact crossings `0.17363..0.25487`) reconcile. Host verified on all `5/5` seeds that tail 2-bit error rate exceeds head 2-bit error rate (`alpha_lo_tail = 0.2463..0.2982 > alpha_lo_head = 0.1496..0.2202 > cal_alpha_lo = 0.0875..0.1128`), confirming the stated distribution-shift mechanism.
  - `6/6` R5 controls (`R5_B1_BUDGET_MISMATCH`, `R5_B1_HAD163_CORRUPT`, `R5_B1_FEISTEL_EVEN_MULT`, `R5_B1_CALIB_LEAKAGE`, `R5_B1_CAUCHY_SCHWARZ_BROKEN`, `R5_B1_DEAD_TAIL_INVERSION`) verified. Law-4 scope honesty (`PARTIAL / CONDITIONAL_BRAID_WIN`, synthetic top-2 layer `E=32, d_in=32, d_out=16`, live Qwen4/BFCL untested) is faithfully stated.

### Track B2 (`b2_orthnull_gate_white/`, `OrthGateWhiteCert.lean` `148/148` Pure-`Init` — `BLINDED_PASS`)
- **Verified Lean `4.36.0` Mathematics (`0 P0 | 0 P1`):**
  - Exact commutation obstruction (`commutator_pull_through`, `diagMask_comm_iff_block`, `leakage_zero_iff_diagMask_commutes`) consuming `hg` cleanly in the sufficiency direction (`leakage_zero_of_diagMask_commutes`), plus repaired left/right orders (`repaired_diagMask_left_zero_leak`, `repaired_diagMask_right_zero_leak`, `repaired_hadamard_left_zero_leak`, `repaired_hadamard_right_zero_leak`, `element_mask_left_row_repair`, `element_mask_right_col_repair`).
  - General rectangular Pythagorean split (`projector_energy_split`, `projector_energy_split_hadamard`) for arbitrary `upd`, plus same-input (`colE0MinusE1`, `firstMask4`) exact energy/leakage separation (`32`, `16`, `12`; naive leak `4` vs repaired `0`).
  - Strict `<0.05%` 2D element mask budget (`elemMaskBudgetOk`, `budget_boundary_eq_005pct_rejected`, `1/2001`, `8/16384`, `9/16384`), Cauchy-Schwarz PR bound (`pr_cauchy_schwarz`, `constant_positive_pr_ratio_well_defined`), collapsed vs whitened PR (`collapsed_pr_lt_six`, `pd_whitened_pr_eight`), and positive-definite 4-D non-eigenvector `W_white` witness (`white4_stale_raw_projector_leak_nonzero`, `white4_repaired_projector_leak_zero`, `white4_repaired_projector_energy_positive`, `whitened_braid_null_annihilates`).
- **Verified Exact-$\mathbb{Q}$ Oracle & Paired Benchmark (`0 P0 | 0 P1`):**
  - Exact `Fraction` oracle values match `B2_SUMMARY.md:56` & `ASTRA_BRAID_WAVE3_RECEIPT.md:58` (`25/49` raw, `16/49` naive elem & post-repair remask, `3796/11025` naive row, `0` commuting/repaired, `12-D` `PR 3 -> 12`, `1845/4096` stale leak vs `0` transported, `755561/296208` live edit energy).
  - Paired `128×128` localized vs `H_128` delocalized (`5` seeds, `8/16,384 = 0.0488% < 0.05%`, `cos = 5/13`) reconciles verbatim: `RepairedBraid_RawFrame` (`80.00796%` loc / `0.39961%` del, exact `Fraction(0)` ALLOW drift), `PureOrthNullSVD_r6` (`85.20710%` / `85.20710%`, `0` drift), `NaiveOrder_MaskAfterOrthNull` (`80.00258%` / `0.39051%`, `14.40753 / 0.56795` drift), `MatchedRandomMaskNull` (`0.07696 ± 0.94132` / `0.04149 ± 0.02007`, analytic `225/5408 = 0.04161%`), `ColumnMatchedRandomRow` (`0.60488 ± 2.76143` / `0.06062 ± 0.02951`), prefix sweeps (`6` localized vs `20, 11, 10, 16, 20` delocalized `not_reached_under_budget`, worst-cue `79.46100%` vs `0.25847%`), and storage (`192 B`, `768` vs `16,384` materialized entries).
  - Transported `W_white` `64-D` bank (`PR 48622729/15925309 -> 64`, `Margin@10 -0.45543 -> +0.11866`, coactivation `34.17163% -> 0.00000%`, `Z_raw` leak `1.71473..4.23809` vs `Z_white` `Fraction(0)` on `5/5` seeds, `Margin@10 = +0.11612`, `-0.00254` within-frame delta) and `12/12` R5 negative controls verified. Law-4 scope honesty (`PARTIAL / CONDITIONAL_BRAID_WIN`, linear interventions, `SOP-22b` delocalization collapse, live LLM/HistoConceptBench untested) is faithfully stated.

---

## 3. Blinded Multi-Arch Panel Provenance & Adjudication (`H4` Zero-Claude)

| Reviewer CLI | Model | Telemetry | Raw Verdict | Host Adjudication |
|---|---|---|---|---|
| **Panel A (`vibe`)** | `mistral-large-4-0` | `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360`, `87.9s`, `rc=0`, `7` assistant turns, `22` RO `file_system.read_file` / `1` denied `bash`, `407,434 B` log (`aca7f581...`), `5,564 B` critique (`b8e615c4...`), `homing=CONVERGING p_fail=0.11 score=+0.77` | **`PASS`** (`P0: 0 \| P1: 0 \| P2: 0`) | Confirmed `0 P0`, `0 P1`, full read of all `14/16` text files + JSON prefixes (`~59.5 KB` single-line truncation explicitly disclosed; host completed full `16/16` JSON tail parity). |
| **Panel B (`hermes`)** | `deepseek/deepseek-v4.1-flash-1017` | `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 720`, `539.8s`, `rc=0`, `12,737 B` log (`043dda31...`), `homing=ORBITING p_fail=0.20 score=+0.60` | **`PASS`** (`P0: 0 \| P1: 0 \| P2: 4`) | Confirmed `0 P0`, `0 P1`, full read of all `14/16` text files + JSON prefixes/searches. All `4` non-blocking `P2`s (`P2-1..P2-4`) verified on source and retained. |
| **Host Council** | CPU + Lean `4.36.0` + Python `3.14` | Isolated `lake build` (`0w`), live `VerifyAxioms.lean` (`290/290` Pure-`Init`), `4/4 leanchecker --fresh RC=0`, Pure-`Init` `lemma` test, `3x -I` (`18/18` R5, bit-exact), `16/16` SHA-256 + full JSON parity, `audit-check PASS`, `SNAP_GONE=1` | **`BLINDED_PASS`** (`P0: 0 \| P1: 0 \| P2: 4`) | **`B1` (`142/142`) & `B2` (`148/148`) both `BLINDED_PASS`; cleared for `SOP-14` archival.** |

Full verbatim critiques archived at `$HOME/Projects/expedition/scratch/BLIND_AUDIT_BRAID_W3_CRITIQUES.md`.

---

## 4. Non-Blocking `P2` Observations (`P0: 0 | P1: 0 | P2: 4`)

1. **`P2-1` (Panel B `P2-1` — Confirmed): `B2_SUMMARY.md:68` vs `verify_b2_orthgate.py:646` RSS guard ceiling mismatch.** `B2_SUMMARY.md:68` states `"below 250 MiB"` while `verify_b2_orthgate.py:646` enforces `< 200*1024` KiB (`< 200 MiB`). Actual VmHWM (`~26.5–28.5 MiB`) is far below both limits.
2. **`P2-2` (Panel B `P2-2` — Confirmed): `verify_b1_crossover.py:800-804` writes `args.out` before checking the RSS guard.** `blob` is written to `args.out` (`:801-802`) prior to `require(rss < 200*1024, "ORACLE_RSS_LIMIT")` (`:804`), unlike `verify_b2_orthgate.py:646-648` which checks RSS first.
3. **`P2-3` (Panel B `P2-3` — Confirmed): `verify_b1_crossover.py:485, 547, 633-645` does not aggregate `D_totmatched` win counts into `summary[*].crossover`.** Headline `D_totmatched` counts (`5/5` `zipf_0.0`/`zipf_0.7`, `3/5` `switch`, `0/5` `dead`/`near_dead`) are accurately derived from `runs[*].regimes[*].metrics` (verified by host), though not emitted as a dedicated summary field.
4. **`P2-4` (Panel B `P2-4` — Confirmed): `OrthGateWhiteCert.lean:678-679` defines unreferenced predicate `maskBudgetOk`.** Only `elemMaskBudgetOk` (`:684-719`) is used in proofs; `maskBudgetOk` is benign unreferenced API surface.

---

## 5. Sign-Off Disposition

**`BLINDED_PASS` (`P0: 0 | P1: 0 | P2: 4`)** — **Both `B1` (`142/142` Pure-`Init` Lean `4.36.0`) and `B2` (`148/148` Pure-`Init` Lean `4.36.0`) pass blinded 2-architecture scrutiny (`0 P0 | 0 P1`) and are cleared for `SOP-14` archival.** Isolated `lake build` (`0`w), live `VerifyAxioms.lean` (`290/290` Pure-`Init`, `0` disallowed axioms), `4/4` `leanchecker --fresh RC=0`, `3x -I` Python determinism (`6/6 RC=0`, `0 B` stderr, bit-exact JSON `90362d2b...` / `15c572d5...`, `18/18` R5, `0` bare `assert`s), `16/16` SHA-256 + full JSON/report parity, `aletheia audit-check PASS`, and teardown (`SNAP_GONE=1`, `PYCACHE=0`, `0` `.lake/`) are all independently verified.
