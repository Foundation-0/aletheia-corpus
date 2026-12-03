# Blinded External Audit Report — Track S261 / EXP-Q129 Arm 2 (Round 1)

- **Target:** `track-s261-transverse-interpretability/arm2_superposition_grokking/` + `PREREG_Q129.md`
- **Audit Round:** `R1` (Independent Blinded External Audit, `SOP-11` / `H4` non-Claude ML domain)
- **Timestamp (UTC):** `2026-12-02T12:45:00Z`
- **Auditor Harness / Model:** `opencode` / `opencode-go/glm-5.3` (invoked via `ext_worker_run.py --cli opencode --model opencode-go/glm-5.3 --timeout 1200`, `rc=0`, `elapsed=1145.6s`, `prompt_sha256=0ea8763117465876dca20f771ba170b7427105bbec6d573f0ea81f3330fea62f`, `raw_receipt_sha256=3587424653def6982e3c4e3d9b8a718b0dc5199671dd7f535b460d58a27e7d90`, isolated read-only snapshot `chmod -R a-w` at `$HOME/.cache/aletheia-snaps/s261_arm2_audit/r1/`, `PYTHONDONTWRITEBYTECODE=1`, 100% blinded prompt with `0` model/vendor/tier/CLI names)
- **Audit Verdict:** **`CONDITIONAL`** (`P0: 0 | P1: 4 | P2: 11`)

---

## 1. Audited Snapshot SHA-256 Manifest (4 Files)

| File | Lines | SHA-256 |
| :--- | :---: | :--- |
| `PREREG_Q129.md` | 108 | `6bde60c6e17cd03fa931ae68c4a3d83d4daf5486a6bfb2636e43e8b9e30b0d55` |
| `arm2_superposition_grokking/arm2_verify.py` | 2,760 | `09628226240f5d40009e24e73e9e7998184abc9604684d0fe1f0232c31462e6c` |
| `arm2_superposition_grokking/STAGE1_REPORT.md` | 173 | `86a9c9974aaee2b148462c906a42c21bc962cf926606ac1709cf48301d641d02` |
| `arm2_superposition_grokking/STAGE1_VERDICT.json` | 13,986 | `297a3d96638203fbca671062fbec81d813b5abf4c70cc64c1c05620529498cf9` |

---

## 2. Independent Router Local Execution Receipts

- **3x Isolated CPU Parity (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 $HOME/.venvs/aletheia-gpu/bin/python3 -I -B`, `-I -O -B`, `-I -B -W error` on `arm2_verify.py --check --test` inside read-only snapshot `r1/`):**
  - **PASS (`rc=0/0/0`)**, **BIT-IDENTICAL** across all three modes (`stdout sha256: d2e3c5913b5af3ce0fcf4282927fcb407c6467fe0e9c70dc0362e958989bf897`).
  - `check_pass: true`, `overall_pass: true`, `kill_gates: {KG_2_1: true, KG_2_2: true, KG_2_3: true, KG_2_4: true}`, `novelty_tag: "N0"`, `hygiene_clean: true`.
  - `r5_tests.all_passed: true` (`7/7` controls: `R5_1_linear_null_zero_ridges` `ridges=0`, `R5_2_kappa2_exact_triple_and_clone` `max_err=0.0`, `R5_3_tied_zero_skew_vs_nilpotent`, `R5_4_smooth_beta1_washout` `f1_95=0.0`, `R5_5_strict_json_tamper` `controls_caught=7`, `R5_6_prereg_sha_tamper` `PREREG_SHA_MISMATCH`, `R5_7_verdict_gate_tamper` caught `$.kill_gates.KG_2_1`).
- **Workspace Hygiene (`arm2_superposition_grokking/`):** `FILES=3`, `WEIGHTS=0`, `NPY=0`, `PT=0`, `PYC=0`, `ELF=0`, `CRLF=0`, `SYMLINKS=0`, `bare_asserts=0`, `unseeded_rng=0`.
- **Static & Host-Hygiene Audit (`aletheia audit-check <file> --safety-scan --include-host-hygiene --strict-ancestors`, 1 path/call):** **4/4 PASS** (`PREREG_Q129.md`, `arm2_verify.py`, `STAGE1_REPORT.md`, `STAGE1_VERDICT.json`; `leak_count=0`, `safety_findings_count=0`, `bare_assert_count=0`, `ancestor_permission_findings_count=0`).

---

## 3. Executive Audit Summary

The core mathematical and engineering implementation in `arm2_superposition_grokking/` is sound, leak-free, and transparently reported:
- **No Oracle Leakage / Fair Baselines (`2A`):** `method_transverse_tomography` (`arm2_verify.py:794-901`) uses only `model.forward` and `model.grad_proj` on 2 fixed random projections; `method_jac_1st_order_jtj` (`645-653`) receives full exact Jacobians and still hits the rank wall (`m_rec/d <= 1.0`); `sae_topk` (`656-692`) receives oracle dictionary size `m` and oracle `k_top = k`; `H_ev`/`Z_ev` use disjoint evaluation seeds (`s + 9000`, `1072`). The `186x` FLOP advantage on `d=8, m=24` (`380,160,000 / 2,045,952 = 185.8108`) is accurate and conservative (`sae_train` undercounts backward/Adam steps). The smooth-activation `R=2` failure (`gelu` `F1=0.000` vs `sae_topk` `0.783`), active `R=24` rescue (`softplus_b5` `0.966`, `gelu` `0.703`), `swiglu_o2=0.000` vs `swiglu_o3=0.717`, isotropic SAE collapse (`0.008` vs `0.996`), exact `W_eff` twin matching (`raw delta_weff = 4.524e-16` at seed `600`, `0.0` at 12-digit rounding), and `FP=0` linear null are genuine and non-vacuous.
- **Honest Grokking Splits & Causal Reporting (`2B`):** `make_unordered_mod_split` (`1270-1288`) prevents commutativity leakage on `tx53`; `compute_kappa2_parallel_series` (`313-355`) implements exact $\partial_r^2 \ln C(r)|_{r=2}$ (independently verified against central FD to `6.16e-08` at `h=1e-4`); causal ablation schedules are matched across scorers and honestly report that `tdt_curv` trails `eap_1st_margin` on `tx53_gelu` (`0.4708` vs `0.5260`) and `sym_jtj` on `mlp97_relu` (`0.2835` vs `0.2862`).
- **Verifier Hygiene (`KG_2_4` / `R1`–`R5`):** All `7/7` R5 controls (`2510-2618`) execute real verifier/model code paths with zero self-throws; `run_check_mode` (`2621-2685`) enforces live PREREG/script SHA verification, `_strict_json_eq`, canonical JSON bytes, and exact `STAGE1_REPORT.md` byte parity; `novelty_tag="N0"` and `gate_verification_scope` are accurate.

**However, the Stage-1 `overall_pass=true` verdict is `CONDITIONAL` (`P0: 0 | P1: 4 | P2: 11`)** due to four `P1` preregistration-adherence and statistical-gating defects:
1. **`P1-A` (`2A` Grid Substitution):** `PREREG_Q129.md:72` specifies `d in {16, 32}`, `m/d in {2, 4, 8}`, whereas `arm2_verify.py:1051-1057` runs `d in {8, 16}` (`d=32` omitted; `d=8` substituted silently without disclosure).
2. **`P1-B` (`2B` Modulus Substitution):** `PREREG_Q129.md:73` specifies `p in {97, 113}`, whereas `arm2_verify.py:1729, 1737` runs `p=97` (`MLP`) and `p=53` (`TX`) (`p=113` omitted; `p=53` substituted silently without disclosure).
3. **`P1-C` (`KG_2_3` One-Sided `z` Denominator & ReLU-Only Clauses):** `z_score_vs_ctrl` (`arm2_verify.py:1834-1835`) divides by control variance only (`sigma_ctrl = max(sqrt(c_std^2 + mean(c_temporal_stds)^2), 1e-6)`), ignoring grok cross-seed variance (`grok_delta_std`). On `tx53_relu` `kappa2_block` vs `random_label`, `z = -13.6727` passes while per-seed grok deltas are sign-inconsistent (`seed 11: -0.18032`, `seed 22: +0.01328` [drop occurs steps `0->80` pre-memorization], `seed 33: -0.13285`), `grok_delta_std = 0.100902`, `cohens_d = -1.5803`, and Welch `p = 0.191962` (likewise `skew_tok` `z = -14.4124`, `p = 0.398849`; `fourier_top5_frac` `z = +99.8236`, `p = 0.12101`). Meanwhile `KG_2_3` clauses (`2141-2178`) exclude `mlp97_gelu` (`kappa2_neuron` `z = -2.4361`) and `tx53_gelu` despite `PREREG_Q129.md:73-74` not restricting to ReLU. (Unlike TX-53, `mlp97_relu` `kappa2_neuron` is tightly consistent: `-0.00562`, `-0.00581`, `-0.00546`, Welch `p <= 0.000258`.)
4. **`P1-D` (Post-Hoc OR Clause, Non-Flat Control, & Missing GELU Controls):** `mlp97_relu` `kappa2_neuron` vs `frozen_parallel` scores `z = -2.5539` (failing the `>= 3 sigma` bar) and passes `KG_2_3` only via a special-case OR clause (`abs(cohens_d) >= 3.0 and welch_p_value < 0.01` at `arm2_verify.py:2145-2151`, where `cohens_d = -167.727` from tiny seed spreads `0.000172`/`0.001016` and `welch_p_value = 1.4e-05`). Additionally, `frozen_parallel` moves `+0.116533` (`20.7x` the grok magnitude `|-0.005632|`), violating `PREREG_Q129.md:74` ("remaining flat"), and `mlp97_gelu`/`tx53_gelu` omit `zero_wd` and `frozen_parallel` controls (`1732, 1740`).

---

## 4. Enumerated Defect Table

### `[P0]` Critical — None

No oracle/data leakage, vacuous control, hidden pass fabrication, or broken check/anchor mechanism was found.

### `[P1]` Significant (4 Defects)

| # | Location | Evidence | Impact | Remediation |
|---|---|---|---|---|
| **P1-A** | `arm2_verify.py:1051-1057` vs `PREREG_Q129.md:72`; `STAGE1_REPORT.md:27-66` | Prereg locks `d in {16, 32}`, `m/d in {2, 4, 8}`; code runs `d in {8, 16}`, `m/d in {2, 3, 4, 8}` (`d=32` never run; `d=8` substituted without disclosure). | `KG_2_1` certifies a synthetic grid that omits the preregistered `d=32` regime without explicit prereg-deviation logging. | Run `d=32` configs (or explicitly log the `d=8` substitution + rationale as a formal prereg deviation in verdict and report). |
| **P1-B** | `arm2_verify.py:1729, 1737` vs `PREREG_Q129.md:73`; `STAGE1_REPORT.md:19, 103-118` | Prereg specifies `p in {97, 113}`; code runs `p=97` (`MLP`) and `p=53` (`TX`) (`p=113` omitted; `p=53` substituted without disclosure). | `KG_2_2`/`KG_2_3` certify a modulus grid deviating silently from preregistration. | Run `p=113` or log the `p=53` substitution explicitly in verdict and report. |
| **P1-C** | `arm2_verify.py:1834-1835, 2141-2179` vs `PREREG_Q129.md:73-74` | `z_score_vs_ctrl` uses control variance only (`sigma_ctrl`), ignoring `grok_delta_std`. For `tx53_relu` `kappa2_block` vs `random_label`: `z=-13.6727` passes despite sign-inconsistent deltas `(-0.18032, +0.01328, -0.13285)` (`seed 22` shifts steps `0->80` pre-memo) and Welch `p=0.191962` (`d=-1.5803`). Also `tx53_relu` `skew_tok` (`p=0.398849`) and `fourier5` (`p=0.12101`). `KG_2_3` also omits `mlp97_gelu` (`z=-2.4361`) and `tx53_gelu`. | `KG_2_3` certifies `>= 3 sigma` step-aligned shifts on TX-53 block metrics that fail two-sample Welch significance at `n=3`, while silently restricting the gate to ReLU. | Use two-group variance / Welch `p` + cross-seed sign consistency (or add seeds for TX-53), and include GELU rows or explicitly qualify ReLU-only gating. |
| **P1-D** | `arm2_verify.py:2145-2151, 1732, 1740, 1766-1771` vs `PREREG_Q129.md:74` | `mlp97_relu` `kappa2_neuron` vs `frozen_parallel` scores `z=-2.5539` (`<3 sigma`) and passes only via a unique OR clause `(abs(d)>=3 and welch_p<0.01)` (`d=-167.727`, `p=1.4e-5`). Moreover `frozen_parallel` shifts `+0.116533` (`20.7x` grok shift `|-0.005632|`), violating prereg "remaining flat", and `mlp97_gelu`/`tx53_gelu` omit `zero_wd`/`frozen_parallel`. | Post-hoc OR clause relaxes a failing preregistered cell; control-flatness assumption and GELU control parity fail silently. | Remove the post-hoc OR clause (or preregister/amend cleanly), report `frozen_parallel` `kappa2` honestly as a separation-only control (`z=2.55`), and run `zero_wd`/`frozen_parallel` on GELU. |

### `[P2]` Minor / Hardening / Clarity (11 Defects)

| # | Location | Evidence | Impact | Remediation |
|---|---|---|---|---|
| **P2-1** | `arm2_verify.py:1834, 1836, 1839-1843` | `sigma_ctrl` and `pooled_std` floor at `1e-6`; degenerate branch returns `p_val=0.0` whenever `g_std == 0.0 and c_std == 0.0` and `|g_mean - c_mean| > 1e-12`. | Latent `z`/`d` inflation if variance collapses, or `p=0.0` from `n=3`. | Use exact permutation / non-parametric check for zero-variance cases and flag floored denominators. |
| **P2-2** | `arm2_verify.py:140-148, 254, 266` | `loads_strict_json` accepts lone surrogate escapes (`"\ud800"`) and unbounded big-int literals (`400` digits); malformed JSON raises `json.JSONDecodeError`, and `scan_dir_hygiene` raises unwrapped `SyntaxError`/`OSError` instead of `VerificationError`. | Low (fail-closed on crash; canonical dump re-escapes surrogates), minor error-contract inconsistency. | Reject lone surrogates in `parse_str` / big ints if bounded; wrap parser/AST/IO exceptions in `VerificationError`. |
| **P2-3** | `arm2_verify.py:1766-1771` vs `1328` | `_memo_idx` comment states fallback `"index 2 (step 120/150)"`, but MLP `ckpt_steps[2]` is `220`; `frozen_parallel` never hits `train_acc >= 0.90` so its `Delta` anchors at fallback step `220`/`150`. | Comment inaccuracy; control `Delta` window lacks explicit alignment semantics when memorization never occurs. | Fix comment to `220/150` and align non-memoizing control `Delta` to matched grok memo step (or document fallback). |
| **P2-4** | `arm2_verify.py:1372-1376, 1631-1635` vs `PREREG_Q129.md:73` | `curv_jump_ratio` computes input-wise Jacobian finite-pair difference `||J_i - J_{i+1}||_F / (||J_i||_F + ||J_{i+1}||_F)`, not "2nd-order intersection curvature". | Metric naming drift from prereg (descriptive/secondary vs `kappa2`/`skew`). | Clarify operational definition in report/prose or align metric name. |
| **P2-5** | `arm2_verify.py:956-963, 1932-1937` | In `A4`, `f_l2` multiplies by `gain_ratio` after `delta_weff` is recorded (`max_delta_weff = 0.0` omits the post-matching OLS rescale); `transverse_bending_acc` threshold is chosen on the same 20 models. | Report table headline omits post-matching gain rescale (`linear_probe_roc_auc` `0.50-0.58` confirms no confound); in-sample threshold makes `acc` mildly optimistic (AUC unaffected). | Document the OLS gain rescale in the `A4` table footnote; use held-out/LOO threshold for `acc`. |
| **P2-6** | `arm2_verify.py:511-547, 1209-1221`; `STAGE1_REPORT.md:95-97` | `LinearGaussianNullModel.forward()` returns the noise-free linear map (`H @ W_lin + b_lin`); Gaussian noise `Z_n` is drawn only inside `__init__` to measure `cov_match_rel_err` (`0.0483`). | Null label reads slightly stronger than the noise-free linear map actually scanned. | Scan linear+noise realizations or relabel as linear null with covariance-matched Gaussian check. |
| **P2-7** | `arm2_verify.py:691, 770-772, 866` | `sae_train` FLOP formula (`6 * steps * n * d * m_dict`) omits Adam/bias/renorm (~1.5–2x undercount, making the `186x` claim conservative); `fourier_stein` omits `cos/sin` calls; `transverse` omits tiny clustering overhead. | Minor cross-method FLOP accounting asymmetry (error favors baselines). | Include backward/Adam/transcendental terms uniformly across methods. |
| **P2-8** | `arm2_verify.py:222-306` vs `PREREG_Q129.md:106-108` | `scan_dir_hygiene` checks `is_symlink()` before `read_bytes()` without `O_NOFOLLOW`, reads whole files unboundedly, and scans `arm_dir` only (omitting parent `PREREG_Q129.md` covered by prereg §5; verified clean independently). | Defense-in-depth / scope hardening nit in an otherwise sound scanner. | Open files with `os.O_NOFOLLOW`, stream large files, and scan `PREREG_Q129.md` or state arm-level scope. |
| **P2-9** | `STAGE1_REPORT.md:19, 173` (`arm2_verify.py:2343, 2253`) | `KG_2_2` table row states `"+ 3 controls"` unconditionally even though GELU ran only `random_label`; boundary prose states TX block `kappa_2` shifts `"sharply negative across all 3 controls"` without noting `tx53_relu` seed-22 `+0.013` / Welch `p=0.192`. | Prose slightly overstates GELU control coverage and TX `kappa_2` cross-seed robustness compared to the tables. | Qualify both lines per-activation and note TX-53 seed-level dispersion. |
| **P2-10** | `arm2_verify.py:656-692` | `method_sae_train` uses `float32`, omits decoder bias (`b_dec`), and uses a single fixed `l1_coef=0.60` (independent sweep `{0.05, 0.1, 0.2, 0.6}` confirmed `0.60` yields the highest F1 `0.208`, so `sae_l1` is not handicapped by `0.60`). | Minor baseline-architecture nit; `sae_topk` (`0.783`) is the primary SAE baseline and is steelmanned. | Add `b_dec` centering and document the `l1_coef` sweep. |
| **P2-11** | `arm2_verify.py:320-321` (cf. `PREREG_Q129.md:58`) | Docstring states `d_r ln C\|_2 = -H_path`; exact identity for general unnormalized conductances is `d_r ln C_j\|_2 = ln R_j - 2 H_j` (collapses to `-H` under unit-conductance normalization). The implemented second derivative `kappa2` (`348`) is exact. | First-derivative docstring/formula nit only; implemented `kappa2` is unaffected and verified exact. | Correct docstring to state the normalization condition (`C_j = 1`) or exact `ln R_j - 2 H_j` form. |

---

## 5. Remediation Gate for R2 Sign-Off

Before promoting Arm 2 to `PASS` in Round 2:
1. Either execute `d=32` (`2A`) and `p=113` (`2B`) + `zero_wd`/`frozen_parallel` controls on `mlp97_gelu`/`tx53_gelu`, OR formally log and justify the `d=8`/`p=53`/GELU-control deviations in `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`, and `PREREG_Q129` addendum.
2. Repair `KG_2_3` statistical gating (`_phase_shift_stats` two-group variance / Welch `p` + cross-seed sign consistency, remove the `frozen_parallel` post-hoc OR clause, and reconcile `frozen_parallel` flatness vs separation) and update `STAGE1_REPORT.md` wording (`P2-9`).
3. Re-run `arm2_verify.py`, `3x -I --check --test`, and per-file `audit-check`.
