# Blinded External Audit Report — Track S259 / EXP-Q127 Arm D (`arm_d_neural_tomography`) — Round 2

- **Audit Date (UTC):** 2026-12-02
- **Harness / Model:** `opencode` / `opencode-go/glm-5.3` (strictly non-Claude per `SOP-11` / `H4`; launched via `ext_worker_run.py`, `cli=opencode rc=0`, `elapsed=468.5s`)
- **Blinding Hygiene:** Clean neutral prompt (`prompt_sha256=32bda83ecff4...`, zero model/vendor/tier/harness/CLI names, zero host paths), isolated read-only snapshot (`chmod -R a-w`, `PYTHONDONTWRITEBYTECODE=1`)
- **Snapshot SHA-256 Manifest:**
  - `PREREG_Q127.md`: `0af035b6082dbaf85346bf4115c123ebd2ee50a746371e5259cfd4d08b6372f6`
  - `arm_d_neural_tomography/arm_d_verify.py`: `6e2b5837dda926e25acd79296228c124ed9c1faa4f100611e023706bf90879e5`
  - `arm_d_neural_tomography/STAGE1_VERDICT.json`: `1f62cabb094faa41a0293d1f773f8ba327656e1a515d4d646838d72f82cb0226`
  - `arm_d_neural_tomography/STAGE1_REPORT.md`: `ef29bcd19a15fb0f9b633961b5e7317e403f44554cf6afa641231bd8c55fc4e8`
- **Local Pre-Audit Verification Receipt:**
  - `3x -I` (`CUDA_VISIBLE_DEVICES=""` with `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` on `arm_d_verify.py --check`): **PASS (3/3)**, `overall_pass: true`, `KG_D1..KG_D6: true`, identical `verdict_sha256` & `report_sha256`.
  - Hygiene: `bare_asserts=0`, `WEIGHTS=0`, `ELF=0`, `pyc=0`, `CRLF=0`, `symlink_dir_count=0`, `symlink_file_count=0`.
  - `aletheia audit-check --safety-scan --include-host-hygiene` (1 path per call across `arm_d_verify.py`, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`): **PASS (3/3)**, `leak_count=0`, `safety_findings_count=0`.
- **Verdict:** `PASS — DEFECTS: NONE`

---

The H_b shared-intersection line values are also independently confirmed: E L3 = 3.114606 / 1.211366 vs JSON 3.114614055 / 1.2112918 (with the analytic pole law `2ln2·|u_b|·|W3[:,b]|` matching to ~1e-4 relative), c1 ratios exactly 0.500000, and the twin's E at FD-noise floor (~5e-7). All verification steps are now complete. Here is the Round 2 audit report.

---

# Round 2 Adversarial Re-Audit — `EXP-Q127` Arm D (`s259_arm_d_audit_r2`)

## 1. Executive Summary

Round 2 re-audit of the four-file snapshot (`PREREG_Q127.md`, `arm_d_verify.py`, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`) confirms that **the single P1 defect and all thirteen P2 defects from Round 1 are resolved, with no regressions and no newly introduced defects.** The replacement `L2_w8` twin is now the *exact algebraic* identical-8-hyperplane twin of `L3_4_4` ($\widetilde{W}_1=[W_1;W_2W_1]$, $\widetilde{W}_2=[\tfrac12 W_3W_2,\ \tfrac12 W_3]$) — I rebuilt it independently in exact rational arithmetic and confirmed every claimed identity, including the $F_1^{L2}=\tfrac12 F_1^{L3}$ law and the pure black-box like-for-like 2D-DAG shared-intersection contrast, reproducing the deliverable's numbers to 4–7 significant digits with an independent implementation. `--check` re-derivation passes with exit 0 and byte/SHA parity against my independently computed file hashes. Independent out-of-sample testing (L=5, L=6) validates the previously overstated depth-envelope law, which is now honestly scoped. Zero oracle leaks, zero bare `assert`s, zero tautologies found.

## 2. Item-by-Item Verification

| Item | Status | Evidence (file / line / observed value) |
|---|---|---|
| **[P1-1a]** Exact $W_{\mathrm{eff}}$ identity, 8/8 normals, non-collinearity, 0 angle diff, $F_1^{L2}=\tfrac12F_1^{L3}$ | **RESOLVED** | Builder `arm_d_verify.py` L1214-1244 (requires `weff_l2 == w_eff`, exact 8-normal equality, 28 pairwise non-collinearity requires) and `run_part_d1` L1319-1368. JSON: `exact_weff_max_diff_q="0"`, `exact_8_hyperplane_normal_max_diff_q="0"`, `exact_8_hyperplane_angle_max_diff_dec="0.000e+00"`, `exact_f1_half_proportionality_err=2e-15`. **Independent:** my Fraction rebuild gives `W~2@W~1 == W_eff == W3@W2@W1` (exact), 8/8 normals identical, all pairs non-collinear; independent FD check of the half-law over 4 points: rel err `2.83e-11`; JSON's own `f1_norm` 12.254111182 vs 24.508222364 is exactly 2×. |
| **[P1-1b]** Pure black-box isolation | **RESOLVED** | `tomograph_sealed_oracle` (L789) and `probe_1d_straight_line` (L918) receive only `oracle(x,eps)` + `d_in`; `verify_2d_cross_layer_dag_coupling` (L968-1003) receives only the two sealed oracles, black-box `res_l2/res_l3` peak dicts, and `d_in` — full function body read; no weight/normal access anywhere in the probe path. |
| **[P1-1c]** Like-for-like 2D-DAG on shared $H_a,H_b$ approaching $H_a\cap H_b$ | **RESOLVED** | Code requires L2_w8 detected peaks at both shared thetas (<1e-4; observed `0.0`), c1 ratio ∈ [0.49,0.51] at θ_b, on all H_a/H_b line points, E separation (`>0.5` vs `<1e-4`), C_perp separation (`>1.0` vs `<1e-2`), and >2× C_perp growth toward the intersection (L1477-1491). JSON: ratio `0.5`/`0.500001`/`0.5`; E 1.835806562 vs 7.23e-07 (2539809.9×); H_b 3.114614055/1.2112918 vs 3.747e-06/7.233e-06; H_a C_perp 1.819654352→5.575948904 vs L2 at 3.9e-04/1.7e-03. **Independent reproduction (correct rows W1[1]/W2W1[1]):** c1 ratio 0.500000; E 1.835808/3.114606/1.211366; C_perp 1.819651→5.576621 (growth 3.065 vs JSON 3.064); analytic pole law $|E|=2\ln2\,|u_b|\,|W_{3[:,b]}|$ matches all three E values to ≤2.5e-5 rel. |
| **[P1-1d]** Code/JSON/report consistency | **RESOLVED** | Every number in report §2 (L41-L51) cross-matches JSON (twin table, separations 232288.92×/2420.98×, 1D probe 0/8/8, 2D-DAG block, classifier disclosure); `--check` byte-parity confirms renderer ↔ verdict ↔ disk. |
| **[P2-1]** Programmatic templating | **RESOLVED** | `render_stage1_report` L3073-3280: 100% f-string templating from `verdict` — Pisot means (L3248), non-normality ratios (L3250), noise-floor row via `nf_clean`/`nf_broken` (L3264), max Decimal errors computed (L3086-3095). Only structural math constants (3ln3, −2ln2, group order 384 — stored in verdict) appear as literals. |
| **[P2-2]** Honest depth-envelope scope | **RESOLVED** | Renderer L3195 / report L69: "verified numerically at tested depths $L\in\{3,4\}$ (matching the general algebraic law for $L\ge3$)", with `env_tested_ls` computed from data. **Independent out-of-sample check:** my own Newton Kirchhoff solver confirms the formula at L=5 (err 5.9e-11) and L=6 (err 3.9e-11), validating the "general law" characterization. |
| **[P2-3]** Principled M5 threshold | **RESOLVED** | L2446-2451: `rec_frac_m5 >= 0.90 and detected > 4*d_out`, rationale string L2460 (grid step 1.309e-3 > min_gap 8.937e-4) rendered at report L105; observed 0.9574 / 5.0×. M6 gate `> 3*d_out (=30)` on 6.4% sub-arc with crowding rationale; observed 44 / 4.4×. |
| **[P2-4]** Classifier fallback disclosure | **RESOLVED** | `classifier_branch` recorded for all 7 twins (L1434); `L2_rank2_w5` → `L2_with_dn_marginal_or_collinear_anomaly` (JSON L162), documented branch comment L892-897, disclosed at report L51 with `class_counts`, `max_c2_perp_rel=0.050296` vs `dn_thresh=0.05`, `max_e_norm=1.5429e-05`. |
| **[P2-5]** Dynamic KG_D6 | **RESOLVED** | `build_verdict` L3286-3319: live prereg-anchor verification, script-anchor hex validation, AST bare-assert count (0), source hygiene; JSON `part_d6_in_script_hygiene` records all four dynamically; scope honestly `in_script_plus_external_cli` with 3 external gates listed as *required* (report L7). |
| **[P2-6]** Symlink-directory rejection | **RESOLVED** | L3015 `require(not arm_dir.is_symlink())`; L3026 `os.walk(..., followlinks=False)`; L3027-3030 reject symlink dirs (`is_symlink()`/`os.path.islink`) fail-closed; L3037-3038 file symlinks too. `--check` hygiene: `symlink_dir_count=0, symlink_file_count=0`. |
| **[P2-7]** No vacuous ε=0 self-comparison | **RESOLVED** | L1396-1421: canonical targets computed independently from exact rational `W_eff`/`W_eff_rank2`; all 7 twins compared at ε=0 (`weff_eps0_max_diff_vs_canonical`, ≤7e-15). |
| **[P2-8]** Signed 3ln3 slope | **RESOLVED** | L2350 `require(b2_slope > 0.0, ...)`; JSON `arm_b_2x2_untied_slope_signed=3.295836914`, `arm_b_2x2_untied_eps0_null=0.0`; report L96 renders "+3.295836914 vs. exact +3ln3, err = 4.85e-08". |
| **[P2-9]** Decimal(50)→Decimal(60) rename | **RESOLVED** | `WORK_PREC=60` throughout; JSON keys `decimal60_exact_theorem_checks`/`decimal60_stencil_constant_checks`; grep finds zero `Decimal(50)`/`decimal50` occurrences. |
| **[P2-10]** Clean zero formatting | **RESOLVED** | `_dec_sci` zero branch (L262-267) emits `0.000e+00`; all ~20 zero values in JSON/report use it; grep finds zero `0.000e+3`. |
| **[P2-11]** 1D probe in report | **RESOLVED** | Report L49 from verdict block: window `[-6.0,6.0]`, L1=0, L2_w8=8, L3_4_4=8, max diff `0.00e+00`. Independent line analysis: all 8 crossing t* ∈ (−4.10, 3.56), min gap 0.074 — 8/8 resolvable, identical for both nets by construction. |
| **[P2-12]** Loader/anchor hardening | **RESOLVED** | `_parse_sha256sums` strict 64-char lowercase hex (L2159-2172); single pinned dirfd (`O_DIRECTORY\|O_NOFOLLOW` walk) for `SHA256SUMS`+`model_int8.json` (L2179-2185); `base64.b64decode(..., validate=True)` (L2198); live on-disk PREREG SHA-256 in `--check` (L3417-3429). My hashes: PREREG `0af035b6...`, script `6e2b5837...` — both match all anchors. |
| **[P2-13]** Explicit stencil constants | **RESOLVED** | `verify_stencil_constants_decimal` L538-586 verifies both $(3\ln3)$ cusp and $(-2\ln2)$ even pole in Decimal(60) with fail-closed requires <1e-50; JSON `1.020e-57`/`2.000e-58`/`1.000e-59`; report L32-33. Independent float check: both stencil identities exact to ~1e-15 (they are exact algebraic identities; Decimal residuals are pure rounding). |

## 3. Regression & Independent Execution Check

- **`--check` run** (`PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" python3 -I -B arm_d_neural_tomography/arm_d_verify.py --check`): **exit 0**, `overall_pass: true`, all six kill gates `true`, hygiene pass (0 ELF/CRLF/pycache/forbidden/symlink/host-leak over 3 files). Re-derived `verdict_sha256 = 1f62cabb...` and `report_sha256 = ef29bcd1...` are **byte-identical to my independently computed SHA-256s** of the on-disk artifacts → exact full-rederivation parity, including live re-load of the read-only `M5`/`M6` micro-models.
- **Exact twin math (independent Fraction rebuild):** $W_3W_2W_1=W_{\mathrm{eff}}$ ✓; $\widetilde W_2\widetilde W_1=W_{\mathrm{eff}}$ ✓; 8/8 normal equality ✓; pairwise non-collinearity ✓; $F_0$ equality to canonical $W_{\mathrm{eff}}x$ (1.8e-15) and $F_1^{L2}=\tfrac12F_1^{L3}$ (2.8e-11 rel FD) ✓; crossing-angle sets identical, and the code's black-box θ refs (0.288995468/0.944289547) point at exactly $W_1[1]$/$W_2W_1[1]$ ✓.
- **2D-DAG numbers (independent FD implementation, exact-normal reconstruction):** E at shared θ_b: 1.835808 (JSON 1.835806562); H_b line: 3.114606/1.211366 (JSON 3.114614055/1.2112918), c1 ratios 0.500000; H_a line C_perp: 1.819651→5.576621 (JSON 1.819654352→5.575948904), growth 3.065× (JSON 3.064×), twin flat at FD noise ~1e-3 with no trend; growth reproduces from both approach sides. The pole theorem $|E|=2\ln2\,|u_b|\,|W_{3[:,b]}|$ matches every measured E to ≤2.5e-5 rel. The C_perp divergence driver is analytically $\ln|z_b(\mathrm{pt})|\sim\ln(1/\tau)$ — log growth confirmed as leading-order mechanism (per-decade slope ≈2.3–2.6 in the clean regime).
- **Hygiene/leak/bare-assert sweep:** zero bare `assert` nodes (grep + in-script AST both 0); sealed closures expose only `oracle(x, eps)`; no oracle-internal state read by any probe; 157 fail-closed `require(...)` gates; no self-throws (all R5 controls execute the real tomograph/reciprocity/Kirchhoff verifiers).
- **Cross-file consistency:** prereg/script/JSON/report anchors all match actual file hashes; every report table row re-checked against JSON (matched, including formatting conventions); all indexed function line numbers match the provided index.

## 4. Remaining Defects

**None at P0/P1/P2 severity.** Four non-defect observations, recorded for completeness:
1. *Task-metadata drift:* `arm_d_verify.py` is 3456 lines (not the 3445 stated in the audit brief); all provided index line numbers still match exactly.
2. *Vestigial counters:* `symlink_dir_count`/`symlink_file_count` in the hygiene walker can never increment (the fail-closed `require` fires first). Dead-but-harmless; symlink rejection itself is fail-closed and correct.
3. *Wording nuance:* "logarithmic growth" for $\mathcal C^\delta_\perp[F_2]$ is enforced in code as >2× growth (observed 3.06×, independently reproduced) and is analytically the leading-order $\ln(1/\tau)$ divergence; a single-term log fit over the reported range carries ~20% correction terms. The deliverable's stated numeric claims are exact.
4. *Upstream metadata:* M5/M6 carry crossed-looking upstream `schema_version` strings (`m6-harness-oracle...`/`m5-lean-triage...`); these are faithfully reported read-only model metadata, verified by live re-derivation — not a deliverable defect.

## 5. Final Verdict

`VERDICT: PASS — DEFECTS: NONE`
