# Independent Blinded External R2 Re-Audit — Track S261 / EXP-Q129 Arm 3C

**Audit Verdict: PASS** — all 10 Round-1 findings closed; headline outcome (`FAIL_INTEGRITY_OR_NULL_COLLAPSE`, `overall_pass=false`, `N0`) stands and is honestly classified. Two new minor (P2) attestation/statistical-hardening observations; no integrity, leakage, or gate-falsification defects.

---

## 1. Coverage Manifest (exact slices read, read-only)

| File | Slices read |
|---|---|
| `PRIOR_ART_ADDENDUM_Q129_BOOST.md` | 1–18 (full) |
| `arm3c_innercv_curl_and_crossfamily/PREREG_Q129_ARM3C.md` | 1–108 (full) |
| `arm3c_innercv_curl_and_crossfamily/STAGE1_REPORT.md` | 1–128 (full) |
| `arm3c_innercv_curl_and_crossfamily/VERIFICATION_ATTESTATION.json` | 1–166 (full) + targeted grep |
| `arm3c_innercv_curl_and_crossfamily/arm3c_verify.py` | **1–6404 complete**: 1–243, 244–631, 632–1060, 1061–1362, 1363–1812, 1813–2262, 2263–2697, 2698–3147, 3148–3597 (+gap-fill 3551–3598), 3598–4047, 4048–4497, 4498–4947, 4948–5397 (+gap-fill 5331–5398), 5398–5847 (+gap-fill 5790–5848), 5848–6297 (+gap-fill 6235–6298), 6298–6404; def-line grep |
| `arm3c_innercv_curl_and_crossfamily/STAGE1_VERDICT.json` | 1–120, 1228–1475, 1474–1923, 1980–2242, 2243–2363 + targeted greps (no bulk per-prompt arrays) |
| `…/metrics_c2_fit_bridges_cpu.json` | 20–29, 4927–4995 + greps: corpus meta 4–15, tokens 4996–4999, runtime 4992–4993, 336 `rank_k_eff/m_eff/strict_k_lt_m` hits (103–4852) |
| `…/metrics_c1_c2_qwen_base.json` | 9128–9160 + greps: 5–10, 9107, 9110–9121, 9443–9449, 9456–9497 |
| `…/metrics_c1_c2_gemma4.json` | 9128–9160 + greps: 5–10, 9107, 9110–9121, 9443–9449, 9456–9497, 9502 |
| `…/metrics_c1_qwen_inst.json` | greps: 5–10, 9107, 9114–9138, 9144–9155 |
| `…/metrics_c2_graft_gemma4_to_qwen.json` | greps: 3–7, 8098, 8298–8299, 8304–8329, 8332, 8335–8346 |
| `…/metrics_c2_graft_qwen_to_gemma4.json` | greps: 3–8, 8099, 8299–8300, 8305–8330, 8333, 8336–8347 |

All 12 manifest files inspected. Constraint honored: only `read_file`/`grep_search`/`glob`; no execution, so SHA-256/byte counts were cross-checked **between artifacts**, not recomputed.

---

## 2. R1 Closure Matrix (10/10)

| ID | Status | Evidence (`file:line`) |
|---|---|---|
| **P1-1** C2 strict disjointness + live rerun | **CLOSED** | `arm3c_verify.py:1635-1710` `assert_strict_disjointness` runs 8 fail-closed checks (text, entity-key, raw entity, target, cross-role entity↔target, surface, stem, prefix4) over all 3 split pairs; `:1607-1632` deterministic 14-suffix stemmer; `:1713-2048` fixed split-disjoint tables; `:2051-2133` 1:1 alignment + equal-length swaps + BOS=2. **Manual sweep of all 704 items** (countries/capitals/languages, cities, verbs, antonyms, categories, figures, professions, 160 IOI names, places/objects, general-prose vocab) found **zero** cross-split surface/stem/prefix4/entity/target collisions; near-misses (`pen`ᴼᵇʲ-test vs `pencil`-train, `Jon`-train vs `John`-test, `Rosa`-train vs `rose`-test) are distinct lexemes below the locked prefix4 threshold; shared template words correctly scaffold-excluded (`:1622-1632` region). R5_20a/20b/21a/21b/22 (`:6209-6248`) hit `CORPUS_ENTITY_TARGET_LEAK`/`CORPUS_TARGET_LEAK`/`CORPUS_SURFACE_LEAK`/`CORPUS_STEM_LEAK`/`C2_STRICT_DISJOINT_UNVERIFIED`. Receipts: fit `:4-15,4996-4999`, qwen_base `:9110-9121,9443-9446`, gemma4 `:9110-9121,9443-9446` → overlaps **0/0/0/0**, prompts **480/96/128**, tokens **4440/928/1120**, strict flag `true`; verdict `:20-36` and report `:21` match; assembly re-require flag on 3 receipts (`:4969-5575`). |
| **P2-1** guard wrapper + attestation | **CLOSED** | `arm3c_verify.py:4767-4857` parent requires guard script, `guard_env_active`, rc=0, parent-measured post-exit <50 MiB, rewrites receipt `guard_invoked=True`; `:4860-4902` pipeline; `:4907-4966` assembly requires `guard_invoked`/`guard_env_active`/`min_mem≥5`/`req_idle`; R5_23 `:6251-6254`. All 5 GPU receipts: `guard_env_active=true`, `guard_invoked=true`, `min_mem=5`, `idle=true`, `timeout=900`, `alloc=0`, `post_exit=2.0`, `verified_in_parent=true` (qwen_base `:9486-9497`; inst `:9144-9155`; gemma4 `:9486-9497`; graft-gq `:8335-8346`; graft-qg `:8336-8347`). Verdict `:2243-2357` `post_exit_mib=2.0`×5; attestation `:105` `2.0`. (Nit: `guard_timeout_s` not re-validated at assembly — launcher-pinned constant; not security-critical.) |
| **P2-2** 31/31 R5 + attestation parity | **CLOSED** | `arm3c_verify.py:6097` docstring "all 31"; 31 controls `:6113-6272`, `require(len==31)` `:6273`; each hits a named code, none vacuous (synthetic baseline assembles cleanly `:6131-6133`; single-field tampers caught). `run_check_verification:6276-6324`: live 704-item corpus re-check, `/tmp` leftover scan, `_strict_json_eq` re-derivation, payload-SHA, canonical-byte, and report-render parity. Attestation `:119` `all_passed=true`, `:153` `n_controls=31`, names `:121-152` match code; `bit_identical=true` `:61,91`; manifest SHAs cross-match verdict `:2242,2361` and report `:8-9`. (Vacuous supplementary `audit_check` → new R2-P2-1 below.) |
| **P2-3** `rand_orth` 2-pass orthogonalization | **CLOSED** | `arm3c_verify.py:3183-3205` rank-revealing QR (`diag>1e-12·max`) + 2-pass MGS; call site in `run_part_c1_nested_steering:3225-3647` enforces strict unit + residual `<1e-11` vs **both** `tr_diff`/`tr_eap`. Parallel anchors → rank-drop keeps independent col; zero anchors → skipped; empty span → unchanged random unit. Selftest oracle `:5817-5823` residual `<1e-12`. |
| **P2-4** `_unit_vec_checked` no silent fallback | **CLOSED** | `arm3c_verify.py:3208-3222`: NaN/Inf→`NON_FINITE_STEER_VEC`; zero+strict→`DEGENERATE_STEER_VEC`; zero+allowed→flag+count (no `q_unsup[0]` fallback anywhere). Only call sites: `rand_orth` strict + 7 methods `allow_zero_degenerate=True`. `degenerate_direction_count=0` in all 3 C1 receipts (`:7` each). R5_24a/b `:6257-6259`. |
| **P2-5** strict `k<m` + 256D ridge label | **CLOSED** | `arm3c_verify.py:158` `OBLIQUE_RANKS=(8,16,32,64,128)`; `:2232-2292` rejects `k≥m`; fit `:3821-4101` `m_eff=256`, fail-closed `OBLIQUE_FIT_FAIL`, full-rank 256D ridge logged separately; assembly per-row `require(0<k_eff<m_eff)`; R5_25 `:6262-6265`. Fit receipt: **112× `rank_k_eff=128`, 0× {8,16,32,64,256}**, `m_eff=256` everywhere (`:103-4852`). Verdict `n_layers_strict=28/28` both dirs (`:1358,1442`); `mean_28_subspace_ridge_256d_r2` 0.889035/0.510425 (`:1307,1391`) cleanly separated from `oblique_pobl` 0.879966/0.508584; report `:59-60`. |
| **P2-6** NVML decode + `mem_fail` | **CLOSED** | `arm3c_verify.py:697-705` + `:170-181` documented 9-bit map; `NvmlEnergyMonitor:708-987` tracks `_mem_ok/_mem_fail`, completeness requires `mem_fail==0 ∧ thr_fail==0 ∧ poll_fail==0`; `validate_nvml_telemetry_bounds:990-1046` recomputes decode + bounds + energy cross-check; R5_26a/b `:6268-6272`. All 5 GPU receipts: `mem_fail=0`, `poll_fail=0`, `throttle_fail=0`, mask `0x404`→doc `SwPowerCap`+undoc `0x400`, `has_undocumented=true`, `telemetry_complete=true` (e.g. qwen_base `:9456-9480`). Verdict `:2260-2263` etc.; report `:31-35`. |
| **P2-7** `fstat` size+mtime TOCTOU | **CLOSED** | `arm3c_verify.py:304-337` `O_NOFOLLOW` ancestor chain + leaf, `S_ISREG` pre/post, `st_ino/dev/size==len(data)`, `st_mtime_ns` pre/post; `:340-375` atomic write: NOFOLLOW dir chain, unpredictable temp, `O_CREAT|O_EXCL|O_NOFOLLOW`, fsync, `os.replace(dir_fd)`, dir fsync. R5_19 `:6203-6208`. |
| **P2-8** mKNN autocorr-adjusted p | **CLOSED** | `arm3c_verify.py:2412-2430` circ-shift `(1+ge)/n`, shifts 1..n−1; `:2433-2494` ac1 clamp ±0.95, `n_eff∈[1,n]`, Bartlett L=4, LRV≥1e-18, CBB-wrap/MBB-no-wrap; `:2497-2610` `r1_eff=max(ac1_z,ac1_x·ac1_y)`, two-sided HAC t (df=n_eff−1), block-perm `(1+ge)/2001`, re-ranked CBB/MBB Spearman CIs. `mknn_crossover` carries **only** adjusted p (verdict `:1505-1543,1757-1795`; no `raw_p`). Values match report `:89-90`; `n_eff` math verified (13.08/11.54/13.93/15.77 from ac1 0.3633/0.4163/0.3356/0.2794). (3c tracking residual → new R2-P2-2.) |
| **P2-9** pinned DOFs + "R2 P2" wording | **CLOSED** | Verdict `:2-8` `analytical_dofs_pinned` (all 5 keys); code: equal-weight `/len(depths)` C1 pooling (`:3577-3597`), `i_val*=argmin` mid mean val FP KL of sR/P_obl (`:4243-4513`), `delta_r2=obl−max(sR,sR_pca)` (`:4969-5575`); per-dir objective verdict `:1711,1963`; report `:21` pin + `:15` "Closes Arm 3 R2 P2". |

---

## 3. New R2 Findings

**[P2] R2-P2-1 — Vacuous supplementary `audit_check` attestation.**
`VERIFICATION_ATTESTATION.json:45-57`: `passed=true` (line 52) with `files_scanned=0` (49), `py_files_scanned=0` (53), `json_files_scanned=0` (50). A scan of zero files cannot substantiate the prereg `KG_3C_4` clause "audit-check --safety-scan --include-host-hygiene --strict-ancestors PASS" (`PREREG_Q129_ARM3C.md:94`). **Impact:** attestation-quality gap only — the gate-enforcing scan is the arm's own `audit_arm_workspace_hygiene` (`arm3c_verify.py:538-608`, `require(scanned>0)`), which is non-vacuous (`STAGE1_VERDICT.json:84` `scanned_files=11`, report `:18` `files=11`). **Fix:** re-run the plugin audit-check against the arm directory (expect 11 files) and refresh the attestation, or explicitly label the block out-of-scope.

**[P2] R2-P2-2 — `KG_3C_3c` Holm still built on raw i.i.d. permutation p (prereg-locked, disclosed, outcome-neutral).**
`arm3c_verify.py:5428-5476` (3c block within `assemble_verdict_from_receipts`) uses `spearman_perm_test` (`:2383`) raw p for the 20-test Holm family over 28 autocorrelated depths; `circ_shift_p` is co-logged but not gate-bearing (`STAGE1_VERDICT.json:1980-2241`, report `:96-117`). This is **exactly** what the locked prereg prescribes ("Holm-corrected … vs B=2,000 layer perms", `PREREG_Q129_ARM3C.md:91`), so it is not a remediation regression — P2-8's mKNN scope is fully closed. **Impact:** raw-p Holm is anti-conservative under depth autocorrelation, but `passing_geom_predictors=[]` (verdict `:75`) even under raw p, so no verdict effect. **Fix:** future prereg amendment to Holm over circ/HAC p for 3c, matching the mKNN treatment.

**P0: NONE. P1: NONE.**

---

## 4. Scientific & Engineering Verification Summary

- **KG_3C_1 = FAIL (honest):** 1a PASS — max exact applied-vector `util_cap` KL **0.149775 ≤ 0.15** re-verified per fold/method across 3 models × 3 tasks × 3 depths × 4 folds × 8 methods (verdict `:46`, receipts `:9`); 3 EAP non-vacuity cells (≥2). 1b FAIL — 0 passing curl cells (Holm over 54 cell + 18 pooled tests). Nested 16/8/8 folds, `test_fold_selection_used=false`, Gemma sliding mask `(k>q)|((q−k)≥512)` + BOS=2 attested.
- **KG_3C_2 = FAIL (honest):** 2a fails (sR mid R² 0.1921/0.1913 < 0.25 floor; null-separation Holm fails). 2b: P_obl beats best-Procrustes **+0.6242/+0.2944** (Holm 0.001, CBB/MBB CIs > 0) **but** ridge-closeness gap 0.0492/0.1544 > 0.02 → fails the locked conjunction. Strict k<m 28/28 both directions.
- **KG_3C_3 = FAIL (honest):** 3a fails (layer-perm KL adv 0.156 < 0.5 gq / negative qg; gq clean acc 51.0% < 65%; qg swap 0% < 20%); `fp_beats_lt_gq=true` (self-FP 1.0 ≥ 0.8, FP>LT swap). 3b fails (gq direction negative). 3c fails (no consistent-sign predictor clears both directions). mKNN peaks d18 (0.722266) vs swap peaks d26/d27 — dissociation honestly reported with adjusted inference.
- **KG_3C_4 = PASS:** guard×5, VRAM ≤ 4.6398 ≤ 6.5 GiB, RSS ≤ 2.205 < 2.5 GiB, alloc=0, parent post-exit 2.0 < 50 MiB, NVML complete, disjoint 0/0/0/0, hygiene 11 files, staging clean.
- **Classification:** `FAIL_INTEGRITY_OR_NULL_COLLAPSE`, `overall_pass=false`, `N0` — correct per prereg §5 (2a fails); energy tag `UNCONTROLLED_LAPTOP_NOT_CLAIMED` + disclaimer everywhere; addendum baselines N0, no N1 claim.
- **R5:** 31/31 domain-valid negative controls, named fail-closed codes, non-vacuous; `--check` enforces byte-level verdict re-derivation + deterministic report render parity.
- **Cross-artifact parity:** report ↔ verdict ↔ 6 receipts ↔ attestation numerics and SHAs all consistent (payload `1cc941b1…`, script `9e49aa4a…`, prereg `259e9e1d…`, verdict `fcdb10a2…`, report `2ae9d1b3…`); Gemma depth map = `round(34i/27)` (28 unique), Qwen = 0..27; mKNN grid `[0,4,9,14,18,22,27]` identical in fit receipt and verdict; energy `Wh≈W·s/3600` cross-checks within display rounding.
- **Limitations:** read-only audit — SHA-256/byte counts cross-checked between artifacts but not recomputed; parent/sibling anchor files are outside the snapshot so `--check` is not re-runnable here; GPU/NVML values are attested, not re-measured.

---

## 5. OVERALL VERDICT

**PASS** — R1 closure **10/10 CLOSED**; no regressions in prereg thresholds, nested CV, C2 alignment/grafting, or cross-artifact parity; honest `FAIL_INTEGRITY_OR_NULL_COLLAPSE` / `N0` headline stands.

**P0: 0 | P1: 0 | P2: 2**
