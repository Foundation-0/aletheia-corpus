# Cross-Architecture Blinded R2 Audit Report — `EXP-BREV-POLYMERIZED-SM120`

- **Target Study:** `studies/brev_polymerized_sm120/`
- **Audit Round:** `R2` (Cross-Architecture Blinded External CLI + Deterministic Host Verification Gates)
- **Verdict:** **`FAIL`** (`P0=0 | P1=2 | P2=11`)
- **External Auditor CLI & Model:** `qwen` (`qwen4-max`) via `ext_worker_run.py --cli qwen --model qwen4-max --read-only --scope systems --timeout 1200` (`--approval-mode plan --safe-mode --allowed-tools read_file grep_search glob --chat-recording=false --max-session-turns 48 --max-wall-time 1200s -o stream-json`)
- **Audit Window (UTC):** `2026-12-04T09:22:08Z` to `2026-12-04T09:38:36Z` (`elapsed=982.2s`, `rc=0`, `num_turns=30`, `input_tokens=5,012,554`, `output_tokens=100,894`, `cache_read_input_tokens=4,312,348`)
- **Snapshot Isolation & Hygiene (`SOP-11`):** Read-only snapshot (`chmod -R a-w`) staged under `$HOME/.cache/aletheia-snaps/brev_sm120_audit/r2` with `46/46` `SHA256SUMS` pre-verified, `PYTHONDONTWRITEBYTECODE=1`, strict prompt blindness (zero model/vendor/tier/CLI/prior-round hints), zero GPU/Brev invocations, zero target or `AUDIT_LOG.md` edits, and full snapshot + parent cleanup post-verdict.

---

## Deterministic Host Verification Gates (Executed Independently)

All host deterministic checks ran cleanly against `studies/brev_polymerized_sm120/` with zero edits:

| Gate | Command / Scope | Result | Digest / Metrics |
|---|---|---|---|
| **Verifier `3x -I`** | `python3 -I -B verify_brev_poly_sm120.py --check` (3 runs) | **PASS** (bit-identical) | `stdout sha256: 97277ea6dbcb1c171cd686c4c51ed0ad72825533822964f872ddb8987ed701af`; `status=PARTIAL_WITHIN_MODEL_PASS_CROSS_MODEL_FALSIFIED`; `overall_pass=False`; `in_script_silicon_and_within_model_pass=True`; `in_script_cross_model_constellation_pass=False`; `raw_receipts_parsed_count=37`; `payload_sha256=3b7cb24d0ede47e09791ec55e12713a01d5016ce4d011d7bba2160feb6f1c749` |
| **R5 Suite `3x -I`** | `python3 -I -B verify_brev_poly_sm120.py --test` (3 runs) | **PASS** (bit-identical) | `stdout sha256: 7ea073691dbe9ac3cdc45d4c11bf54f617851576daeddd52b0389dc1b66a4c20`; `r5_pass=True`; `controls_caught=20` |
| **Unit Tests `3x -I`** | `python3 -I -B test_brev_poly_sm120.py` (3 runs + 3 R4 modes) | **PASS** | `12/12 OK`, `0` skipped, `stdout_bit_identical=true` across `-B`, `-O -B`, `-B -Werror` |
| **Mutation Testing** | `aletheia mutate verify_brev_poly_sm120.py --work-root studies/brev_polymerized_sm120 --test-cmd "python3 -I -B test_brev_poly_sm120.py" --guards require --max-mutants 0 --workers 8 --json` | **PASS** | `236/236` killed (`100.0%`), `0` survived, `null_mutant=passed`, `local_wrappers_detected=["require_ok"]` |
| **Static & Hygiene** | `aletheia audit-check studies/brev_polymerized_sm120 --scripts verify_brev_poly_sm120.py test_brev_poly_sm120.py --safety-scan --include-host-hygiene --strict-ancestors --json` | **PASS** | `47` files scanned (`6` `.py`, `10` `.json`), `0` CRLF, `0` pycache, `0` leaks, `0` bare asserts, `0` safety findings, `7` ancestor dirs clean, `2/2` R4 scripts passed |
| **Checksums** | `sha256sum -c SHA256SUMS` | **PASS** | `46/46 OK`; `SHA256SUMS` `sha256: a899ff95bb073ade15a905b95144b6bdccd9eceeeae1e586e6f8e54eb683d783` |

---

## Independent Router Cross-Check of External Findings

Every finding reported by the external auditor (`qwen4-max`) was cross-checked directly against targeted slices on disk:
- **Confirmed `P0=0`:** Archived metrics, raw receipts, lifecycle/spend timestamps, PTX/SASS/`ncu` data, bit-packing, NLL/PPL parity, and cross-model `FALSIFIED_CROSS_MODEL` disclosure are numerically consistent and honestly surfaced.
- **Confirmed `P1-1` (`null_mismatched_gauge == raw_procrustes_od` alias on 10/12 pairs):** Verified at `remote/arm2_2026_models_constellation_ot.py:415-419,1423-1426,1595-1607`, `STAGE1_VERDICT.json:342-367`, `STAGE1_REPORT.md:26-28`, and `verify_brev_poly_sm120.py:904-928`. On `nemotron_3p5_lightning_30b` and `qwen35_27b` (2 of 3 Sub-Regime A models) plus all 6 cross-model pairs, `mismatched_gauge_mode="raw_od"` duplicates `w_od` verbatim, so `KG5` `min_matched_beats_mismatched_regimes` (`3/3`) re-counts `raw_procrustes_od` without gating `mis_r10 != raw_r10`.
- **Confirmed `P1-2` (un-rederived headline ratios & missing R5 tamper controls):** Verified at `verify_brev_poly_sm120.py:677-678,705-708,730-735,1050-1062,1604-1747`. `gb_per_s`, `energy_tok_per_j`, `nvml_avg_power_w`, `par_reduction_sylvester_over_bent4`, `exact_sign_test_p`, `energy_w2_reduction_pct`, and `torus_w2_reduction_pct` are checked/copied as scalars rather than re-derived from archived operands; `ot_t["frob_dev_from_id"]` and Arm 3 `marginal_err` lack numeric gates; and none of the 20 R5 controls tamper with these 8 fields.
- **Confirmed `P2-1`..`P2-11`:** Verified across `remote/arm3_so3_cayley_strang_xt09.py:485-486` (`v_bad.clamp(-50, 50)`, `r_bad[:,0,0].clamp(-5, 5)` vs unclamped `:524-525` & `:447-448`), `remote/nvml_and_quant_core.py:454,484,524-525,725-726,763-768,794-797`, `remote/arm1_holoemit_u64_xt07.py:390,488-506,966-991`, `remote/arm2_2026_models_constellation_ot.py:264-276,348`, `remote/run_all_poly_sm120.sh:9-12,33-38,88`, `results/env_versions.txt:1` (`torch=2.11.0+cu128`, `cuda=12.8` vs driver/toolchain `13.2`), and `verify_brev_poly_sm120.py:303-320,446-449,515-517,578-589,685-690,813,1071-1074,1103,1132,1290,1363-1367,1488-1563`.

---

## Verbatim External Auditor Report (`qwen` / `qwen4-max`)

## Independent Adversarial Audit — `EXP-BREV-POLYMERIZED-SM120` (r2)

**Method / limitation (stated up front):** read-only inspection only (`read_file`, `grep_search`, `glob`). I did **not** execute `verify_brev_poly_sm120.py`, `test_brev_poly_sm120.py`, or any shell, so I could not cryptographically recompute the 46 SHA‑256 digests or observe a live gate run. Every numeric claim below was re-derived **by hand** from the raw JSON/CSV/PTX/SASS/TXT receipts, and every gate was traced in source. SHA integrity was verified structurally (manifest file-set = 46 = disk file-set; PTX anchors agree across three independent files), not by recomputation.

---

## 1. Verification Table

| Area | Headline claim | Raw evidence | Independent re-derivation | Status |
|---|---|---|---|---|
| **Arm 1 — PTX/SASS** | `ptxas sm_120` RC=0, 0 stack/spill, SASS 48/48/184, LDL=0/STL=0 | `kernels/wht_u64_sm120.ptx`, `kernels/tier1_sm120.ptx`; `results/arm1_holoemit_xt07/*.sass`; `arm1_...json:266` | Anchors `1ccdda55…`/`0c10981b…` identical in `PREREG:13-14`, `SHA256SUMS:11-12`, arm1 JSON. SASS = 5×`SHFL.BFLY` + 1×`BAR.SYNC` + 1×`STS` + 1×`LDS`, exactly matching the 5 warp butterflies + stride‑32 smem exchange in the PTX. `LDL`/`STL` absent (grep). `tier1` SASS `UIMAD`→`USHF.R.S32.HI 0x8`→`VIMNMX` = `(x*s+b)>>8` clamped; `LOP3.LUT 0x96` = a^b^c, `0xc0` = a&b ✓ | **PASS** |
| **Arm 1 — exactness** | 0 mismatches / 80 vectors + 65,536 tiles (4,194,304 ints), fp64 err 0.0 | `arm1_...json:266`, `:665-673` sum in verifier | `build_u64_test_vectors` = 64 basis + 2 int8 + 1 int16 + 1 alt + 1 RM14 + 1 bent4 + 6 rand8 + 4 rand16 = **80** ✓; 65536×64 = 4,194,304 ✓; s32 wrap consistent with `exact_wht64_int_vec` | **PASS** (count prose ungated → P2‑4) |
| **Arm 1 — ncu** | 3/3 CC 12.0, 569.696/569.664 µs, 53.37% DRAM, 14 used/16 alloc, 0 spills | `results/ncu/*.csv`, `*.err` | CSV CC=12.0, Duration 569696 ns, Regs 16, Local/Shared Spilling 0 ✓. `.err` = 2 lines each, identical SHA `6f14a93e…`, only the `pynvml` FutureWarning + `/opt/dlami/nvme/...` path; **no `/home/` leak** ✓ | **PASS** |
| **Arm 1 — bent₄ / PAR** | 0x7888, \|W\|=4, d_min=6, **16.0×** PAR (64× bent₆), 32/32, p=2.33e‑10 | `arm1_...json:312-322,351,358,365` | mask bits {3,7,11,12,13,14} = 30856 = 0x7888 ✓; FWHT flat \|W\|=4 ✓; RM(1,4) dists {6,10} ✓; worst_par sylvester 64.0 / bent4 4.0 / bent6 1.0 → **16.0 / 64.0** ✓ (matches closed-form H₄⊗H₁₆ derivation); 1/2³² = 2.3283e‑10 ✓ | **PASS** math; **p-value degenerate → P2‑2** |
| **Arm 1 — throughput/energy** | 946.401 GB/s, 98725.42 tok/J, 292.55 W; bent4 946.928 / 89569.68; ratio 1.000055 | `arm1_...json:61-87,93-119,54` | 3975×0.536870912 = 2134.0619 GB ✓; 3975×16384 = 65,126,400 tok ✓; 2134.0619/2.2549 = 946.401 ✓; 65126400/659.672 = 98725.4241 ✓; 659.672/2.2549 = 292.547 ✓; 0.569223/0.569192 = 1.0000545 ✓ | **PASS** data; **not re-derived by verifier → P1‑2** |
| **Arm 2 — packing** | true uint8 INT4_g64 / NVFP4_g16, 0 bit mismatches, 0 dequant diff | `nvml_and_quant_core.py:383-546`; all 3 model JSONs | Real nibble pack `(u4[:,0::2]&0xF)\|((u4[:,1::2]&0xF)<<4)`, real `float8_e4m3fn` scales, E2M1 LUT (0,.5,1,1.5,2,3,4,6) + midpoints ✓; shape/dtype guards + `require(bit_mismatches==0)` + `require(max_deq_diff==0.0)` ✓. `pack_roundtrip_calls` 162/496/410, all mismatches 0 ✓ | **PASS** (bpw label → P2‑3) |
| **Arm 2 — Sinkhorn / gauge** | live OT, 12/12 non-identity; fp64 invariance ≤1e‑11, obstruction ≥0.005 | `core:703-781`; `arm2_*.json` part_2a/2d | Log-domain Sinkhorn correct; marginals vs 1/n,1/m; dev vs I/n. nemotron 5.8e‑15 / 0.216, qwen 3.1e‑15 / 0.147, gemma 4.2e‑15 / 0.183 ✓. Verifier `_FP64_GAUGE_KEYS:85-99` exactly mirrors producer branch logic (`has_output_gate`/`has_v_norm` confirmed in JSONs) ✓ | **PASS** |
| **Arm 2 — Sub-Regime A** | 3/3 beat mismatched, 2/3 beat raw, max win p=0.0025 | `STAGE1_VERDICT.json:320-326,327-368` | nemotron 0.99>0.91 p=0.0025 ✓; qwen 1.0>0.87 p=0.0 ✓; gemma 0.92>0.89 p=0.1205 (**not counted**) ✓; gemma 0.92>0.78 p=0.0 ✓ → raw 2, mis 3 ✓ | **PASS counts; control degenerate → P1‑1** |
| **Arm 2 — Sub-Regime B** | 4/6 REGRESSED, 2/6 TIED, 0/6 won, `FALSIFIED_CROSS_MODEL` | `arm2_cross_...json`; `STAGE1_VERDICT.json:300-317` | 0.70<0.89, 0.76<0.94, 0.75<0.85, 0.78<0.90 → 4 regressed; 1.0==1.0 ×2 → tied; p 0.985…1.0 ✓. Fail-closed tamper gate `verify:951-957` ✓. Negative result **prominently surfaced**, not smoothed | **PASS (honest)** |
| **Arm 2 — R5 controls** | shuf_cal worse than calibrated 3/3; wrong_inv ΔNLL ≥2 | model JSONs part_2c | 2.201572>0.038117, 0.034292>0.019057, 0.017412>0.000797 ✓; wrong_inv 16.07/12.33/23.13 ✓; gemma shuf(0.0174)<id(0.0518) **disclosed** ✓ | **PASS** |
| **Arm 2 — NLL/PPL** | ΔNLL + log-PPL identity, n_tokens parity | all part_2c | All 30 arms: `n_tokens` 16352/16352/15648 uniform ✓; every ΔNLL = mean_nll − bf16 ✓; exp(2.098375)=8.1529, exp(18.170236)=7.7845e7, exp(26.369104)=2.8311e11 ✓; max mean_nll 26.37 < 80 so clamp never binds | **PASS** |
| **Arm 3 — Cayley/Strang** | 0 vs 139 NaNs; ortho 1.3e‑15 / 3.29e‑14; slopes 2.0049 / 0.9875; MH 0.99307; 87.76% drops | `arm3_...json:5-12,60-61,116-118,140-142` | Least-squares log-log over τ∈{.01,.02,.04,.08}: Strang **2.00495**, Trotter **0.98750** ✓; 134805/(256×600)=87.7636% ✓; Cayley rational map + SMW masking verified in source | **PASS** |
| **Arm 3 — OT-W2** | E-W2 −99.062%, T-W2 −85.295% | `arm3_...json:70,80,127,137,83,141` | (38.103957−0.357428)/38.103957 = **99.0619%** ✓; (4.383993−0.644663)/4.383993 = **85.2951%** ✓; div_sq = w2² ✓ | **Arithmetic PASS; baseline validity → P2‑1** |
| **Receipts / telemetry** | 37 parsed (18 new), 25/25 streams, 0 disallowed, 14×0x4, 58.0 °C, $6.3707/$5.5133, 0 instances | lifecycle txts, `nvidia_smi_q.txt`, `gpu_summary.csv`, `BREV_SPEND_RECEIPT.json`, `brev_ls_post_delete_zero.txt` | 07:19:54→08:28:49 = **4135 s**; →08:39:32 = **4778 s**; exec 07:29:11→08:28:21 = **3550 s**; pre-ready 366 s; post-delete 643 s ✓. 4135×4.8/3600 = **5.51333**, 4778×4.8/3600 = **6.37067** ✓. Strict ordering ✓. Bus ID / FB 97887 MiB / driver 595.112.07 cross-match ✓. SW/HW thermal + HW brake = 0 µs (`nvidia_smi_q.txt:107-109`) ✓. 7 qwen + 7 gemma streams mask=4, 7 nemotron mask=0 → **14** ✓ | **PASS** |
| **Verifier / tests / hygiene** | 20/20 R5, 46 files, 46 SHA entries, strict JSON, nofollow, scope | `verify:1595-1747`, `test:90-139,640-733,734-878`, `STAGE1_VERDICT.json:522-526` | 14 prereg + 6 extra = **20** ✓; unknown-bit test includes `1<<64` and `-1` ✓ (genuine 64-bit); dup-key/NaN/1e999/1e‑999/130-digit/CR/bool-vs-int/−0.0 all tested ✓; `../`, dir, symlink tested ✓; full write→check round-trip + `VERDICT_PARITY_MISMATCH` + `REPORT_PARITY_MISMATCH` ✓; `overall_pass=False` hardcoded honest ✓; payload SHA `3b7cb24d…` matches report ✓ | **PASS** (gaps → P1‑2, P2‑4/5/6) |

---

## 2. Findings

### P0 — Blocker: **NONE**
No fabricated or inconsistent data was found. Every headline number re-derives from raw artifacts. No gate admits a false pass on the archived data (`"pass": True` literals at `verify:540,696,759,858,1065,1185` are all reachable only after `require_ok` chains that raise `VerifyError`). No hidden negative result: the cross-model falsification, the Gemma INT4 regression, and the Gemma shuffled-cal anomaly are all surfaced in `STAGE1_REPORT.md:30,53,54,55`. No broken receipt: lifecycle/spend arithmetic is exact and the 46-entry manifest covers exactly the 46 non-manifest files.

---

### P1-1 — `null_mismatched_gauge` is the *same estimator* as `raw_procrustes_od` on 10/12 pairs, and silently satisfies a distinct prereg kill gate

**Evidence**
- `remote/arm2_2026_models_constellation_ot.py:415-418` — when `mismatched_gauge_mode == "raw_od"`, the "mismatched" method is recorded from **`w_od`**, the identical map used for `raw_procrustes_od`; only the `else` branch builds a genuinely different gauge.
- `remote/arm2_2026_models_constellation_ot.py:1426` (`m_mode, mis_mode, orb = "diag", "raw_od", "diag_orbit"`), `:1510` (qwen), `:1596`, `:1606` (all cross pairs) select `"raw_od"`. Only `:1515` (gemma) uses `"mismatched_diag_distort"`.
- Raw proof of identity: `arm2_nemotron_3p5_lightning_30b.json:803-915` — bf16 `null_mismatched_gauge` and `raw_procrustes_od` both `mean_cosine 0.384292 / r10 0.76`; nvfp4 both `0.359119 / 0.91`. `arm2_qwen35_27b.json:1509-1740` — bf16 both `0.393884 / 1.0`; nvfp4 both `0.460523 / 0.87`. `arm2_cross_model_constellation_xt08.json` — all 6 pairs identical (e.g. nemotron→gemma bf16 both `0.397933 / 0.89`).
- `STAGE1_VERDICT.json:341-352` (nemotron `nvfp4_p_vs_raw == nvfp4_p_vs_mismatched == 0.0025`), `:353-364` (qwen both `0.0`).
- `verify_brev_poly_sm120.py:904-912` counts `nvfp4_beats_raw` and `nvfp4_beats_mis` from the same numbers; `:929` enforces prereg `min_matched_beats_mismatched_regimes: 2` (`PREREG:73`). **No check that `mis_r10 != raw_r10`.**
- `STAGE1_REPORT.md:26-28` presents "beats `null_mismatched_gauge` on **3/3**" and "beats `raw_od` on **2/3**" as two independent results.

**Impact:** For nemotron and qwen (2 of the 3 Sub-Regime A regimes) the "matched beats mismatched gauge" kill gate is satisfied by *re-counting the raw-O(d) comparison*. The claimed 3/3 is not three independent gauge-mismatch controls; only gemma provides a genuine one. The same degeneracy affects all 6 cross-model pairs, where the `mismatched` column in `STAGE1_REPORT.md:34-39` is a duplicate of `raw_od`. Neither the report, the verdict, nor the 20 R5 controls nor `test_kg5_xt08_guards` (`test:505-577`) detects or discloses this.

**Fix:** gate `mis != raw` (or require `mismatched_gauge_mode != "raw_od"`) for any regime counted toward `min_matched_beats_mismatched_regimes`; add an R5 control that collapses the two methods; disclose the alias in the report.

---

### P1-2 — Headline derived ratios are consumed as trusted scalars, never re-derived, and have zero R5 tamper coverage

**Evidence**
- `verify_brev_poly_sm120.py:677-678` reads `bat["nvml_runs"][...]["gb_per_s"]` directly; `:705-706` read `energy_tok_per_j` / `nvml_avg_power_w` directly. `verify_nvml_stream:1085-1111` checks only `telemetry_complete`, poll/thr counts, mask, bounds, disclaimer — it never recomputes `total_tokens/energy_j_run`, `total_gb/wall_s`, or `energy_j_run/wall_s`, although all four operands are archived (`arm1_...json:61,85,86,87`).
- `verify_brev_poly_sm120.py:1050-1052` gates `energy_w2_reduction_pct >= 25` / `torus_w2_reduction_pct >= 25` as given; the operands `sinkhorn_w2` (`arm3_...json:70,127,80,137`) are never used to re-derive them. Rendered verbatim at `verify:1570`.
- `verify_brev_poly_sm120.py:730-731` gates `par_reduction_sylvester_over_bent4 >= 1.5` as given (operands `worst_par` 64.0/4.0 at `arm1_...json:351,358` unused); `:734-735` gates `exact_sign_test_p <= 0.01` as given (operand `bent4_beats_null_count`/`n_seeds` unused).
- `verify_brev_poly_sm120.py:1058` gates only `ot_t["non_identity_verified"] is True`; **`ot_t["frob_dev_from_id"]` is never numerically gated** (contrast `ot_e` at `:1059`), and Arm 3 `marginal_err` is never gated at all (contrast KG5 `verify:888`).
- `run_r5_negative_controls:1604-1747` — none of the 20 controls tampers with `gb_per_s`, `energy_tok_per_j`, `nvml_avg_power_w`, `energy_w2_reduction_pct`, `torus_w2_reduction_pct`, `par_reduction_sylvester_over_bent4`, `exact_sign_test_p`, or `ot_t.frob_dev_from_id`.

**Impact:** These are exactly the bolded headlines (`STAGE1_REPORT.md:13,15,45`). Inflating any of them would pass all seven kill gates, all 20 R5 controls, and the byte-exact verdict/report parity check, and would be rendered into the report. This contradicts the declared scope `in_script_offline_raw_receipt_rederivation` (`verify:1424`). *The archived values themselves are correct* — I re-derived all of them successfully (see table) — so this is a verification-depth gap, not data corruption.

**Fix:** re-derive each ratio from its archived operands with a tight tolerance; add `ot_t` dev + Arm 3 marginal gates; add R5 controls for each.

---

### P2-1 — Arm 3 OT-W2 headline rests on a diverged baseline with **undisclosed asymmetric clamps** and per-term adaptive ε
- `remote/arm3_so3_cayley_strang_xt09.py:485-486`: `v_bad_clamped = v_bad.clamp(-50, 50)` and `torus_bad … r_bad[:,0,0].clamp(-5, 5)` — applied **only to the baseline**. `:524-525` (`v_good`, `torus_good`) and `:447-448` (`v_ref`, `torus_ref`) are **unclamped**. With `final_max_ortho_err = 202995.19` (`arm3_...json:116`) the potential `V = c0(1−R00)+c2(1−R22)+…` (`arm3:271-273`) reaches O(10²–10³), so the ±50 clamp saturates essentially the whole baseline distribution. The 99.062% therefore measures distance from a clamp-defined two-point distribution, not symplectic order.
- `core:783-808` + `core:725-726`: the "debiased Sinkhorn divergence" calls `compute_sinkhorn_jvp_ot` three times with `relative_eps=True`, so each term gets its **own** `eps_eff = eps·max(median(C),1)`; the textbook S_ε requires one ε. Non-negativity is then forced by `max(...,0)`.
- `core:765-770`: the "exact envelope theorem" JVP `<P*, dC>` omits `(dε_eff/dC)·KL(P*‖abᵀ)`, so it is exact only when `median(C) ≤ 1`. Archived-only (`arm2:276`), not load-bearing.
- `verify:1071` copies `trotter_bch_slope` with no gate; `verify:1074` hardcodes `"euler_mh_applied": False` (correct per `arm3:467-475`, but not receipt-derived).
- **Mitigation:** `STAGE1_REPORT.md:44,57` *does* prominently disclose the un-orthonormalized Euler baseline, 87.76% drops, unapplied MH, and defers the orthonormalized Euler+MH control. The clamps and per-term ε are the undisclosed parts.

### P2-2 — The `p=2.33e-10` sign test is degenerate (the win is guaranteed by the null's selection filter)
`arm1:487-488` rejects any candidate with `max|W_g| < 8`. For any such g, `U_64·D_g·[c,c,c,c]` yields `worst_par ≥ (0.5·8)²/1 = 16`, while bent₄ gives exactly 4. Confirmed empirically: `arm1_...json:322` `worst_par_min = 16.0` vs `:358` `4.0`. So `P(X=32)=1` under the actual null, not `2⁻³²`; `arm1:499-500` nevertheless computes `Σ C(32,k)/2³²`. The substantive claim (bent₄ minimizes worst-case PAR) is independently true; the p-value adds no evidence and should not be presented as a hypothesis test (`STAGE1_REPORT.md:15`, gate `verify:734-735`).

### P2-3 — NVFP4 "exact 4.50 bpw" excludes the per-row FP32 global scale that `packed_bytes` includes
`core:454` docstring "exact 4.50 bpw!", `core:485` `"bpw": 4.50`, but `core:528` `packed_bytes = packed_u8.numel() + bscale_fp8.numel() + g_scale_f32.numel()*4` → true rate `4.5 + 32/k` (4.5078 at k=4096). Propagates to `effective_model_bpw: 4.5` (e.g. `arm2_gemma4_31b.json:1014`). Byte accounting is honest; the label is not. Ungated. (INT4's 4.25 at `core:386,441` is exact ✓.)

### P2-4 — Hardcoded prose in the "fully dynamic" renderer / honest notes
`verify:1290` claims "Compute EVERY disclosure string and percentage dynamically", yet:
- `verify:1366-1367` hardcodes "contain only a benign pynvml FutureWarning referencing remote container /opt/ paths". `remote_opt_path_present` (`verify:322`) and `benign_pynvml_futurewarning` (`verify:321`) are computed but **never gated or used**; an empty `.err` would still yield this sentence. (True on the actual data ✓.)
- `verify:1363` hardcodes "**dense-model** streams" (accurate here: 14 = qwen 7 + gemma 7, nemotron MoE = 0).
- `verify:1489` hardcodes "`80` verbatim vectors + `65,536` batched tiles (`4,194,304` ints)"; KG2 never checks `wht_u64_live_test_vectors` (`arm1_...json:266`) or any tile count.
- `verify:1563` hardcodes "`10,000` triples"; KG6 never checks `n_triples_total` (`arm3_...json:12`).
- `verify:1488` hardcodes `LDL=0/STL=0` — safe, since `verify:661-662` gates them.
- SASS "48 insns" includes the `BRA` self-trap at `0x250` and 10 padding `NOP`s (`0x260–0x2f0`) in `wht_u64_sm120.sass`; a raw disassembly-line count, not an executable-instruction count.

### P2-5 — `ncu` parsing robustness
- `verify:303-323` `_parse_ncu_err` uses a **substring/prefix allowlist**: any line containing the FutureWarning text, or *starting with* `import pynvml`, is whitelisted — e.g. `import pynvml; CUDA_ERROR …` would pass. Actual files are clean ✓.
- `verify:578` `metrics[mn] = …` is last-wins; `"Memory Throughput"` appears twice in `results/ncu/holo_wht_u64_batched.csv` (53.37 % and 851815986069.76 byte/s). No gated metric collides today.
- `verify:585,587,588` default DRAM%/theoretical/achieved occupancy to `"0"` with **no positivity gate**; `verify:589` hardcodes `regs <= 32` (not prereg-derived).
- No reconciliation between ncu `Duration` and the NVML/Thue-Morse median, nor between application-level 946.401 GB/s and ncu DRAM 851.8 GB/s (different denominators; both correct, unexplained in the report).

### P2-6 — Tolerance / coverage nits in KG1, KG2, KG7
- `verify:446,449` spend tolerance `1/32` USD ≈ **23.4 s** of billing at $4.80/h — loose for a "receipt reconciliation" (wall tolerance is ±2 s at `:438,440`).
- `BREV_SPEND_RECEIPT.json:10-12,22-23` (`vram_gib`, `compute_cap`, `gpu`, `hard_cap_usd`, `budget_compliant`) are never cross-checked against `gpu_summary.csv` / prereg.
- `verify:515,517` hardcodes `"release 13."`; no CUDA major is pinned in `PREREG`.
- `verify:677-678` gates **only** the u64 kernel's `gb_per_s`; the headlined bent4 946.928 and bent6 947.053 are ungated.
- `verify:685-690` requires only `ptxas_regs <= ncu_allocated_regs`, not the claimed 14/16 (pinned only in `test:274-384`).
- `verify:1103` power bound 700 W vs `gpu_summary.csv:2` `power.limit 600.00 W`; `verify:1132` hardcodes the 25-stream count (absent from prereg).
- `verify:813` `min(mn, 80.0)` mirrors the producer's clamp (`arm2` NLL eval); latent weakening if any arm ever exceeded 80 (max observed 26.37, so inert).
- KG5 (`verify:882-890`) gates only `null_shuffled_pairs`; the Haar `null_random_orth` (~0.04–0.16, chance ≈ 0.10 ✓) and the ridge/herded/variational baselines are bounds-checked only.

### P2-7 — Stale / incorrect comments and docstrings in remote sources
- `arm1:390` "two-pass involution peak **134,213,632**" — actual peak is 64×32767 = **2,097,088** (the code's own `adv_peak_int16_2pass` check).
- `arm3:12-14` claims "4,096 … 2,000 steps, tau in {0.02,0.05,0.10,0.20}" and a "One-sided Lie-Trotter" Langevin baseline; actual is `n_ot=256` (`:421`), `n_steps=600` (`:595`), `tau_lg=0.18` (`:414`), sweep τ∈{.01,.02,.04,.08} (`:338`), and **explicit Euler** (`:461`). Report/verdict use the correct values.
- `arm3:252-254` potential docstring omits the `1.5(1−R00)` term present at `:271-273`; `arm3:257-266` retains stream-of-consciousness derivation scratch ("Wait: … Let's derive exact sign cleanly").
- `core:711` titles the routine "Implicit-Function-Theorem JVP" while implementing the envelope theorem.
- `arm2:348` `d_proj = min(192, …)` vs the "top-256 PCA" comment elsewhere.

### P2-8 — `run_all_poly_sm120.sh` robustness
- `:9-12` the `${2:-…}` fallback can never override an explicit `$2`, and the `${HOME}/poly_sm120_work` branch would introduce a host path (not taken: `results/disk_before.txt:3` confirms `/opt/dlami/nvme`).
- `:88` ncu fallback ends in `|| true`; `:33-38` apt chain can silently install `cuda-*-12-8`. Both are caught offline by `NCU_EMPTY`/`NCU_ERR_UNEXPECTED` (`verify:567,315`) and `TOOL_VERSION_INVALID` (`verify:520`), so no fail-open reaches the verdict.

### P2-9 — "Sinkhorn-**JVP**" naming overstates what the alignment uses
`arm2:260-269` uses only the **primal** coupling: `y_bary = (n_fit·P) @ yq`, `y_blend = 0.90·yq + 0.10·y_bary`, then refits Procrustes. `jvp_envelope` is computed (`core:765-770`) and archived (`arm2:276`) but never enters `W`. The gates (`verify:884-888`) verify the plan is live and non-identity, not that any derivative is used. Headlined at `STAGE1_REPORT.md:17,25,45`.

### P2-10 — "CUDA 13.2" is the driver/toolchain version; the torch runtime is cu128
`results/nvidia_smi_q.txt:6` = 13.2 (driver), `results/cuda_tools.txt:1-3` = `/usr/local/cuda-13.2/bin/*`, `results/ptxas_version.txt:4` = release 13.2 V13.2.51 — but `results/env_versions.txt:1` = `torch= 2.11.0+cu128 cuda= 12.8`. `STAGE1_REPORT.md:7` reports only "CUDA 13.2". KG1 (`verify:526-530`) checks `env_versions.txt` for GPU name and `cc= (12, 0)` but never surfaces the runtime CUDA version.

### P2-11 — `--ncu-kernel` re-runs share `--out-dir` with the primary run
`run_all_poly_sm120.sh:70-92` invokes arm1 three more times with the same `--out-dir`. Verified safe: `arm1:966-991` returns early on `--ncu-kernel` **before** writing the JSON, so the archived `arm1_holoemit_u64_xt07.json` is from the normal 65,536-tile run, not the 1,048,576-tile profiling run. Noted as a latent fragility (an early-return refactor would silently swap the archived receipt).

---

## 3. Summary

The study is **empirically sound and unusually honest about its negative results**: all Arm 1 combinatorics, exactness, SASS/ncu evidence, Arm 2 bit-packing and NLL/PPL arithmetic, Arm 3 BCH slopes and W2 percentages, and the entire Brev lifecycle/spend reconciliation re-derive correctly from raw artifacts. The cross-model falsification (4/6 regressed, 0/6 won) is surfaced prominently rather than hidden, and the verifier's strict-JSON, `O_NOFOLLOW`, 64-bit throttle-mask, hygiene, and byte-exact verdict/report parity machinery is genuinely fail-closed and well tested (including `1<<64` and `-1` mask probes and exact `==`-threshold boundary tests).

It nonetheless fails the audit bar on two major issues: a **prereg kill gate satisfied by a degenerate/duplicated negative control** (P1‑1), and **headline derived ratios that are trusted rather than re-derived, with no tamper coverage** (P1‑2). The Arm 3 OT-W2 headline additionally depends on undisclosed asymmetric clamps applied to a numerically diverged baseline (P2‑1), and the bent₄ `p=2.33e-10` is a tautological statistic (P2‑2).

```
VERDICT: FAIL
COUNTS: P0=0 | P1=2 | P2=11
```
