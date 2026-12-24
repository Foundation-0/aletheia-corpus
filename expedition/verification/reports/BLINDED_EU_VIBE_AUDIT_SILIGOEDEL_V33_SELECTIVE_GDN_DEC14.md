All 20 files read and cross-checked. Here is the audit report.

---

# Audit Report — SiliGoedel-V3.3 Selective-GDN + Spherical Rescue Bundle

**VERDICT: PASS_WITH_MINORS**

**BLOCKERS:** None

**MINORS:**
- `receipts/honex24b_tubeguard_config.json:11` vs `honex_24b_ctrl.py:39` — shipped config declares `p_star_q16 = 3277` (and `verify_all.py` enforces 3277), but the runtime controller constant `P05_Q16 = 3276` is what the telemetry receipts actually record (`p_star_q16: 3276`, `target_rate 0.049988`). Both round to the 5% budget and the rational budget theorem holds either way, but the config constant and code constant disagree by 1 LSB.
- `receipts/cold_reload_receipt.json` records driver `580.196.11` for export/cold-reload phases vs `595.112.13` in the study receipt — consistent with separate job runs, but the docs do not explicitly note the driver difference between phases.

**NOTES:**
1. **Statistical integrity (Axis 1):** All 9 Pass@1 counts (29/27/23/21/20/19/19/21/18), all 11 exact McNemar p-values and Holm-Bonferroni adjustments, Wilson CIs, compression ratios (1.8481x / 8.65776 bpw / 2.8764x), SQNR 22.2619 dB, and gate verdicts (Gate 1 FAIL, Gate 2 FAIL, Gate 3 PASS via Arm D 27/80 = 93.1%) are strictly consistent across `STUDY.md`, `hf_release_meta/README.md`, and `FINAL_EXPERIMENT_RECEIPT.json`. Failed hypotheses are reported candidly (Gate 2 missed +3-over-both by one theorem; spherical vectors explicitly excluded from the release).
2. **Causality/leakage/nulls (Axis 2):** `zero_peeking_verified=true` on all 9 arms, `dev_test_cal_overlap=[0,0,0]`, exact 327,936 B (320.25 KiB) zero-BF16 int8 spherical payload vs matched-norm Haar-orthogonal null (`max_abs_cosine_to_rescue = 0.000314`), Hone-X 24B is strictly causal with an exact `Fraction` budget ceiling, and zero bare `assert`s are enforced by AST scan (and adversarially tested by mutation M20).
3. **Cold reload & publish (Axis 3):** `export_and_publish_v33_gdn_h200.py` requires `torch.cuda.memory_allocated()==0`, spawns `python3 -I -B` cold verifier, aborts before any Hub write on failure; cold receipt confirms 208/208 BF16 hash parity, WT2 `|diff|=0.0 <= 0.01`, exact 15/26 Lean Batch-3 set match with 0 axioms; publish receipt confirms `private=False`, `config_parsed=True`, 8/8 shard LFS SHA-256 exact, 26/26 files.
4. **Verifier/CI (Axis 4):** `verify_all.py` recomputes everything in exact rational arithmetic with no vacuous checks; `test_mutations.py` runs 20 re-sealed adversarial mutations (all must be killed); CI runs 3 isolated interpreter modes with output parity, `sha256sum -c`, pinned actions, `contents: read`, and a clean-tree check.
5. **Release hygiene (Axis 5):** Apache-2.0 attribution and upstream provenance notice present; mandatory 10 Hz NVML uncontrolled-cloud and Landauer-floor disclaimers appear in STUDY.md, README, and receipts and are machine-enforced by `check_nvml_disclaimer`; hygiene regexes scan for host paths, secret patterns, and internal tracking IDs — none found in any file read.
