I've completed a full read-only audit across the preregistration, report, verifier, test suite, runner, support kernels, and both JSON artifacts. Here are my findings.

## Findings

### P1-1 — G3 FP32 parity threshold silently drifted from `<= 1e-5` to `<= 2e-2`
- `PREREGISTRATION.md:81` locks G3 as `max_abs_err <= 2e-2 BF16 / <= 1e-5 FP32`.
- `infra/modal_round4_h200.py:2112`, `verify.py:493`, and `test_round4.py:283` all enforce `triton_vs_dense_f32_max_abs <= 2e-2` — i.e., the BF16 bound is reused for the FP32 clause.
- `results.json:44` records `0.015526`, which passes `2e-2` but violates `1e-5` by ~1500x. `REPORT.md:74` discloses the value but attributes G3 falsification **only** to the speedup (`REPORT.md:25`), never flagging the FP32-parity sub-clause.
- **Impact:** the verifier/test-suite would accept a bundle with `f32=1.5e-2` and (if speedup passed) mark G3 `PROMOTE` — a preregistered clause is neither enforced nor honestly logged as falsified.
- **Remediation:** change all three sites to `<= 1e-5` and add a REPORT ledger note that FP32 parity (`0.015526`) independently falsifies that sub-clause.

### P1-2 — Arm B z-score & Q_16 symmetry fields are trusted scalars, never re-derived
- `results.json:13834-13995` (and identical `modal_raw.json`) store **only** per-model summaries for Arm B; the `32,768` per-block error vectors are not persisted.
- `verify.py:311-346` (`verify_arm_b`) re-derives `abs_sqnr_diff_db` and the gains from stored SQNR scalars, but never touches `paired_z_bw16_vs_rm14` (`results.json:13913,13992`), `max_block_rel_err_diff`, `mean_block_rel_err_diff`, or `broken_block_fraction_1e6`.
- `verify.py:500-516` (`rederive_kill_gates` G4/G5) consumes these four fields directly as ground truth.
- **Impact:** the core quantitative evidence for G4 (`z=10.13/14.20σ`) and G5 (`0.00%` vs `66.86%/67.45%` broken blocks) is a self-reported scalar with no raw re-derivation path — the verifier cannot detect a tampered/fabricated z-score or broken-block fraction.
- **Remediation:** persist per-block `rel_err` vectors (or at minimum their per-block delta distribution) and re-derive `paired_z`, `mean/max rel_err diff`, and `broken_block_fraction` from them in `verify_arm_b`.

### P1-3 — `verify.py` checks REPORT tables but skips REPORT prose claims
- `verify.py:556-658` (`verify_report_parity`) parses only the 7 markdown tables plus disclaimer/SHA/spend needles. Dozens of prose numbers (`-35.6%..-36.4%`, `19.9–21.0 dB`, `-59.6%`, `+1.20/+1.28 dB`, `37.473x`, etc.) are never cross-checked.
- This is the direct enabler of P2-1 below.
- **Remediation:** extend `verify_report_parity` to re-derive (or at least regex-assert) the headline prose percentages/ratios against `data`.

### P2-1 — REPORT prose NVFP4_g16 dilution range is numerically wrong
- `REPORT.md:23` claims dilution `-0.047..-0.093 dB`; `REPORT.md:38` claims `-0.044 to -0.093 dB`.
- The actual table shows `gemma4_26b_a4b` `block_h16` at `-0.1080 dB` (`20.4101` vs identity `20.5181`, `REPORT.md:44,46`) and `had163` at `-0.1070 dB` (`REPORT.md:48`), both outside the stated range. True range is ≈ `-0.042..-0.108 dB`.
- **Impact:** prose understates the effect; conclusion (G1 FALSIFIED) is unaffected, but the claim is factually wrong and would pass `verify.py` untouched (see P1-3).
- **Remediation:** correct both ranges to include the `block_h16`/`had163` outliers.

### P2-2 — `post_teardown_alloc_bytes` (700.6 MiB) vs `final_gpu_alloc_bytes` (32 MiB) unverified/unreported
- `results.json:17855` records `post_teardown_alloc_bytes: 734659072`; `results.json:27` records `final_gpu_alloc_bytes: 33554944`.
- `verify.py` never references `post_teardown_alloc_bytes`, and `REPORT.md:17` only cites the 32 MiB value.
- **Impact:** a ~700 MiB residual after the Arm D teardown is never explained or checked; likely an intermediate cuBLAS/workspace artifact rather than a leak, but it's an unexamined hygiene gap.
- **Remediation:** document why the two differ, or add a `verify_arm_d` check asserting `post_teardown_alloc_bytes` is bounded/explained.

### P2-3 — Arm C token-count & cal/test disjointness only weakly verified
- `verify.py:351-359` checks `cal_prompt_count==16`, `test_prompt_count==8`, 64-hex SHA format, and that the two SHA-256s differ. It does **not** check `n_cal_tokens==2048`/`n_test_tokens==1024` (`results.json:14012-14013`) nor actual content disjointness (two non-identical prompt sets can still overlap).
- **Impact:** the preregistered `2,048/1,024` content-token clauses and strict-disjointness claim are not fail-closed.
- **Remediation:** assert the stored token counts and verify disjointness structurally (e.g., hash a sorted canonical cal/test token-ID union vs per-set).

### P2-4 — Inconsistent "Effective GB/s" definition between Arm A kernels and Arm D dequant
- Arm A kernels count `rw_bytes = M*K*4` (read+write, `infra/modal_round4_h200.py:1410`), while Arm D dequant counts output-only `*2` bytes/elem (`infra/modal_round4_h200.py:1575`), yet both are reported as "Effective GB/s".
- **Impact:** the two throughput metrics are not directly comparable; cosmetic but misleading.
- **Remediation:** label Arm D as "output GB/s" or unify the byte accounting.

---

## Verification Matrix

| Area | Result | Notes |
|---|---|---|
| **Parity** (`modal_raw.json` vs `results.json`) | PASS (identical) | Header/arm_b/arm_d/kill_gates byte-identical in all sampled ranges; `results.json` is effectively the raw dump. |
| **Strict JSON** (`parse_results_bytes`) | PASS | LF-only, dup-key rejection, `NaN`/`Infinity`/`1e999`/`1e-999` rejection, `type(x) is int`, zero bare asserts; `-0.0`/`1e-400` denormal edges unhandled (minor). |
| **`verify.py` re-derivation** | PARTIAL | Arm A per-matrix means/geomean/GB-s/ratios re-derived; Arm C means re-derived; Arm B z-score/rel-err/broken-fraction **not** re-derived (P1-2); BF16-ortho and Arm D cache-delta scalars are check-only. |
| **`test_round4.py` R5 suite** | PASS (well above 15) | Genuine field mutations hit exact error codes; G1..G7 boundary flips exercised; REPORT table tampering covered; **but** G3 FP32 boundary enshrines the wrong `2e-2` threshold (P1-1). |
| **Arm A math/kernels** | PASS | `H_4`, `Had.16.3` masks, `U_64=(1/2)H_4⊗(1/4)Had.16.3`, `U_64^T` inverse, wrong-inverse trap, GSR-64 QR, NVFP4/INT4 quantizers, Triton Kronecker butterfly all correct. |
| **Arm B math** | PASS | `D_16` CVP flip, 32-coset `RM(1,4)` search, membership verifier, `vol^{1/16}` normalization, paired-z computation all correct; raw blocks just aren't persisted (P1-2). |
| **Arm C math** | PASS | `Σ^{1/2}`/`Σ^{1/4}`/diag whitening with exact inverse, disjoint prompt hashes, BOS contract, R5 wrong-inv all correct. |
| **Arm D** | PASS | `8/8` audits (`8`-expert row-0 + `128`-expert `torch.equal`), `6/6` live R5 faults genuinely trigger real codes, K=1152 Triton path correct, 24L fresh-cache accounting consistent. |
| **Report scope** | PARTIAL | 7 tables verified; prose claims unverified (P1-3) and contain at least one wrong numeric range (P2-1). |

```
COUNTS: P0=0 | P1=3 | P2=4
VERDICT: REVISE
```
