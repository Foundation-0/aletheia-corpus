I've completed the adversarial audit. Here are my findings.

```text
VERDICT: REVISE
COUNTS: P0=0 | P1=4 | P2=4
```

## Findings

**P1-01 — Arm C "fused vs unfused" speedup compares different orthogonal operators**
- `File:Lines`: `modal_round5_h200.py:1490-1509` (+ `PREREGISTRATION.md:83-86`, `REPORT.md:17-18,115`)
- `Evidence`: The fused kernels compute `D^* ⊗ U_64 = H_4 ⊗ Had.16.3` and `D^* ⊗ Had.16.3`. The "unfused two-pass" baselines compute a *different* operator: `gsr64` (dense 64×64 Haar) for the `*_u64` pairs and `h16` (Walsh `Block-H16`) for the `*_had163` pairs. So `f32_dstar_u64`'s `3.1712x` and the other "speedups" are `structured-U_64 vs dense-Haar` / `Had.16.3 vs Walsh-H16`, not `fused vs unfused` of the same transform.
- `Impact`: The headline "fused Triton 3.17x / 1.39x" conflates *structure* (less arithmetic) with *fusion* (single-pass), overstating the fusion benefit. It is preregistered, so not a fidelity violation, but the framing is misleading for an optimization claim.
- `Remediation`: Either benchmark fused vs unfused of the *same* matrix, or relabel the result as "structured `U_64` vs dense `GSR-64`" and report a true fusion-only speedup separately.

**P1-02 — Report prose claim "-20.7% to -44.2% vs Id" is numerically inaccurate**
- `File:Lines`: `REPORT.md:15`
- `Evidence`: Using `d_star_u64` vs `id` from `results.json` (`arm_a.summary`), the per-(model,quant) reductions are: qwen3_14b `-12.45% / -14.86% / -23.8%`; gemma26 `-25.05% / -29.2% / -44.16%`; gemma31 `-20.67% / -22.8% / -34.2%`. The true range is **≈-12.5% to -44.2%**, not `-20.7% to -44.2%`. The `-20.7%` lower bound corresponds only to the Gemma models, silently dropping qwen3_14b's smaller (but still real) wins.
- `Impact`: The exec-summary headline mischaracterizes the effect size across all 3 models ("on every single model … cutting … -20.7% to -44.2%"). No kill gate depends on it, but it is an incorrect, unverified prose claim.
- `Remediation`: Correct the range (or state per-model ranges explicitly) and add it to the verifier's prose checks.

**P1-03 — `verify.py` prose parity is incomplete (many headline claims unenforced)**
- `File:Lines`: `verify.py:864-876`
- `Evidence`: Only 7 prose needles are checked (`$spend`, wall, teardown MiB, 4 geomeans). Unchecked prose claims include `27/27`, `9/9 S12 overshoot`, `189/189`, `171/189`, `174/189 = 92.1%`, `gap <= 0.000041`, `L2_gate +5.77 dB / +5.91 dB / +12.02 dB`, `-20.7%..-44.2%`, `-0.895..+0.928`, `0.021408`, `0.9758x`, `2,128.58 / 2,393.98 GB/s`, `1.9034x / 4.1781x tok/J`, `n=37..40`, `419-699 W`. Tables 0–6 are fully checked, but these prominent aggregates in §0/§1/§3 prose are not re-derived.
- `Impact`: A tampered/incorrect prose headline (see P1-02) would pass verification. This is exactly the class of "unchecked prose claim" the prereg §5 forbids.
- `Remediation`: Extend `verify_report_parity` to re-derive and assert every numeric prose claim (aggregate win counts, gaps, dB deltas, bandwidth/power/tok-J ranges).

**P1-04 — No cross-document parity with `INDEX.md` / `README.md`**
- `File:Lines`: `verify.py` (whole file — `INDEX.md`/`README.md` never opened)
- `Evidence`: The verifier checks `PREREGISTRATION.md`, `round5_modal_raw.json`, `results.json`, and `REPORT.md`, but never parses `experiments/INDEX.md` or `README.md`. Their Round-05 figures (`27/27`, `189/189`, `4/7 PROMOTE`, `3.17x`, `$0.2326`, `184.48 s`, `32.00 MiB`) are unverified.
- `Impact`: The ledger/README can drift from the verified artifacts with no automated detection.
- `Remediation`: Add a parity check that the Round-05 row/summary in both top-level docs match `results.json`.

**P2-01 — Prereg `d_star_u64_wrong_inv_r5` operator description is inverted vs code**
- `File:Lines`: `PREREGISTRATION.md:62` vs `modal_round5_h200.py:620-622`
- `Evidence`: Prereg says the bug-trap "applies `U_64` instead of `U_64^T` as inverse". The code does the opposite: correct reconstruction uses `u64_f32` (`U_64`), and `wrong_inv` uses `u64_t` (`U_64^T`) — i.e. it applies `U_64^T` instead of `U_64`. The code's version is the one that collapses (`0.68–0.76` L2) and is consistent with G1(c); the prereg's literal wording would reconstruct correctly and *not* collapse.
- `Impact`: Prereg–code operator mismatch; only the parenthetical direction is wrong, so G1(c) substance is intact.
- `Remediation`: Fix the prereg parenthetical to "applies `U_64^T` instead of `U_64` as inverse".

**P2-02 — NVML "physics" check is definitional, not a trapezoidal re-derivation**
- `File:Lines`: `verify.py:197-198`
- `Evidence`: `_check_nvml_record` checks `energy_joules ≈ nvml_avg_power_w * wall_s`. But the runner defines `nvml_avg_power_w = e_j / wall_s`, so this is a near-tautology (only rounding). The raw JSON does not store the per-sample `(t, power)` series, so the trapezoidal/boundary integration can't be independently re-derived.
- `Impact`: The energy integration is not actually verified from raw samples; a malformed integration would pass.
- `Remediation`: Either store the sample series (or its trapezoidal sum + boundary terms) in the raw JSON and verify them, or document that this check is only internal consistency.

**P2-03 — `throttle_mask_or = 4` (SW Power Cap) in 10/32 records is undisclosed; verifier is fail-open on throttle**
- `File:Lines`: `round5_modal_raw.json:17495,17550,17572,17811,17866,17888,18105,18127,18182,18204`; `verify.py:188`
- `Evidence`: 10 NVML records carry `throttle_mask_or: 4` (NVML `SW_POWER_CAP`, ~690–700 W FP32 fused runs). The report says "0 poll/thr fails" but never mentions the power-cap throttle. The verifier only requires `throttle_mask_or >= 0`, so any non-zero (including thermal-throttle bits) mask is accepted fail-open.
- `Impact`: No gated claim is inflated (the G7-gated `8192x14336 bf16_dstar_u64` record is ~625 W, mask 0), but the transparency/fail-closed posture is weaker than the prereg's "fail-closed" telemetry intent.
- `Remediation`: Disclose non-zero throttle masks in the report, and have the verifier flag non-zero masks (or fail on thermal-throttle bits specifically).

**P2-04 — Unfused bandwidth/byte accounting is not re-derived**
- `File:Lines`: `verify.py:463-469`
- `Evidence`: The verifier recomputes and checks `rw_bytes_fused` and `fused_gb_per_s`, but never checks `rw_bytes_unfused` or `unfused_gb_per_s` (both present in the raw JSON and used in the reported accounting).
- `Impact`: The unfused side of the HBM bandwidth accounting is trusted rather than re-derived.
- `Remediation`: Add `rw_bytes_unfused`/`unfused_gb_per_s` parity checks (and a negative control).

## Per-Area Verification Matrix

| Area | Verdict | Notes |
|---|---|---|
| Arm A | PASS | `D^* = Σ^{1/4}\|W\|^{-1/2}` math correct; `R`/`R^T` directions correct for non-involutive `Had.16.3`/`U_64`; FP64 σ/w + FP32 `allow_tf32=False` matmuls; `27/27` D*>S14 and `9/9` S12 overshoot verified true; `9/9` R5 wrong-inv collapse true; G1/G2 honest. Only issue: prereg `wrong_inv` wording inverted (P2-01). |
| Arm B | PASS | cal-frozen selector uses only `cal_rel_out_l2`; `cal_prompts`/`eval_prompts` disjoint (SHA-verified, BOS-stripped); `189/189`, `171/189`, `174/189 (92.1%)`, gap `≤ 0.000041`, `8/8` non-degenerate shuffled-null degrade, `21/21` uniform cell (`gemma4_26b int4_g64`, `n_distinct=1`), `9/9` oracle≤cal — all re-derived true. |
| Arm C | PARTIAL | Triton kernel math (`ieee`, H_4 butterfly `*0.5`, `Had.16.3^T` orientation, boundary masking, dtype casts) correct; parity `0.0/1.91e-6 ≤ 1e-5`, BF16 ortho `0.0`, Thue-Morse `ABBABAAB` moments `0/0`, `32/32` NVML — all true. Issues: unfused baseline is a different operator (P1-01), throttle `=4` undisclosed (P2-03), unfused BW unverified (P2-04). |
| `verify.py` | PARTIAL | Strict JSON (dup keys, `NaN/Inf`, `1e999`/`1e-999`, `-0.0`, `type(x) is int`, LF-only incl. lone `\r`), `require()` everywhere, non-tautological re-derivation of `results.json` and gates, 24 genuine negative controls — all strong. Gaps: incomplete prose parity (P1-03), no INDEX/README parity (P1-04), definitional NVML physics (P2-02), fail-open throttle (P2-03), unfused BW unverified (P2-04). |
| `test_round5.py` | PASS | Zero bare `assert`s (all `unittest` methods); thorough boundary/edge coverage incl. exact `35`/`1.9`/`50.01 W` NVML boundaries, G5/G6/G7 gate-flip logic, strict-JSON and CRLF edges, and table row/dup guards. |
| Cross-document parity | FAIL | `REPORT.md` tables 0–6 are fully consistent with `results.json`; but §0/§3 prose contains an inaccurate range (P1-02), and `INDEX.md`/`README.md` are not programmatically verified (P1-04). No secrets, credentials, or host paths leaked anywhere. |
