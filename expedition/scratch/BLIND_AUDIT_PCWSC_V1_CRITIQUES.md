# Blinded 2-Arch H4 Audit Critiques — `EXP-PC-WSC-V1`

- **Audit ID:** `AUDIT-COUNCIL-PCWSC-V1-DEC05`
- **Date (UTC):** `2026-12-06T06:14Z`
- **Snapshot:** `$HOME/.cache/aletheia-snaps/pcwsc_v1_audit/r1/` (`25` files, `chmod -R a-w`, `WRITABLE_IN_SNAP=0`, deleted post-verdict)
- **Clean-Prompt Discipline:** Zero model, vendor, reviewer-tier, CLI, or host-path tokens in either external prompt.
  - Panel A prompt (`PROMPT_VIBE.md`) SHA-256: `c461521a33f6b5f9a911bc548a8b3171d4ebf02ed2ea732a282f441ee305bf0a`
  - Panel B prompt (`PROMPT_HERMES.md`) SHA-256: `a9c662663ecb25cc7db17cbdb418691ea186815759a1a74a55e493e9ee8c00ff`

---

## Panel A — `vibe` (`mistral-large-4-0`, RO `--thinking low --read-only --timeout 360`)

- **Telemetry:** `rc=0`, `130.0s`, `10` assistant turns, `36` RO `read_file` tool effects across all `25/25` snapshot files (`0` non-read tools), raw log `645,713 B`, extracted text `5,895 B` (`sha256: 91afeab721c8`).
- **Raw Verdict:** `HOLD` (`P0: 0 | P1: 2 | P2: 3`)

```markdown
All 25 files read. Here is the audit report.

# Adversarial Audit — `EXP-PC-WSC-V1` (r1 snapshot)

## Findings

**P1 — Cross-artifact preregistration lock hash contradiction.**
- `ISSUE_PCWSC_V1.md:11` and `ISSUE_PCWSC_V1.md:44` record `prereg_pcwsc_v1.json` SHA-256 = `1a9650278a508cd1bf796e25a3eec109be966735f2eeabf3be43fc1045d94312`.
- `STAGE1_REPORT.md:7`, `PCWSC_V1_ENGINE_RECEIPT.md:6`, and `STAGE1_VERDICT.json` (`verdict.prereg_sha256` and `verdict.artifact_sha256s.prereg_pcwsc_v1.json`) all record `62445098269fa7625fc5493bf1abca6a0ee46817352afc027af4783d080c9d19`.
- The issue tracker disagrees with the machine-verified verdict on the lock hash of the preregistration. One of the two is wrong; the lock cannot be simultaneously both values. Must be reconciled before sign-off.

**P1 — Overclaimed Tier-2a memory constraint.**
- `PREREG_PCWSC_V1.md:12` (Execution Regime) preregisters Tier-2a as `<2.5 GiB RSS`.
- `artifacts/tier2a_smollm2_results.json` (`runtime_telemetry.peak_rss_mib = 4094.30078125`, ≈ 4.0 GiB) and `PCWSC_V1_ENGINE_RECEIPT.md:20` (`peak_rss=4094.3 MiB`) both report ~4.0 GiB, exceeding the preregistered 2.5 GiB bound. The executed run violated a stated execution constraint; the report presents it as compliant.

**P2 — ULP-pad branch in cert builder.** `pcwsc_compiler.py:656-668` (`build_layer_cert_dict`): if float eigendecomposition rounding makes `total_band_bound_sub < emp_drift_num * sub_den`, the last band bound is incremented to force soundness (gated by a 1e-4 tolerance and disclosed via `raw_band_sound_without_ulp_pad`). All 16 manifest records show `raw_band_sound_without_ulp_pad: true`, so the pad path was not exercised, but the code permits a bound not strictly derived from the spectral-band computation.

**P2 — KG-4 gate asymmetry between lab and verifier.** `pcwsc_lab.py:530-535` computes in-script `KG4_tier1_pass` with an OR (`A5 drift p < 0.01` OR `A5 snr p < 0.01`), while `pcwsc_verify.py:489` (`kg4_2b_pass`) requires AND of both A5 p-values plus A6. The authoritative verifier is the stricter one, so no gate bypass results, but the lab's self-reported gate is weaker than the preregistered `KG-4` text (`PREREG_PCWSC_V1.md:117`).

**P2 — Documentation imprecision.** `PCWSC_V1_ENGINE_RECEIPT.md` abbreviates artifact SHA-256s (e.g. `c5644fcf7ef8`, `8a519e3a4108`, `725becf091eb`) rather than full 64-hex values, so receipt-level hash parity cannot be checked without the verdict JSON. Also `c11/pcwsc_kernel.c:107` (`had163_rot_vec`) and `:141` (`gemv_feistel_2bit`) assume `k_cols % 16 == 0` / `% 4 == 0` with no runtime guard (safe only on the 960-col benchmark path).

## Verified clean areas (no findings)

- **Lean soundness (H4/KG-5):** `lean/PCWSCCompositionCert.lean` (all 2,396 lines), `lean/VerifyAxioms.lean` (218 `#print axioms`), `artifacts/smollm2_360m_cert.lean` (all 630 lines) contain no `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`opaque`/`noncomputable`/`set_option`; `lake-manifest.json` has `"packages": []`; `layerCertCheck_sound` (PCWSCCompositionCert.lean:2313) is a genuine proof, `slackNonVacuous` requires `0 < empDriftNum` (non-vacuous), and 5 R5 rejection theorems are proved. Emitted cert values match `smollm2_360m_manifest.json` field-for-field (spot-checked all 16 LayerCerts, e.g. `cert_L3_self_attn_v_proj_2bit` empDriftNum 7377149 / certBoundNum 170912036463).
- **KG-1 bit accounting:** all quantized arms use `compute_bit_budget(..., extra_bits=0)`; Tier 1 `9/4` and `13/4` bpw confirmed in `tier1_results.json`; Tier 2a `effective_bpw_mean = 12984320/6451200 = 2.0127` recomputed exactly from per-arm `total_bits`/`total_params`; Feistel init state is a deterministic function of row index (0 stored bits); scale bits = 16 FP16 counted.
- **Leakage:** Tier 1 uses sequentially drawn disjoint `X_cal`/`X_test` (`pcwsc_lab.py:97-99`); `P_null`, `W_white`, `G_benign`, ActGram gains all fit on cal only; Tier 2a `_verify_prompt_disjointness` (`pcwsc_real_model.py:247-255`) enforces 0 overlap, confirmed in `tier2a_smollm2_results.json` (`overlap_count: 0`); certs are built on held-out eval activations (measurement, not contamination).
- **R5 mutants:** all 16 in `test_pcwsc.py:113-330` mutate real state and assert exact error codes; no `f(x)==f(x)` tautologies found; strict JSON rejects dup keys/NaN/-0.0/CR; `_strict_json_eq` preserves bool-vs-int and -0.0 distinction; AST oracle check rejects float literals and `/`.
- **C11 parity:** Feistel constants, `row_init_state`, SWAR, BF16 `|0x43004300u`, and `HAD163_MASKS` match `pcwsc_oracle.py` and the Lean `had163Row` tables bit-for-bit (spot-verified row 9); no UB/overflow/OOB found.
- **Cross-artifact numeric parity:** all Tier 1/Tier 2a headline numbers in `STAGE1_VERDICT.json` match `tier1_results.json` / `tier2a_smollm2_results.json` exactly; honest 3-bit A5 boundary (p=0.4543/0.0669) and Tier-2a A5 raw-PPL edge (79.088 vs 79.530; 77.009 vs 78.684) are disclosed, not hidden.

## Summary

- **Overall recommendation: HOLD** (two P1 cross-artifact contradictions — prereg lock hash and RSS constraint — must be reconciled before sign-off; no P0 unsoundness found).
- **Counts: P0: 0 | P1: 2 | P2: 3**
- **Coverage:** all 25 files read in full — `ISSUE_PCWSC_V1.md`, `PREREG_PCWSC_V1.md`, `prereg_pcwsc_v1.json`, `interposition_turn0.json`, `STAGE1_REPORT.md`, `PCWSC_V1_ENGINE_RECEIPT.md`, `STAGE1_VERDICT.json`, `lean/{lean-toolchain, lakefile.toml, lake-manifest.json, VerifyAxioms.lean, PCWSCCompositionCert.lean (L1-2396, all 6 slices)}`, `artifacts/{smollm2_360m_cert.lean (L1-630), smollm2_360m_manifest.json, tier1_results.json, tier2a_smollm2_results.json}`, `c11/pcwsc_kernel.c`, `pcwsc_cli.py`, `pcwsc_oracle.py (L1-508)`, `pcwsc_cert_emitter.py`, `pcwsc_compiler.py (L1-829)`, `pcwsc_lab.py (L1-543)`, `pcwsc_real_model.py (L1-779)`, `pcwsc_verify.py (L1-853)`, `test_pcwsc.py (L1-428)`.
```

---

## Panel B — `hermes` (`deepseek/deepseek-v4.1-flash-1017`, `--read-only --timeout 720`)

- **Telemetry:** `rc=0`, `518.8s`, full read-only inspection across all `25/25` snapshot files + `sha256sum` / `jq` / `grep` checks, raw log `20,470 B`.
- **Raw Verdict:** `HOLD` (`P0: 3 | P1: 16 | P2: 8`)

```text
READ-ONLY ADVERSARIAL AUDIT — EXP-PC-WSC-V1

Method: every source/proof/artifact file was read without modification; all checks were static reads, sha256sum, grep, and jq queries. No code was executed and no file was created or changed. Lean/lake was not re-run because that would write .lake state; the live `leanchecker --fresh RC=0` claims below are therefore self-reported by the receipt, not independently reproduced.

====================================================================
P0 — CRITICAL / UNSOUND
====================================================================

P0-1  H1 "joint bit-budget dominance" is falsified on its own target-gain axis, yet H1 is reported VERIFIED.
  Preregistered claim requires A8 to strictly outperform A4 jointly on benign drift, target gain, and quant SNR/PPL:
    PREREG_PCWSC_V1.md:70 ; ISSUE_PCWSC_V1.md:22 ; STAGE1_REPORT.md:13.
  Artifact evidence, Tier 1, 2-bit (artifacts/tier1_results.json:1, .results.by_bitwidth.2bit):
    A4 target_gain_mean = 0.6204 ; A8 = 0.4058. All 12 per-seed diffs are negative
    (seed 101: 0.4302 vs 0.6159; seed 307: 0.3448 vs 0.6617; ...).
  Tier 1 3-bit: A4 = 0.6344 ; A8 = 0.5554.
  Tier 2a 2-bit (artifacts/tier2a_smollm2_results.json:1): A4 target_steering_gain_vs_a0 = 0.3337 ;
    A8 = 0.1757. (3-bit A4 = -0.0045, A8 = 0.1130, but H1 requires both 2-bit and 3-bit.)
  Verifier cause: pcwsc_verify.py:468-482 checks H1 using only drift p, SNR p, PPL, KL, MSE; there is
    no A8-vs-A4 target-gain test. pcwsc_lab.py:381-399 has no A8_vs_A4_target test.
  Report cause: STAGE1_REPORT.md:13,38-39 cites only drift/SNR p-values; STAGE1_REPORT.md:46-47
    compares A8 target gain to A6, never to A4 (0.3337). STAGE1_VERDICT.json:1 H1 =
    "VERIFIED_WITH_3BIT_NULL_BOUNDARY".
  This is a falsified headline claim reported as verified, not a documentation imprecision.

P0-2  KG-4 / matched-null A6 is falsified on the benign-drift metric H3 is about; the gate tests only A6's target gain.
  Preregistered KG-4: A8 must beat A5 (random rotation) and A6 (random mask) at p<0.01:
    PREREG_PCWSC_V1.md:122 ; ISSUE_PCWSC_V1.md:34.
  Tier 1 2-bit (artifacts/tier1_results.json:1):
    A6 benign_mse = 0.08253 vs A8 0.16394 (A6 ~2.0x lower); A6 quant SQNR = 7.897 vs A8 7.435;
    A6 benign SQNR = 10.882 vs A8 7.786. All 12 per-seed A6/A8 benign-MSE ratios are < 1
    (0.275–0.840). A8 wins only target gain (0.4058 vs 0.0552).
  Tier 1 3-bit: A6 benign_mse = 0.02302 vs A8 0.06400 (2.78x lower); A6 benign SQNR 16.487 vs 12.175.
  Tier 2a 2-bit (artifacts/tier2a_smollm2_results.json:1): A6 PPL 78.996 vs A8 79.530;
    A6 KL 0.033641 vs A8 0.033817; A6 layer MSE 389.106 vs A8 392.144. A8 wins target 0.1757 vs 0.0343.
  Verifier cause: pcwsc_verify.py:421-430 defines kg4_2b_pass=*** drift, A5 SNR, and A6 target
    gain only; A6 benign drift/SQNR are never tested.
  Report cause: STAGE1_REPORT.md:13,38 says "A8 beats A6 (p=0.000244)" without saying this is the
    target-gain endpoint only. STAGE1_VERDICT.json:1 KG-4 = true.
  A matched null that dominates the full braid on the primary benign metric falsifies the
    "matched-null dominance" claim.

P0-3  A5's random orthogonal rotation is an uncounted side channel; KG-1 "zero uncounted metadata bits" is false for A5.
  KG-1 claim: PREREG_PCWSC_V1.md:119 ; ISSUE_PCWSC_V1.md:31 ; STAGE1_REPORT.md:36
    ("matched zero-extra-bit effective_bpw").
  Code: pcwsc_lab.py:261 draws q_rand = random_block16_orthogonal(rng_arm); pcwsc_lab.py:264-266
    quantizes W_a3 @ q_rand.T and unrotates. q_rand is a dense 16x16 orthogonal matrix per layer.
  Accounting: pcwsc_compiler.py:134-155 compute_bit_budget counts only m*k*b + m*scale + extra;
    pcwsc_compiler.py:408 hard-codes extra_bits=0. q_rand is never serialized or counted.
  If A5's 2-bit codes are stored in the rotated frame, decoding requires q_rand (or a per-layer
    seed); if the artifact instead stores unrotated W_a5, it is float64, not 2 bits. Either way A5
    does not have the claimed zero-extra-bit budget. A8's Had.16.3 is a fixed public transform
    (0 stored bits); A5's random transform is not. This is metadata/bit smuggling in a compared arm.
  Caveat: A5 is a null arm and the omitted bits are small, but the absolute KG-1 "all arms" claim is
    false and the "matched equal bpw" statement is not established.

====================================================================
P1 — BLOCKING DEFECTS
====================================================================

P1-1  H3's real-model requirement against A7 fails: 1.12x / 1.04x < 1.5x, yet H3 = VERIFIED.
  PREREG_PCWSC_V1.md:78 requires >=1.5x on real SmolLM2-360M vs A4 and A7.
  artifacts/tier2a_smollm2_results.json:1 .di2_layer_drift_cut_vs_a7 = 1.1196 (2b), 1.0394 (3b).
  STAGE1_REPORT.md:15 prints "(1.12x / 1.04x vs A7)" and still marks H3 VERIFIED.
  pcwsc_verify.py:401-409 KG-2 tests only A4; H3 = VERIFIED follows kg2_pass.
  H3 as written is falsified on the A7 comparison; the report discloses the number but the verdict
  does not reflect it.

P1-2  H2's "RTN/Feistel" rescue fails against the Feistel control: 0.223 dB (2b) / 1.504 dB (3b) < 2.0 dB.
  PREREG_PCWSC_V1.md:74 requires >= +2.0 dB synthetic vs White + RTN/Feistel.
  pcwsc_lab.py:323 computes di1_rescue_vs_a4_feistel_db; artifacts/tier1_results.json:1
    .di1_rescue_vs_a4_feistel_db_mean = 0.22328 (2b), 1.50392 (3b).
  STAGE1_REPORT.md:14 reports +6.48 / +3.77 dB, which is A8 vs A4 (RTN), not vs A4_feistel.
  The Feistel half of the registered "RTN/Feistel" baseline is not disclosed and does not meet 2 dB.

P1-3  A7 is not the preregistered "unweighted ActGram-EF" control; it has no EF and no H-weighted scale,
  so the H3 "G_benign weighting" ablation is confounded.
  PREREG_PCWSC_V1.md:100 defines A7 as "Unweighted ActGram-EF + Feistel".
  pcwsc_lab.py:279 calls quantize_matrix_feistel_viterbi(..., h_mat=None, block_gains=None);
    pcwsc_real_model.py:573 does the same. A7 therefore differs from A8 by both the G_benign-weighted
    H/scale and the presence of EF, not by G_benign weighting alone.
  STAGE1_REPORT.md:15 attributes A8-vs-A7 cuts (6.88x / 5.59x T1; 1.12x / 1.04x T2a) to
    "G_benign-weighted ActGram-EF"; the control does not isolate that mechanism.

P1-4  The implemented block EF gain is not the gain proved by the Lean Schur theorem (sign/order mismatch).
  pcwsc_compiler.py:160-205 claims G_blk = U11^{-1} U12 with H^{-1} = U^T U; pcwsc_compiler.py:201
    computes solve_triangular(u11, u12, lower=False). pcwsc_compiler.py:373-380 applies it forward:
    w_cur[:, b0+16:] -= err_blk @ g_blk, with err_blk = w - alpha*q.
  Lean: PCWSCCompositionCert.lean:1829-1874, especially :1833, requires c*e2 = -(b*e1), i.e.
    e2 = -H22^{-1}H21 e1.
  Direct 2x2 algebra: for H = [[a,b],[b,c]], H^{-1}=U^T U gives U11^{-1}U12 = -b/c = -H22^{-1}H21.
    The code then gives e2 = -e1*g = +b e1/c, the opposite sign to the theorem's -b e1/c.
  No R5 mutant covers EF sign or order. The empirical A8-vs-A7 SQNR is actually lower at 2-bit
    (7.435 vs 8.062; tier1_results.json:1), consistent with an inverted feedback; the benign gain may
    come from the H-optimal scale instead. The Lean theorem is not instantiated by the code.

P1-5  The whitening operator in the code is not the preregistered formula, and Tier 1 and Tier 2a use
  different operators.
  PREREG_PCWSC_V1.md:66 writes W_base + P_null(M_g * dW) * W_white (right multiplication);
    PREREG_PCWSC_V1.md:31 describes a transported projector P_null^{(W)}.
  pcwsc_lab.py:248 uses w_a3 = w_white @ w_a2 (left multiplication of the whole matrix);
    pcwsc_lab.py:235 uses w_ref_white = w_white @ w_base.
  pcwsc_real_model.py:480 uses w_base + w_white @ ((mask_g*delta) @ p_null) (left multiplication of
    the edit only); pcwsc_real_model.py:589 certifies against base_weights, not a whitened base.
  Lean: PCWSCCompositionCert.lean:1301-1325 proves left-whitened edit invariance, matching Tier 2a,
    not Tier 1 and not the prereg formula.
  The "same 9 arms" across tiers is therefore false; the Tier 1 and Tier 2a A3/A4/A8 operators and the
    drift reference frames differ.

P1-6  A8's advertised rho* prune-vs-quantize stage is not implemented in either tier.
  PREREG_PCWSC_V1.md:67 ; ISSUE_PCWSC_V1.md:14 ; A8 row PREREG_PCWSC_V1.md:101 include Q^{rho*} /
    rho*.
  pcwsc_lab.py:8 only mentions "rho* crossover sweep" in the docstring; no exact_rho_star call exists
    in pcwsc_lab.py or pcwsc_real_model.py. pcwsc_oracle.py:263,440 only exercises rho* in Tier 0.
  A8 in both tiers is Feistel + ActGram-EF; the rho* label and the "full braid" claim overstate the
  implemented arm.

P1-7  KG-1 accounting is incomplete relative to its own definition.
  PREREG_PCWSC_V1.md:89 requires weight_bits + scale_bits + init_state_bits + mask_bits +
    cert_sidechannel_bits.
  pcwsc_compiler.py:134-155 compute_bit_budget has only payload + m*scale + extra; it has no
    init_state, mask, or cert-sidechannel term. pcwsc_compiler.py:408 sets extra=0 by construction.
  LayerCert (PCWSCCompositionCert.lean:2124-2139) has no cert-sidechannel field.
  The report's "0 extra bits" is an assertion, not an audit; A5's q_rand (P0-3) is the concrete
  counterexample.

P1-8  H3/DI-2 is evaluated far outside its preregistered N_cal >= 8K domain, without disclosure.
  PREREG_PCWSC_V1.md:39 makes DI-2 conditional on N_cal >= 8K + Gram anisotropy.
  Tier 1: pcwsc_lab.py:53 K_IN=64, :56 N_CAL=192 => N_cal = 3K, below the 8K = 512 guard.
  Tier 2a: pcwsc_real_model.py:81-98 has 16 calibration prompts; k_in is 960/2560
    (pcwsc_real_model.py:430-436), so even a few hundred token activations are << 7680 / 20480.
  STAGE1_REPORT.md:44 reports 16 cal prompts but never reports N_cal/K or the 8K boundary, while H3
    is marked VERIFIED. The claimed Wishart-conditioned mechanism is outside its stated domain.

P1-9  The H4 certificate tightness is in-sample: B_cert and E_emp are built from the same held-out
  test/eval matrix, so 100% hold and slack <= 3 are construction properties, not out-of-sample evidence.
  pcwsc_compiler.py:562-601 computes band eigenvalues and E_emp from x_benign_eval; :698-714 builds
    B_cert from the same band energies.
  pcwsc_lab.py:292 passes x_benign_eval=x_b_test. pcwsc_real_model.py:592 passes x_benign_eval=x_b_eval.
  STAGE1_REPORT.md:16,48 reports "100%" and "2.342x" without labeling the fit/eval set as identical.
  The bound is mathematically sound for that X_eval, but it is a posteriori/in-sample, not an
  independent tightness test.

P1-10 Tier 1 H4 coverage is not independently checked: only 2 of 24 certificates are serialized and
  re-verified by the exact-Q oracle.
  pcwsc_lab.py:463-468 stores only runs[0]["layer_cert"] for each bitwidth;
    pcwsc_lab.py:454-456 excludes layer_cert from per_seed.
  pcwsc_verify.py:386-388 re-verifies only t1["sample_layer_certs"] (2 certs). The other 22
    "cert_bound_holds" / slack values are lab booleans trusted by pcwsc_verify.py:436-439.
  STAGE1_REPORT.md:16 "24/24" is therefore 2/24 independently checked + 22/24 self-reported.

P1-11 KG-4 is evaluated only at 2-bit although the prereg has no bitwidth qualifier; the 3-bit A5 null
  is non-significant.
  PREREG_PCWSC_V1.md:122 ; ISSUE_PCWSC_V1.md:34.
  artifacts/tier1_results.json:1 3-bit A8_vs_A5_benign_drift perm p = 1861/4096 = 0.4543;
    A8_vs_A5_quant_snr p = 274/4096 = 0.0669.
  pcwsc_verify.py:421-430 computes kg4_3b_a5_ns but never requires it; kg4_pass=***
  STAGE1_REPORT.md:23 adds the qualifier "@ 2-bit" that is absent from the prereg. The overall label
  "WITH_3BIT_NULL_BOUNDARY" is an honest disclosure of the boundary but KG-4 true is not the
  preregistered gate.

P1-12 KG-6 external gates (3x isolated determinism, aletheia audit-check) are required by the verdict
  scope but are not part of the in-script gate or the overall verdict.
  pcwsc_verify.py:455-464 kg6_in_script_ok checks only hygiene + R5 counts.
  pcwsc_verify.py:518-523 overall VERIFIED depends on kg6_in_script_ok, not on the external gates.
  STAGE1_VERDICT.json:1 gate_verification_scope lists 3x_isolated_determinism and
    aletheia_audit_check as "external_cli_gates_required".
  STAGE1_REPORT.md:25 and PCWSC_V1_ENGINE_RECEIPT.md:33-34 assert those passed, but the verifier
  itself never verifies them. Live Lean/determinism is self-reported only.

P1-13  Preregistration lock hash is contradictory across artifacts.
  PREREG_PCWSC_V1.md:6 and :42 cite 1a9650278a508cd1bf796e25a3eec109be966735f2eeabf3be43fc1045d94312.
  ISSUE_PCWSC_V1.md:6 and :42 cite the same 1a9650... value.
  Actual sha256(prereg_pcwsc_v1.json) = 62445098269fa7625fc5493bf1abca6a0ee46817352afc027af4783d080c9d19.
  STAGE1_REPORT.md:6, PCWSC_V1_ENGINE_RECEIPT.md:5, and STAGE1_VERDICT.json:1 use 624450...
  The md lock cannot be verified against the file; either the md hash is stale or the JSON changed
  after the md was locked. This is a preregistration integrity defect, not a typo-level P2.

P1-14  Tier 2a RSS violates the preregistered < 2.5 GiB constraint.
  PREREG_PCWSC_V1.md:10 requires < 2.5 GiB RSS.
  PCWSC_V1_ENGINE_RECEIPT.md:24 reports peak_rss=4094.3 MiB;
    artifacts/tier2a_smollm2_results.json:1 runtime_telemetry.peak_rss_mib = 4094.30078125 MiB
    (~4.0 GiB). The run is outside the stated memory envelope; the receipt reports the number but
    does not flag the violation.

P1-15  The verifier does not independently cross-check the certificate telemetry against the arm
  telemetry it is supposed to certify.
  pcwsc_verify.py:374-384 re-verifies each manifest LayerCert in isolation (good), but never compares
    manifest cert.emp_drift_f to tier2a .arms.A8.per_layer_benign_mse, nor cert.cert_bound_f to the
    Tier 2a arm aggregates.
  pcwsc_verify.py:397 kg1_pass trusts t1["all_budgets_within_nominal"] and
    t2["all_budgets_within_nominal"] booleans; :436-439 trusts cert_all_hold/medians.
  The actual values happen to match (e.g. layer 3 2-bit: 7.377148457 in both), but the verifier's
  claim to "independently re-derive ALL kill gates" (pcwsc_verify.py:5-7) is not met for the cert
  linkage.

P1-16  The Lean certificate proves a record predicate, not the scientific drift bound on the model.
  PCWSCCompositionCert.lean:2183-2188 defines pcwsc_layer_cert_valid as bitBudget / bf16 / bands /
    drift / slack predicates over integer fields. PCWSCCompositionCert.lean:2190-2212 projects those
    fields. The emitted cert (artifacts/smollm2_360m_cert.lean:106-111,217-218) is the same predicate.
  No theorem connects BandCert fields / empDriftNum to W, X_eval, Delta, or Eps_Q; the link is the
    Python builder pcwsc_compiler.py:539-746. STAGE1_REPORT.md:32 discloses "on serialized LayerCert
    records", which is honest, but STAGE1_REPORT.md:16 and the H4 definition PREREG_PCWSC_V1.md:82
    claim the cert "proves an exact rational upper bound on post-compilation benign drift". The
    machine-checked part is record arithmetic; the measurement/link is trusted Python.

====================================================================
P2 — MINOR / HARDENING
====================================================================

P2-1  strict_json_loads_exact is weaker than its docstring/claim: pcwsc_oracle.py:79-97 supplies
  object_pairs_hook and parse_constant but no parse_float, so JSON "1e999" is accepted as inf and
  "-0.0" is accepted. pcwsc_cert_emitter.py:268 uses this loader on the manifest. The file loader
  pcwsc_verify.py:110-127 does use _parse_float_strict (good), so artifacts are protected; the
  emitter path is not. The cert fields are int-typed, which limits impact.

P2-2  pcwsc_verify.py:64-68 forbidden Lean tokens omit Classical, propext, Quot.sound, funext,
  partial, decide. The live #print axioms check (pcwsc_verify.py:246-250) would catch axioms, but the
  static gate alone would not. Add them for defense in depth.

P2-3  Feistel "bijection" is not proved for all 32-bit states: pcwsc_kernel.c:166-179 tests 65,536
  16-bit states + 4 sentinels; pcwsc_oracle.py:378-379 tests 6 states; PCWSCCompositionCert.lean:
  2042-2047 proves 4 states. The odd-multiplier/xor-fold construction is plausibly bijective, but the
  artifact does not prove the full domain. Add a full-domain argument or state the tested domain.

P2-4  C11 kernel assumes K is a multiple of 16 (pcwsc_kernel.c:88-100) and of 4 (:127, :133); a
  non-multiple K would write/read out of bounds or silently truncate. The only call uses 960, so it is
  latent, but the function contracts are undocumented.

P2-5  R5 accounting is partly tautological: test_pcwsc.py:324-329 sets r5_mutants_total = len(killed),
  and pcwsc_verify.py:462-463 requires killed == total; a suite killing only 12 would still satisfy
  the equality (min_r5=12). The 16/16 claim rests on the unittest assertion test_pcwsc.py:420-424, not
  on the verifier. Also M03 is labeled gate "KG-5" (test_pcwsc.py:143-147) while its comment says
  KG-1/BF16.

P2-6  "16 compiled SmolLM2-360M layers" (STAGE1_REPORT.md:31; PCWSC_V1_ENGINE_RECEIPT.md:11) is
  16 certificates = 8 layers x 2 bitwidths. Later text (STAGE1_REPORT.md:43,48) clarifies, but the
  headline wording overstates the layer count.

P2-7  Interposition track IDs disagree: PREREG_PCWSC_V1.md:48 says optimization repos/tracks
  Track S20b/S30/S77/S97/S175d, while interposition_turn0.json:64 says
  Track S20b/S73/S86/S163. The turn-0 artifact is cited as verbatim in PREREG_PCWSC_V1.md:47.

P2-8  pcwsc_cert_emitter.py:266-326 verifies each LayerCert but does not cross-check the manifest
  record fields emp_drift_f / cert_bound_f / slack_ratio / bound_holds against the LayerCert numbers.
  A malformed manifest could carry inconsistent record fields and still emit a Lean cert from the
  valid LayerCert. The actual manifest is consistent; this is a hardening gap.

====================================================================
SUMMARY
====================================================================

Overall recommendation: HOLD

Exact counts: P0: 3 | P1: 16 | P2: 8

Why HOLD: the headline H1 "joint dominance" claim is contradicted by the artifact's own target-gain
numbers (A8 loses to A4 at both tiers and both widths at 2-bit), the A6 matched null dominates A8 on
the primary benign-drift metric that H3 claims, and the KG-4 gate is evaluated only on the endpoint
that favors A8. In addition, the H3 real A7 comparison (1.12x) and H2 Feistel control (0.22 dB) miss
their preregistered thresholds, the certificate is in-sample and only a record predicate in Lean, and
the prereg lock hash and RSS envelope are contradicted by the shipped artifacts. These are not
sign-off-level defects.

Coverage check — files/slices read:
  Specs/metadata: ISSUE_PCWSC_V1.md L1-46; PREREG_PCWSC_V1.md L1-144; prereg_pcwsc_v1.json L1-289;
    interposition_turn0.json L1-268; STAGE1_REPORT.md L1-53; PCWSC_V1_ENGINE_RECEIPT.md L1-34;
    STAGE1_VERDICT.json:1 (full core/gates/R5/hashes via jq; single-line file).
  Lean: lean-toolchain L1; lakefile.toml L1-9; lake-manifest.json L1-6; VerifyAxioms.lean L1-218;
    PCWSCCompositionCert.lean L1-450, L451-900, L901-1350, L1351-1800, L1801-2110, L2111-2396
    (all 2396); artifacts/smollm2_360m_cert.lean L1-330, L331-630 (all 630).
  C11/Python/tests: c11/pcwsc_kernel.c L1-302; pcwsc_cli.py L1-67; pcwsc_oracle.py L1-508;
    pcwsc_cert_emitter.py L1-436; pcwsc_compiler.py L1-450, L451-829 (all 829); pcwsc_lab.py L1-450,
    L451-543 (all 543); pcwsc_real_model.py L1-400, L401-779 (all 779); pcwsc_verify.py L1-450,
    L451-853 (all 853); test_pcwsc.py L1-428.
  Single-line artifacts (no line slices possible): artifacts/tier1_results.json,
    artifacts/tier2a_smollm2_results.json, artifacts/smollm2_360m_manifest.json — parsed with jq over
    all certs, all arms, both bitwidths, all per-seed rows, gates, medians, and telemetry.
  Read-only verification performed: sha256sum of every file; payload-hash checks where canonical
    formatting permitted; grep for forbidden Lean tokens; cross-checks of cert band sums, emp_drift,
    per-layer MSE, target gains, A6/A5/A4 comparisons, and prereg/receipt/report hashes.
  Not independently reproduced: live Lean compile / leanchecker / 3x -I / aletheia audit-check;
    these are self-reported by PCWSC_V1_ENGINE_RECEIPT.md and would require state-mutating execution.

session_id: local-58e8058a1ca04a442aa110798fd21f26eb893879d9a5c9facee875332700a0ee
```
