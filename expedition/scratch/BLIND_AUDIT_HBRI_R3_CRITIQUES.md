# Blinded External Panel Verbatim Critiques — HBRI Stage-1 R3 Audit (`council-hbri-r3`)

- **Date (UTC):** `2026-12-05T16:43Z`
- **Directive:** `council-hbri-r3` (`#6761`, `SOP-11`, `SOP-17`, `H4` STRICT ZERO-CLAUDE, `$0.00`)
- **Snapshot:** `$HOME/.cache/aletheia-snaps/hbri_r3_audit/snap/` (`chmod -R a-w` read-only, `PYTHONDONTWRITEBYTECODE=1`, deleted + `rmdir`'d post-verdict -> `SNAP_GONE=1`)

---

## Panel A — `hermes` (`deepseek/deepseek-v4.1-flash-1017`)
- **Invocation:** `ext_worker_run.py --cli hermes --read-only --model deepseek/deepseek-v4.1-flash-1017 --timeout 600` (`route=PASS`, `h4=PASS`)
- **Telemetry:** `rc=0`, `elapsed=517.1s`, `log=51,680 B`
- **Raw Verdict:** **`REVISE_STAGE1`** (`P0: 0 | P1: 2 | P2: 9`) *(Note: `$HOME/` redacted from raw scratch cwd string on line 1 for host hygiene.)*

````text
AUDIT COMPLETE — independent read-only adversarial audit of `snap/` (no files written; all probes run from `$HOME/.hermes/cache/scratch`, `python3 -I -B`; snapshot hashes unchanged, no `__pycache__` created).

VERDICT: REVISE_STAGE1  P0: 0 | P1: 2 | P2: 9

The exact-Q core is sound: 5/5 bit-exact runs, 9/9 unit tests, no oracle, no `s_pk=1` fallback, no float/`/`/`**`/`assert` in the audited module, all 51 PREREG thresholds and 12 anchors wired, 24/24 R5 controls fire on real code paths, and every headline fraction in the report reproduces exactly. The two P1s are evidence-chain defects (a bypassable purity gate and a mislabeled T3 metric), not numeric errors.


FINDINGS

P1-1  AST purity gate is bypassable by ordinary stdlib calls; the "floats=0 / forbidden_calls=0" attestation cannot detect float generation
  File: platos_key_probe/verify_platos_key_generator.py L3612-3688 (denylist at L3620-3636, attribute handling L3654-3668, import handling L3669-3675, f-string specs L3643-3647).
  Mechanism: the auditor is a name/attribute denylist, not a dataflow or type check. It bans `float`, `math.sqrt/pow`, `Fraction.from_float`, `operator.truediv`, dunder `__float__`, float literals and `/`/`**`, but not other stdlib producers of floats. Live repro (all accepted, counts all zero):
      import time; x = time.time()                        -> accepted, {'asserts':0,'floats':0,'divs':0,'pows':0,'forbidden_calls':0}
      import random; x = random.Random(7).random()        -> accepted (same zeros)
      import random; x = random.Random(7).uniform(0, 1)   -> accepted
      import math; x = math.nextafter(1, 2)               -> accepted
      import math; x = math.ulp(1)                        -> accepted
      import importlib; importlib.import_module('time').time() -> accepted
      x = '{:.3f}'.format(1)                              -> accepted
      x = '%f' % 1                                        -> accepted
  (Control: `sum([1], 0.0)` is correctly rejected with ERR_AST_IMPURE, i.e. only the denylist path works.)
  Impact: does not falsify any number in this snapshot (manual scan confirms the module contains none of `time`, `.random(`, `.uniform(`, `nextafter`, `.format(`, `%`-formatting; every numeric value is `Fraction`/`int`). But the report (L10, L109) and R5 close "AST attribute/indirection gaps" and hinge the "floats=0" claim on this function; as written the regression lock would pass a future edit that produced floats via `random` or `math.nextafter`. Note `parse_strict_json` (L270-290) rejects floats, so such a float would only be caught on the *next* `--check` re-read, not in the run that produced it.
  Remediation: add `random, uniform, gauss, normalvariate, expovariate, betavariate, triangular, nextafter, ulp, isnan/isinf-free producers, format, fromhex` to the attribute denylist; add `time, datetime, importlib, operator, builtins, ctypes, statistics, decimal, numpy, scipy, torch` to forbidden imports; and add a post-hoc recursive type check on the generated verdict (reject any `float`) so purity is enforced on data, not only on syntax.

P1-2  T3 "CSR 1-hop" recall arm never traverses the CSR; the headline 8/8 (and 0/8 for baselines) is a direct-key recall, not a graph retrieval
  File: verify_platos_key_generator.py L2785-2810 (arm 1), key names L2982-2986, graph R0 definition L2539-2548.
  Mechanism: arm 1 uses `g_vec = gamma_test_24[:, idx]` (the *org's own* V24 column, L2789) and expects `orig_test_targets[idx]` (L2786). The graph's R0 maps `org_i -> city 16+perm_org_to_city[i]`, whose V24 column is `8+perm`, with target in band 24..31. Live probe of the exact graph tables:
      org_0: R0 target node 19 (city_3) -> true v24_col 11;  arm-1 uses v24_col 0
      org_1: R0 target node 22 (city_6) -> true v24_col 14;  arm-1 uses v24_col 1   (... all 8 differ)
      arm-1 expectations  cols 0..7  : [19,16,21,18,23,20,17,22]   (band 16..23)
      true CSR 1-hop      cols 8..15 : [27,24,29,26,31,28,25,30]   (band 24..31)   equal? False
  Consequence: `naive_csr_1hop_acc_q`, `cca_clean_1hop_acc_q`, `vecmap_dewhitened_clean_1hop_acc_q`, `hbri_csr_1hop_acc_q` (L2982-2986) measure an alignment transfer on the donor's own key, with zero CSR involvement. They are quoted in REPORT L31/L109 and CARDS L250 as CSR-bridge evidence. (The 2-hop arm L2812-2850 does use SpMM, the dark arm L2888-2894 is equivalent to the R2 self-loop, and the edit arm L2916-2970 does route through R0/R2/composed edges — so the bridge itself is genuinely exercised elsewhere; only this metric's attribution is wrong.)
  Remediation: either compute the arm-1 expectation through the graph (`v24_col = 8 + (traverse_1hop(org_i, 0)[0] - 16)` and expect `orig_test_targets[v24_col]`), or rename the metric family to `direct_entity_recall_*` and drop the "CSR 1-hop" wording from REPORT/CARDS.

P2-1  REPORT L31 says "zero padding" for T2, contradicting the fix and the code
  File: PORTAL_PLATOS_KEY_REPORT.md L31 ("d_A in {6,8,10} -> d_B = 8, zero padding") vs REPORT L109 ("full-rank H32 d_A in {6,8,10} & d_B=8") and verifier L2015-2031 (channels 6..9 filled, `require_true(len(piv_a_full) == d_a ...)`, i.e. no padding). PREREG `analytical_guarantee_scope` also says full rank. Purely a wording regression that re-inserts the R2-P2-5 defect into the summary.
  Remediation: change L31 to "full-rank d_A in {6,8,10} (no zero padding)".

P2-2  CCA-equivalence theorem is stated as "iff" in one place and "whenever" in another; condition (ii) is stated in a metric the implementation does not use
  File: REPORT L36 ("coincides identically ... iff (i)...(ii)...(iii)") vs REPORT L91 ("identically whenever"); implementation L1340-1344 projects with the Euclidean projector `orth_projector_from_cols_q`, not a sample-metric projector, while (ii) is phrased as "sample-orthogonal". Also (iii) ("uses top-r canonical singular vectors rather than variance-PCA") is definitional, so an "iff" is not provable as stated.
  Evidence the substance is fine: I verified the theorem independently outside the degenerate T1 witness — 5-D ambient, 5 distinct rational correlations, Omega = I_5, r = 3: `||T_HBRI - T_CCA||_F^2 = 0`; with Omega = P_{span(e1..e3)} (condition (i) violated): 925/196; with Omega of rank 4 over a 5-dim support: 2314/441. So the equivalence and the necessity of (i) are real.
  Remediation: state one form (sufficient "whenever"), mark (iii) as a construction requirement, and phrase (ii) in the Euclidean metric the code actually uses.

P2-3  The "greedy 1-edge 2-hop" baseline is forced to 0 by construction
  File: verifier L2556-2560 (researcher's R1 edge 0 is always the dead-end distractor `32+(i%4)`) and L2817-2823 (`first_mid = traverse_1hop(res_node, 1)[0]`, then R0 from that empty distractor). A greedy baseline that follows the first edge can never succeed. `greedy_1edge_2hop_acc_q = 0` is therefore structural, not a comparison.
  Remediation: run the greedy baseline over all 1-hop R1 successors (or over the semantically plausible edge) and report the best/mean, or down-label it as "first-edge naive".

P2-4  T4 "unseen held-out" vectors lie inside the calibration span, and the "non-identity complement = 2" is a rank identity
  File: verifier L3108-3122 (held-out built as `q_a @ (3*test0, 1*test1)`, same two coordinate directions as the calibration `ch_a` at L3052-3056), L3127-3131 (error asserted exactly 0). Live probe: `rank(calib | held-out) = 2` of ambient 6, i.e. the 4 "held-out" points are in-sample for an exactly linear map; 0 error is guaranteed by linearity, not by generalization. Likewise `||T_bh T_hb - I_4||_F^2 = 2` (L3099-3101) is exactly `d_b - r_hub = 4 - 2` for any rank-2 map.
  Remediation: either draw held-out vectors with a third latent coordinate / nonlinear post-map, or label these as in-span algebraic identities (the report's "structural hub-factorization property" wording at L32 is already close; the table in STAGE1_RECEIPT L13 is not).

P2-5  The 0/21 and 0/5 CSR collateral numbers are structurally invariant
  File: verifier L2918-2921 edits only R0 rows 0,1,2; L2947-2951 routes 8 cities + 8 dark entities through R2 self-loops (L2569-2574) and 5 orgs whose R0 rows are untouched; L2953-2955 routes 5 researchers whose composed path never reaches org 0,1,2. So every "unedited" query resolves to the identical V24 column in both graphs and the logit delta is identically 0 (L2444-2447). Measured 0/21, 0/5, confirmed; the guard can fire (R5 L3348-3398 tampers an unedited org and correctly raises ERR_CSR_COLLATERAL_DETECTED), so it is a valid regression test — but it is not evidence of a locality property beyond "an edit that touches no path changes no path".
  Remediation: add at least one unedited query whose path shares a *node* with an edit (e.g. a second org pointing at an edited city) so a nonzero-drift candidate exists and 0 is informative.

P2-6  Measured values are computed then discarded, and two attestations are hardcoded literals
  File: verifier L3788-3790 measures `peak_rss_kb` and keeps only the boolean; the verdict (L3879-3900) has no `peak_rss_kb` field. Observed independently: VmHWM = 40,140 KiB (39.2 MiB) vs 256 MiB ceiling — a large but invisible margin. `"silent_s_pk_fallbacks": 0` (L3885) is a literal, not a counter (the property is nonetheless structurally true: single assignment `s_pk = q_div(norm_b, norm_a)` at L1249, fail-closed `q_isqrt_exact` L212-219). `donor_frob_spike_ratio_q` (L1852) is a hardcoded `Fraction(313,25)` rather than derived from `z_a_out`/`z_a_clean`; I hand-verified it is correct (97969^0.5/25 = 313/25).
  Remediation: emit `peak_rss_kb`, `silent_s_pk_fallback_count` (instrumented) and the measured spike ratio into the verdict.

P2-7  HBRI/CCA/VecMap inherit an undocumented distinct-spectrum requirement on the *data* covariance
  File: verifier L738-742 (multiplicity check), L839 (repeated singular value), reached from `_extract_orthonormal_subspace_basis_q` L1292-1298 and from `fit_classical_cca_q` L1436-1448 / `fit_vecmap_iterative_q` L1536-1543. PREREG's domain sentence (L113) lists only `sym_top_r_eigenbasis_q`, `sym_sqrt_exact_q`, `blind_svd_exact_q`, `fit_platos_key_q`; the report's P1-2 disclosure (L11) does the same. Live repro: a perfectly well-posed 5-D exact-rational case with two equal per-axis variances raises `ERR_EIGENSPACE_DEGENERATE: selected eigenvalues have multiplicity > 1` from `fit_hbri_balanced_q`, not a clean quadratic-irrational signal.
  Remediation: extend the disclosed domain to `fit_hbri_balanced_q`, `fit_classical_cca_q`, `fit_vecmap_iterative_q`, and either add an exact Gram–Schmidt/QR path for repeated eigenvalues or state the restriction explicitly in §5.

P2-8  Two minor coverage gaps in otherwise correct machinery
  (a) The COW sharing assertion checks only `indptr_by_rel[1] is indptr_by_rel[1]`-style identity for indptr (L2925-2930); `indices_by_rel` is shared by the same dict-copy mechanism (L1132-1133) but is not asserted, so a regression that copied `indices` would not be caught.
  (b) The SpMM `weight = 2` entry (node 37 -> org_0 + mirror org_38, L2553) is verified only as `max(c_wt)` against the dense product (L2610, L1110-1121); no graded query uses node 37, so multi-path convergence is never decoded (the degree-2 branch node 36 *is* graded, L2840-2850).
  Remediation: assert indices identity too; add one query on node 37.

P2-9  Several report claims are not verifiable inside the snapshot
  File: REPORT L13-18 references `scratch/PORTAL_PLATOS_KEY_DAG.json` (34 web nodes / 33 edges / 42 repos), `PORTAL_PLATOS_KEY_INTERPOSE.json` (5/7 pillars), `PORTAL_PLATOS_KEY_BRAID_PREVIEW.json`, `AUDIT_HBRI_STAGE1_R1/R2_DEC05.md`, and asserts `0` edits to `cartography/operator_cards.json`, `UNLOCK_FRONTIER.md`, `frontier_portals.md`, `sili-vertical`, `scratch/track2b_v2/`. None of these files exist in the snapshot (only the 7 audited files), so the 5/7-pillar count, DAG cardinalities, `aletheia audit-check PASS` (L12) and the file-isolation claim cannot be checked here. The four §2 literature numbers I *could* check do hold (see checklist 6).
  Remediation: include the companion artifacts (or their hashes) in the audited bundle, or mark those claims as out-of-snapshot.

Everything else held up. Notably, I found no P0: no planted `q_b`/`q_b_l2`/`p_true_*` reaching an estimator, no `f(x)-f(x)` tautology in the edit evaluation, no silent `s_pk` fallback, no identity disguised as a T4 win beyond the rank identities noted in P2-4.


CHECKLIST (observed values, exact evidence)

1) Determinism and unit tests — PASS
   - 5x `python3 -I -B platos_key_probe/verify_platos_key_generator.py --check`: exit 0 each, all stdout SHA-256 = 04c78b03b4d8d032e8969d82f885ee9c67f26be35d0f2d4f8d7273facc629342.
   - `cmp run1.txt platos_key_probe/STAGE1_VERDICT.json` -> BIT_IDENTICAL, so stdout and the pinned verdict are the same bytes (12.5 KB, `overall_pass=***
   - Payload hash independently recomputed from the parsed verdict minus `payload_sha256` using `json.dumps(sort_keys=True, indent=2) + "\n"`: 7e5359aa6784b4ef0339c8336331631ffb75ef394271880122c8d1eace5f5467 == pinned (REPORT L17, CARDS L12).
   - All pins match (REPORT L15-18, CARDS L9-14): PREREG 1ad6802a..., verifier 0de61ca7..., receipt 3af40a03..., tests efe62cd6..., verdict 04c78b03....
   - `python3 -I -B test_platos_key_generator.py -v`: 9/9 OK, 3.986 s.
   - `--check` compares the *regenerated* verdict and *rendered* receipt against disk (L3948-3952), so parity is real but self-referential; the external anchor is the report's pinned digest, which matches.
   - Caveat: `--check` never validates PREREG against an out-of-band hash (it recomputes `prereg_sha256` into the verdict, L3751/3888); a coherent edit of PREREG+VERDICT would pass. The report's literal pin is what closes this.

2) Exact-Q and AST purity — PASS on data, P1-1 on the gate
   - `ast_purity` = {asserts:0, divs:0, floats:0, pows:0, forbidden_calls:0}; report L10 matches.
   - Code scan: no `float(`, `round(`, `getattr(`, `math.sqrt`, `/`, `**`, `assert` in the module; all failures go through `require_true` (L171-173) and `ProbeError`.
   - Only three `except` clauses exist (L1218, L1293, L3601), each re-raises unless the code is exactly the expected one, and each re-validates the result: L1218 requires `rank(C)==2` and certifies `R (R^T C) == C` exactly (L1232-1234); L1293 certifies `P P^T == Pi_sub` (L1299-1303); L3601 is the R5 harness.
   - No `s_pk = 1` anywhere: single assignment at L1249 `s_pk = q_div(norm_b, norm_a)`; `q_isqrt_exact` (L212-219) raises `ERR_NON_SQUARE_Q`. R5_R3_NON_SQUARE_SPK_NORM and R5_R3_NON_SQUARE_EIGENVECTOR both fire (L3557-3572).
   - Zero `silent_s_pk_fallbacks` is structurally true (P2-6: field is a literal).
   - Gate weakness: eight concrete bypasses accepted with all-zero counts (P1-1).

3) Zero-oracle and baseline fairness (T1-T3) — PASS with the noted caveats
   - `estimate_read_gramian_from_mlp_q` (L955-994) takes only `(a_mlp, g_mlp, b_mlp, z_b_cal)`; `p_true_b_internal` deleted at L2109 (T2) / L1730, L2736 (T1/T3), `q_b_l2` deleted at L2116 before every estimator. `del` makes later reads a NameError, so the isolation is enforced at runtime.
   - Live probe on T2 seed 100: `rank(Omega_hat) = 3` of `d_b = 8`; `||Pi_Omega * complement_dirs||_F^2 = 0`; `||Pi_Omega*fact - fact||_F^2 = 0` — i.e. Omega is exactly the projector onto the planted 3-D factual read subspace and the nuisance is exactly annihilated. This is the designed mechanism, not an oracle, but it also means the T2/T3 separation is analytic once the premise holds (read-null nuisance with rho_nuis > rho_fact) — the report states it conditionally (L31, §5 item 4), so the claim is scoped correctly.
   - mKNN genuinely nonzero: 120/120 nonzero pre-decode phi, min `||phi||^2 = 19287313551409228103680/8981777133627083716401` = 2.147383 (> 2.14, > PREREG 1/100); OLS L1->L2 fitted only on `(z_b_l1, z_b_l2)` (L2122); honest 1/60 (2/120).
   - All `d_A in {6,8,10}` live: `donor_dims[offset % 3]` over 15 seeds (L1957) = 5 seeds each; full rank asserted `len(piv_a_full) == d_a` (L2031); `d_b = 8` (L1958). `pool_shift = offset % 16` (L1961) rotates train/test slot ids and the decode target (L2158-2160), so it is not cosmetic.
   - T1 theorem witness: `||T_HBRI - T_CCA||_F^2 = 0`, `||T_varPCA - T_CCA||_F^2 = 4` (L1839-1846, both asserted). Independent cross-check outside the witness: 5-D non-degenerate, Omega=I_5, r=3 -> 0; Omega=P_{e1..e3} (kernel meets Im(Z_B)) -> 925/196; Omega rank 4 of 5 -> 2314/441. So the equivalence is genuine, and the "iff" wording issue is P2-2, not a soundness failure.
   - VecMap: initialization L1493-1517 uses only sorted intra-space Gram profiles (row-wise sorted => permutation-invariant, no pairing); `Z_B` columns deranged at L2742-2744; degenerate calibration fails closed at L1550-1554 (R5_R3_VECMAP_DEGENERATE_CAL, L3574-3577); observed init/CSLS = 1 (16/16), clean 1-hop = 1, symmetric = 0. Note the derangement is *structurally* undetectable by a permutation-invariant profile matcher, so 16/16 recovery is a correctness check of the implementation rather than a difficulty test — acceptable, but do not read it as robustness evidence.
   - T3 asymmetry: the "1-hop" arm does not touch the graph (P1-2). 2-hop (SpMM) and the edit arm do.

4) CSR, SpMM and causal edit evaluation — PASS with P2-8 caveats
   - `ImmutableCSRGraph` L997-1157: indptr shape/monotonicity (L1010-1018), nnz consistency (L1020), OOB (L1021-1023); aliases with wildcard fallback (L1062-1069).
   - `compose_relations_spmm` L1076-1122 accumulates multiplicities (`row_acc[dst] += 1`), and re-verifies every row against an independent dense product (L1110-1121). Observed `spmm_max_composed_degree = 2`, `spmm_max_composed_weight = 2`; `tamper_spmm` is caught (R5_P0_1_CSR_SPMM_TAMPER).
   - `with_relation_edges_updated` L1124-1157 rebuilds only `rel_id` in `O(N + E_r)`, copies dicts `O(R)`, and shares untouched tuples via `dict(...)` (`is` identity asserted for rel 1/2 at L2925-2930). Claimed `O(N+E_r+R)` is accurate; only `indices` sharing is unasserted (P2-8a).
   - `evaluate_csr_edit_causal_q` L2377-2487: graph mutation asserted non-noop (L2395-2399); edited queries require `pred_after != pred_before` and `delta_sq > 0` (L2422); all 9 edited (3 canonical + 3 acronym + 3 2-hop) and all 21 + 5 unedited queries run through `orig_graph/orig_spmm` vs `edited_graph/ed_spmm` (L2412-2461), each computing a real 40-dim MLP logit vector. No `f(x)-f(x)`: edited paths resolve to a *different* V24 column and hence a different `q`. Observed: canonical 1, acronym 1, 2-hop 1, mean edited logit delta 36167183463137376390458280506137/3272974573655597875229016150 = 11050.248833, unedited drift 0, flips 0/21 and 0/5.
   - Dense comparator is symmetric (L2232-2301): min-Frobenius weight patch, 16/21 flips, mean drift 7778.94. Weights immutability `_hash_frozen_weights_q` before/after (L2917-2923) is a tautology guard but harmless.
   - Zero-collateral is structurally invariant (P2-5); the R5 tamper does prove the guard can fire.

5) T4 bottleneck/held-out/holonomy and T5 walls — PASS with P2-4
   - `d_b < d_a and d_b < d_c` asserted (L3028); `6,4,6` from PREREG (L3229, L3780-3783); disjoint splits `0..7` vs `8..15` (L3030-3032, `check_disjoint_splits` L1165-1167).
   - Non-hub complement: `||T_bh T_hb - I_4||_F^2 = 2 > 0` (L3099-3101) — exact, but equal to `d_b - r_hub` (P2-4).
   - Held-out: 4 vectors, `err = 0` asserted (L3127-3131) — in-span (P2-4).
   - Rank-deficient: `r_hub = 2 < r_true = 3` -> operator defect 1, held-out error 54 (L3150-3169).
   - Loop holonomy: three non-coplanar planes with rational unit normals (L3171-3193), `A->B->C->A` composed from *fitted* HBRI maps (L3202-3206): 8/325; projector loop 1081517/3570125. I verified `R_loop = [[323/325,36/325],[-36/325,323/325]]` gives exactly `||R-I||_F^2 = 8/325`, so this is a genuine non-identity Grassmannian holonomy, not a disguised identity. The fitted maps are not isometries between planes (they are whitened transports), so "Grassmannian holonomy" is a slight informal overstatement of what is measured — but the non-commutation witness is real.
   - T5: ramp levels (0,60,120,242,260) over all 8 entities (L3302-3313), curve 1,1,1/2,1/4,0, mean 11/20, monotonicity asserted at L3315-3316 (not merely reported). XOR proof L3238-3269 is a valid universal argument: the four margin forms pair-sum to zero over Q (homogeneous => <= 1/2) and all four sum to zero over Q^3 (affine => <= 3/4), with witnesses attaining both bounds; wording is explicitly "linear probes" (L3243-3244), no "bilinear" mislabel.

6) PREREG binding, R5 coverage, cross-artifact honesty — PASS with P2-9
   - `validate_prereg` L3695-3729: 10 required top-level keys, schema `aletheia.platos_key_generator_prereg.v1`, `$0` budget (`max_usd_num==0`, `max_usd_den==1`), presence of all 12 `immutable_anchors` and all 51 `thresholds`, and exact-rational parse of every threshold (L3729). Anchor *values* are enforced separately in `evaluate_all` (L3760-3783) and inside each suite (L1892-1900, L2524-2528, L3229), so the 12 anchors are all wired, not decorative.
   - R5: `required_r5_controls` lists 24 names; the `cases` table (L3428-3588) is asserted equal, in order, to PREREG (L3590-3595); each `fn()` must raise exactly the expected `ProbeError.code` (L3603-3607); KG7 re-checks length, order and status (L3866-3870). I traced all 24 to real code paths — they exercise CAYLEY_NOT_SKEW, ZERO_CALIBRATION_NORM, SPLIT_LEAKAGE, CSR monotonic/OOB, unresolved homonym, license guard, host-path guard, T4 cocycle tamper, missing threshold, query-arm overlap, SpMM tamper, sqrt residual, zero Jacobian Gramian, non-derangement, duplicate edit probes, CCA rank overflow, non-bottleneck dims, zero-phi, non-square norm, non-square eigenvector, degenerate VecMap cal, CSR collateral tamper, PREREG dim drift. Two are guard-level rather than failure-level (`R5_P0_1_CSR_QUERY_COLLAPSE` calls `verify_disjoint_query_arms_q` directly; `R5_R3_PREREG_ANCHOR_DRIFT` calls T4 with bad dims) but both are the exact guards used in production paths.
   - RAM: `measure_process_peak_rss_kb` reads `VmHWM` (L3732-3743); gate `peak <= max_ram_mb*1024` (L3789-3790) passes; observed 40,140 KiB (39.2 MiB) vs 256 MiB. Value not emitted (P2-6).
   - CARDS L9-14 pins all match the files on disk; the four cards carry `evidence_scope` and `priority_triage_basis` (L79-80, 149-150, 206-207, 268-269) and tags `STAGE1_EXACT_Q`, `STAGE1_EXACT_Q`, `STAGE1_15_SEED_EXACT_Q`, `META_AUDIT_EXACT_Q` with statuses PARTIAL_OBSTRUCTED / PARTIAL_OBSTRUCTED / CONDITIONAL / VERIFIED — internally consistent with "15-seed" applying only to TMP_PK_3 and no `BLIND_15_SEED` leakage.
   - Report numbers spot-checked against the artifacts and recomputed: 2/120=1/60, 120/120, min phi 2.147383, PCA-3 0, CCA-3 0, HBRI 1, 8/8/8/0/0 in T3, 8/145, 3984/145, 2, 0, 1, 54, 8/325, 1081517/3570125, 1/2, 3/4, 11/20, 313/25=12.52 — all exact matches.
   - External sources spot-checked live: mariya.fyi/posts/platos-key (2026-12-04, Vasileva) and hazyresearch.stanford.edu/blog/2026-11-25-platos-key are real and contain 41% median transfer (range 34-46%), 55% self-swap, 73% median retention, 8,800 facts / 16 relations / 12 LLMs / 8 families, 1,463 of 2,600 = 56% dark memories, 267 = 18% recovery, controls <= 1.1%, 74% at 256 PCs — matching REPORT §2. The Ladybug post (2026-02-11) is real and matches §3's Icebug/Pgembed/CSR framing. The claims I cannot check are the ones whose artifacts are absent from the snapshot (P2-9).

NET: the exact-Q arithmetic layer, the zero-oracle estimator, the SpMM/COW implementation, the 24 R5 controls and every published fraction are reproducible and correct. The revision is needed for (i) the purity gate being bypassable despite the "hardened / indirection-closed" closure claim, and (ii) a T3 metric named as CSR 1-hop retrieval that never touches the CSR — plus nine documentation/evidence-scoping items, the two most material being the T4 in-span "held-out" and the structurally invariant 0/21 collateral.

session_id: local-29bae7e520489da96d31227ba860b67b4ebc5cfc474969ccd8bc2a7a6a8c8d0c
````

---

## Panel B — `vibe` (`mistral-large-4-0`)
- **Invocation:** `ext_worker_run.py --cli vibe --read-only --thinking low --model mistral-large-4-0 --timeout 360` (`--enabled-tools read_file`, `--max-turns 48`, `route=PASS`, `h4=PASS`)
- **Telemetry:** `rc=0`, `elapsed=57.2s`, `log=335,270 B`, `5` assistant turns, `20` RO `file_system.read_file` calls (`0` bash/write)
- **Raw Verdict:** **`PASS`** (`P0: 0 | P1: 0 | P2: 2`)

````text
All 8 manifest items are fully read (3,959 lines of the verifier across 8 slices, plus the 6 companion files). Cross-checks complete. Here is the audit verdict.

---

VERDICT: PASS
P0: 0 | P1: 0 | P2: 2

## P2 findings (minor, non-blocking)

- **P2-A** — `platos_key_probe/verify_platos_key_generator.py` (~L3257, R5 section header comment): reads `"R5 Domain-Valid Fail-Closed Negative Controls (16/16)"` while the suite actually executes **24** controls (docstring at `run_r5_negative_controls` ~L3395 and KG7 both say 24). Stale comment from the pre-R3 16-control version. Mechanism: cosmetic drift between comment and behavior; no execution impact since KG7 enforces `len(r5)==24` against PREREG. Remediation: update the header comment to `(24/24)`.
- **P2-B** — `PORTAL_PLATOS_KEY_REPORT.md` §5 / `fit_hbri_balanced_q` (~L1420-1490): the general 3-condition `T_HBRI == T_CCA` theorem is stated generally but has exactly **one** live witness (`Omega=I_4, r=2`, T1c, diff `0` vs varPCA `4`). This is honestly disclosed in the report ("Live `T1` verification on `Omega=I_4, r=2`"), so it is not overclaiming, but the equivalence conditions (i)-(iii) are not machine-checked in general position. Remediation: acceptable as-is given disclosure; optionally add a second witness with non-identity `Omega`.

## Checklist summary (all verified against source)

1. **Exact-Q & AST purity — clean.** `audit_source_ast_pure_q` (~L3600-3700) walks the AST flagging `ast.Assert`, float/complex constants, float format specs in `FormattedValue`, `ast.Div`/`ast.Pow` BinOp and AugAssign, `pow`/`getattr`/`round`/`float` name calls, forbidden attribute calls (`sqrt`, `truediv`, `from_float`, ...), dunder `__truediv__`/`__pow__`/`__float__` attributes, and forbidden imports; unit-tested against 7 bypass snippets in `test_platos_key_generator.py` L20-38. All division goes through `q_div`; `fit_platos_key_q` (~L1330) has **no** `s_pk=1` fallback — `q_isqrt_exact` (~L225) raises `ERR_NON_SQUARE_Q` fail-closed, confirmed by R5_R3_NON_SQUARE_SPK_NORM / R5_R3_NON_SQUARE_EIGENVECTOR and the unit test L57-64.

2. **Zero-oracle & estimator integrity — clean.** `estimate_read_gramian_from_mlp_q` (~L950) takes only frozen weights `(a,g,b)` + calibration states. In T2, `del p_true_b_internal` and `del q_b_l2` (~L2108-2110) execute strictly before `w_l1_to_l2_res = fit_ols_ridge_q(z_b_l1, z_b_l2, 1)` and all estimators; `require_nonzero_mknn_phi_q` (~L1875) guards every mKNN trial (120/120 nonzero phi). REPORT §5's theorem matches `fit_hbri_balanced_q`'s canonical `U_r V_r^T` truncation with the varPCA counterexample (diff `4`) in `fit_hbri_varpca_truncation_q` (~L1500). VecMap uses `_unsupervised_similarity_profile_init_q` on deranged 16-unique-profile calibration with `ERR_VECMAP_DEGENERATE_CAL` fail-closed. T2 enforces full-rank `d_A in {6,8,10} -> d_B=8` via `ERR_T2_ZERO_PAD` and active `pool_shift = offset % 16`.

3. **CSR SpMM / COW / causal edits — clean.** `compose_relations_spmm` (~L1100) cross-checks every row against dense multiplication (`ERR_CSR_SPMM_MISMATCH`); graph construction forces `degree>=2` (branch_res_0) and `weight>=2` (mirror org 38 / branch_res_1). `with_relation_edges_updated` (~L1180) shares untouched relation tuples, certified by `is`-identity at ~L2920. `verify_disjoint_query_arms_q` (~L1600) guards 24 vectors across 3 arms. `evaluate_csr_edit_causal_q` (~L2280) routes all 9 edited + 21 unedited + 5 unedited 2-hop queries through real `orig_graph` vs `edited_graph` forward passes with `ERR_CSR_EDIT_NOOP`/`ERR_CSR_EDIT_UNCHANGED` guards — no `f(x)-f(x)`.

4. **T4 & T5 — clean.** 6->4->6 enforced (`ERR_T4_NOT_BOTTLENECK`); complement non-identity `2` asserted (`ERR_T4_TRIVIAL_IDENTITY`); disjoint splits 0..7 vs 8..15; 4 unseen held-out vectors; rank-deficient bound defect `1` / held-out `54`; fitted closed-cycle holonomy `8/325` (projector loop `1081517/3570125`). T5 XOR proof is explicitly linear-probe scoped with exact polynomial identities over `Q^2`/`Q^3` (1/2, 3/4); ramp `[1,1,1/2,1/4,0]` asserted monotone.

5. **PREREG / R5 / parity — clean.** `validate_prereg` (~L3700) enforces all 12 `immutable_anchors` keys and all 49 threshold keys; suites re-assert anchor values fail-closed. All 24 R5 controls match PREREG names/order and each raises its distinct expected code. Numeric and SHA-256 parity holds across `PREREG.json`, `STAGE1_VERDICT.json`, `STAGE1_RECEIPT.md`, `CARDS_PORTAL_PLATOS_KEY.json`, and `PORTAL_PLATOS_KEY_REPORT.md` (prereg `1ad6802a...`, verifier `0de61ca7...`, verdict `04c78b03...`, payload `7e5359aa...`, and all suite fractions identical in every artifact).

The Stage-1 suite is internally consistent, fail-closed, zero-oracle, and honestly scoped; no P0 or P1 findings.
````
