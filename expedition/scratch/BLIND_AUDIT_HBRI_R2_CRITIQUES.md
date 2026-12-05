# Blinded External Panel Verbatim Critiques — HBRI Stage-1 R2 Audit (`council-hbri-r2`)

- **Date (UTC):** `2026-12-05T15:55Z`
- **Directive:** `council-hbri-r2` (`#6729`, `SOP-11`, `SOP-17`, `H4` STRICT ZERO-CLAUDE, `$0.00`)
- **Snapshot:** `$HOME/.cache/aletheia-snaps/hbri_r2_audit/snap/` (`chmod a-w` read-only, `PYTHONDONTWRITEBYTECODE=1`, deleted post-extraction -> `SNAP_GONE=1`)

---

## Panel A — `hermes` (`deepseek/deepseek-v4.1-flash-1017`)
- **Invocation:** `ext_worker_run.py --cli hermes --read-only --model deepseek/deepseek-v4.1-flash-1017 --timeout 600` (`route=PASS`, `h4=PASS`)
- **Telemetry:** `rc=0`, `elapsed=413.8s`, `log=18,983 B`
- **Raw Verdict:** **`REVISE_STAGE1`** (`P0: 1 | P1: 5 | P2: 10`)

```text
AUDIT REPORT — `EXP-PORTAL-PLATOS-KEY-HBRI-STAGE1` (R2 snapshot)

Reproduction performed first (no writes; snapshot mtimes unchanged):
- `sha256sum` of all 7 artifacts matches every pin in the report/cards (PREREG `ee4f…`, verifier `b248…`, verdict `358b…`, receipt `2b60…`, tests `96d0…`).
- Three independent `python3 -I -B` runs of the verifier produced byte-identical stdout, sha256 `358b8ac4…` (the on-disk verdict). So the reported metrics are genuinely the computed ones, not transcribed.
- `python3 -I -B test_platos_key_generator.py`: 8/8 OK, 16/16 R5, all 8 gates true.

That is the good news. The numbers are real. The problems are in what several of them mean.

=====================================================================
1. VERDICT
=====================================================================

REVISE_STAGE1
P0: 1 | P1: 5 | P2: 10

The core algebra reproduces and Eq. 5 is implemented faithfully in form. But one gated baseline is structurally forced to zero by a planted oracle, one "exact reduction" theorem is false as stated, the exact-Q machinery has an undisclosed and very narrow domain with a silent fail-open path, and two headline "zero-collateral / zero-holonomy" results are algebraic identities rather than measurements.

=====================================================================
2. FINDINGS
=====================================================================

P0-1 — mKNN arm is forced to 0 by construction (planted q_b, not a baseline)
  Files: verify_platos_key_generator.py:1828-1829, 1880-1885; docstring :5-6; gate :2931; CARDS:30,227; STAGE1_VERDICT.json:134.
  What fails: the "Layer-1 mKNN + residual propagation" arm builds its L1→L2 block from the ground-truth recipient basis:
    p_b_l2_nuis = q_b_l2[:,3:7]            (:1828)
    w_l1_to_l2_res = p_b_l2_nuis @ p_b_l1_lex^T   (:1829)
    q_mknn = w_l1_to_l2_res @ patched_l1   (:1882)
  The MLP read subspace is `p_true_b_internal = q_b_l2[:,0:3]` (:1761), so every A/G row is a projection onto span(q_b[:,0:3]). Since q_b_l2 is orthogonal and `q_mknn ∈ span(q_b[:,3:7])`, we get A·q_mknn = 0 and G·q_mknn = 0 identically, hence φ(q_mknn)=0, out=0, and the decoder returns the biased `wrong_id`. `mknn_transfer_acc = 0/120` is therefore a tautology independent of layer choice, spectrum, or seed. It is gated (KG3, :2931) and advertised as a real comparator ("genuine L1 PK + residual transfer 0", CARDS:30; "0/120 mKNN", CARDS:227). It also directly contradicts the module's "zero planted oracles" claim (:5-6), because q_b_l2 is used outside the estimator.
  Verify: instrument or unit-test the arm; assert its pre-decode output is not the zero vector. It is zero for every trial.
  Remediation: fit a real L1→L2 linear block W = argmin‖Z_b,L2 − W Z_b,L1‖² using only B's paired activations (or B's actual weights), never q_b; alternatively remove mKNN from the gated ledger and relabel the arm "read-null injection control". Add an R5 control that fails if the arm's output norm is 0.

P1-1 — "T_HBRI reduces identically to CCA / dewhitened VecMap" is false in general
  Files: PORTAL_PLATOS_KEY_REPORT.md:89 vs verify…:1201-1221, 1224-1233.
  What fails: the report states that whenever ker(Ω_read,B) ∩ Im(Z̃_B) = {0}, T_HBRI "reduces identically" to classical CCA / target-dewhitened VecMap. That requires rank(Ω_read,B) = r. If rank(Ω) > r, the code does not use the top-r observable subspace of Ω; it projects onto col(Ω) and then truncates by top-r data variance (:1205-1209), while CCA truncates by canonical correlation (:1288-1292). Variance- and correlation-ranked subspaces differ precisely in the adversarial regime the paper is about, so the identity cannot hold generally. It holds in T3 only because rank(Ω)=3=r. The same "top-r" language for P_fact,A (:1213-1221) is also implemented as top-r variance of C_obs-projected data, not the top-r right singular subspace of C_obs as written.
  Verify: construct a case with rank(Ω)=4, r=2, where the top-2 variance and top-2 canonical directions differ; the claim fails.
  Remediation: restrict the reduction to rank(Ω_read,B)=r (and say so in §5), and either select P_read from Ω's top-r eigenvectors or rewrite the equation to match the data-PCA truncation actually implemented.

P1-2 — Undisclosed rational-square/unit-norm domain + silent fail-open `s_PK = 1`
  Files: verify…:131-138, 636, 758, 1130-1133; PREREG.json:87; report:10,34.
  What fails: the exact-Q spectral stack only accepts matrices whose eigenvalues/singular values are perfect rational squares (:136-137) and whose nullvectors have square norms (:636, via `q_isqrt_exact`). A completely ordinary eigenvector such as (1,1)/√2 fails with `ERR_NON_SQUARE_Q`; repeated singular values fail at :758. The suites pass only because every spectrum is hand-chosen as w² over Hadamard ±1 patterns (2,3,6 / 4,6,12 / 18,6,1 …). None of this domain restriction appears in the report's limitations, PREREG's "analytical_guarantee_scope" (:87), or the cards. Worse, `fit_platos_key_q` fails open: if the Frobenius norms are not perfect squares it silently sets `s_pk = Fraction(1,1)` (:1130-1133) instead of erroring, so a non-square donor norm silently yields a wrong scale rather than a rejection.
  Verify: call `sym_top_r_eigenbasis_q` on [[2,1],[1,2]] (eigenvectors (1,±1)/√2) — it fails closed; call `fit_platos_key_q` with a non-square-norm calibration — it returns s_pk=1.
  Remediation: either implement rational orthonormalization without unit normalization (Gram/QR over Q, keep unnormalized bases and use Gram inverses), or declare the rational-square/unit-norm domain explicitly in PREREG and the report. Replace the s_pk=1 fallback with a fail-closed error.

P1-3 — VecMap baseline is initialized with the ground-truth pairing, and its calibration is degenerate
  Files: verify…:1349; :2082-2101; STAGE1_VERDICT.json:159-160.
  What fails: `fit_vecmap_iterative_q` starts from `pairs = [(i,i)]` (:1349) — the true calibration correspondence — so the first Procrustes is supervised; "iterative CSLS dictionary induction" is then cosmetic. The clean T3 calibration uses only H rows 1,2,3 (:2094-2101) with Sylvester row3 = row1⊙row2 (:417-433), so the whitened calibration has exactly 4 distinct columns, each repeated 4×. That is why the verdict reports `vecmap_csls_fixed_points_clean = 4` (:159): the "dictionary" is resolving duplicate classes, not inducing a bijection. The reported clean VecMap=1 is therefore a fit on 4 effective points with a known initial dictionary, not a faithful unsupervised baseline.
  Verify: replace the init with a random permutation or a similarity-based seed and re-run; the "fixed points" and possibly the nuisance result change.
  Remediation: use an unsupervised initialization (or state that the baseline is oracle-initialized), and use a calibration with ≥4 independent Walsh rows so all 16 columns are distinct. Report induced-dictionary accuracy, not only fixed-point counts.

P1-4 — T3 "0/21 CSR collateral" is an identity, and the metric is asymmetric with the dense arm
  Files: verify…:2396-2410 vs :1994-2001.
  What fails: on the CSR side the code computes `q_before` and `q_after` from the same expression, with the same `t_hbri_clean` and the same `g_u`, and no state change in between (:2400, :2407). `diff_u` is identically zero, and the "flip" test (:2410) decodes the unchanged vector through the unchanged `b_mlp`. The 0/21 is not a measurement of collateral; it is `f(x) − f(x) = 0`. On the dense side the code does a genuine causal before/after comparison (`b_mlp` vs `b_edited`, :1996-2001). So the headline "16/21 flips vs 0/21 flips" compares a real delta to an absolute accuracy.
  Verify: the CSR loop can be replaced by an assertion and produces the same numbers.
  Remediation: snapshot the pre-edit readout tensor and recompute through a readout that could change, or assert hash-equality of (b_mlp, t_hbri) before/after and report "weights unchanged", not "0 flips". Keep the dense arm as the causal counterfactual.

P1-5 — T4 "rank-preserving hub holonomy = 0" is an algebraic inverse identity, not an HBRI property
  Files: verify…:2499-2511; gate report:31,103; STAGE1_VERDICT.json:170.
  What fails: in 4a all projectors are full-rank identities (Ω_b rank 2 = d_b, Ω_h = I₂), so `t_b_from_h` and `t_h_from_b` are exact mutual inverses: their product is Q_b Σ_b^{1/2} W Wᵀ Σ_b^{-1/2} Q_bᵀ = I. The hub path therefore cancels identically: ‖T_cH(T_HB T_BH)T_HA − T_cH T_HA‖² = 0 for any data. The code even treats any nonzero value as a tamper (:2510-2511). The only way to produce nonzero is the artificial `tamper_hub` branch. This is fine as a statement about factorization, but it is gated (KG5) and presented as an empirical contrast with PK's 8/145. T4 also has no held-out evaluation; all fits and holonomy numbers use the same 16 columns.
  Verify: perturb the data or seeds; the hub holonomy stays 0 while PK's does not.
  Remediation: fit T_HB and T_BH on disjoint halves (so they are not forced inverses), or relabel the result "hub factorization identity" and drop it from the kill gate. Report the rank-deficient defect (genuine) as the T4 result.

P2-1 — PREREG "immutable anchors" are decorative
  PREREG.json:12-27 defines 10 anchors; only `seed_start` and `seed_count` are read (verify…:2903-2913). `recipient_hidden_dim`, `donor_hidden_dims_cycle`, `fact_rank`, `train_entities`, `test_entities_per_seed`, `csr_entity_count`, `csr_disjoint_test_entities`, `csr_multi_edit_count` are hardcoded in code and never compared. A drifted PREREG would not fail. Also a missing individual threshold key raises KeyError, not `ERR_MISSING_PREREG_KEY`, because only the whole `thresholds` dict is checked (:2869-2891, read at :2904/2918).

P2-2 — Several R5 controls are narrower than their names
  `R5_P0_2_…ZERO_JACOBIAN` only tampers the square root (:2750-2755); the `ERR_ORACLE_GRAMIAN_RANK` branch (:911-912) is never exercised. `R5_MISSING_PREREG_THRESHOLD_KEY` deletes the entire dict (:2738-2740), not one key. `R5_P1_2_OVERLAPPING…` only tests duplicate indices (:2765-2778); "overlap" is structurally impossible. `R5_P0_1_…SPMM_TAMPER` tests only query overlap (:2742-2747); the actual SpMM tamper check lives outside the 16 (:2796-2802). All raise the expected code, so 16/16 is true, but the coverage is thinner than the labels.

P2-3 — AST audit coverage gaps
  :2832-2863 catches `float/complex/Decimal/eval/exec/compile/__import__`, `Name("pow")`, `__truediv__`-family attributes, `ast.Div`/`ast.Pow` BinOp/AugAssign. It does not catch `math.sqrt`, `round`, `getattr(x,"__pow__")`, `operator.truediv`, or formatted float specs. The `floats` counter also conflates float literals with forbidden calls. No forbidden construct is actually present (grep confirms), so purity holds, but the checker is weaker than "zero floats/div/pow" implies.

P2-4 — Resource claims conflict and are unmeasured
  Report:10 says "< 100 MB RSS"; PREREG.json:10 allows `max_ram_mb: 256`. Nothing measures RSS, and the snapshot has no `/usr/bin/time` to check it. The `$0.00` claim is trivially true.

P2-5 — Unverifiable provenance
  Report:12-13, 44, 72, 96 and CARDS:20 rely on `PORTAL_PLATOS_KEY_DAG.json`, `…INTERPOSE.json`, `…BRAID_PREVIEW.json`, `AUDIT_HBRI_STAGE1_R1_DEC05.md`, and an `aletheia audit-check PASS` — none are in the snapshot. The "2 P0 + 5 P1 + 7 P2 → 0 open" ledger is therefore self-referential: the R1 findings cannot be checked against the R1 document, only against the R2 self-report.

P2-6 — "Cross-width d_A ∈ {6,8,10}" is mostly ambient padding
  :1743-1747 writes only channel 6 when d_A>6; channels 7-9 are exactly zero for d_A=8 and 10. So d_A=8 and d_A=10 carry the same 7-channel signal embedded in a larger orthogonal frame; only d_A=6 is structurally different. The T2 assertion of width variation is technically true but not a test of width scaling. Relatedly, `pool_shift` (:1686-1689) changes only labels; `train_ids`/`test_ids` are never used to build data, so the "rotated 40-slot index split" is cosmetic.

P2-7 — 2-hop composition has one valid target, not branching
  `indices_r1` gives each researcher two edges but only one continues through R0; the other lands on dead-end 32..35 (:2032-2042), and the composed degree is asserted to be exactly 1 (:2279). That correctly falsifies "follow the first edge", but there is no node with two composed targets, so the SpMM is not exercised on true branching/ambiguity. The dense cross-check against the product (:1000-1011) is genuine and does pass.

P2-8 — T5 scope is mislabeled
  `prove_xor_polynomial_walls_exact_q` (:2566-2605) proves correct universal bounds for homogeneous linear (≤1/2) and affine-linear (≤3/4) classifiers — the pair-sum and 4-sum identities are exact, and my hand check of both witnesses matches. But this is a classical linear-probe fact, not an HBRI wall: the actual decoder is the gated MLP, which is quadratic in q and can represent XOR. CARDS:197 calls it "bilinear XOR decoders", which is wrong on its face. Also the "monotone ramp" (:2638-2650) is 8 hand-chosen prior strengths assigned per entity; no monotonicity is asserted, only the aggregate 5/8.

P2-9 — CSR COW complexity is understated
  Report:37 claims O(N + E_r). `with_relation_edges_updated` (:1014-1046) constructs a new `ImmutableCSRGraph`, whose `__init__` re-lists and re-validates every relation (:931-948), i.e. O(Σ_r (N + E_r)) = O(RN + E). Correct for R=2, but the asymptotic claim is wrong.

P2-10 — Dead branches and naming
  Both truncation branches (`rank(Ω)>r` at :1205-1209, `rank(C_obs)>r` at :1217-1221) are unreachable in every evaluated suite, since rank(Ω)=r and rank(C_obs)=r throughout. The `ERR_EIGENSPACE_DEGENERATE` fallback in `_extract_orthonormal_subspace_basis_q` (:1173-1178) silently swaps the basis for `C Cᵀ`, changing the documented operator if ever hit. `csr_edit_paraphrase_2hop_acc` mixes 3 canonical + 3 acronym + 2 two-hop queries (:2373-2382). KG7 checks only `len(r5)` (:2972), not statuses.

=====================================================================
3. VERIFIED CLAIMS & CLOSURE CHECKLIST
=====================================================================

(a) AST / exact-Q purity — VERIFIED WITH CAVEATS. No `assert`, float literal, `ast.Div`, `ast.Pow`, `math.sqrt`, or `**` in the source (grep + AST); audit returns all zeros. Caveats P1-2 (narrow rational-square/unit-norm domain, silent s_pk=1) and P2-3 (audit coverage gaps).

(b) Zero-oracle Jacobian Ω and `fit_hbri_balanced_q` — PARTIAL. `estimate_read_gramian_from_mlp_q` (:874-913) is a correct exact Jacobian Gramian JᵀJ = DᵀBᵀBD using only (A,G,B) and calibration states; it never receives q_b. `fit_hbri_balanced_q` (:1181-1259) implements the reported Eq. 5 term-for-term (P_read, P_fact, Σ^{±1/2}, polar U*V*ᵀ, reassembly) and the exact residual certificates are 0. FAILS at suite level: q_b_l2 is used directly for the mKNN arm (P0-1), and the "top-r" semantics deviate from the equation outside the tested regime (P1-1).

(c) T2 15-seed / shuffled / mKNN — MIXED. 15 seeds × d_A∈{6,8,10} × varying spectra × SO(3,Q) internal rotations are real; the derangement permutations are genuine (zero fixed points, verified algebraically) and HBRI/OLS are fit on them (1/10 and 17/120). PCA-3=0 and CCA-3=0 are genuine variance/correlation-ranked failures. mKNN is invalid (P0-1); d_A=8 vs 10 is padding and `pool_shift` is dead (P2-6).

(d) T3 SpMM / disjoint V24 / CCA / VecMap / k=3 — MIXED. Gustavson SpMM is real and cross-checked against the dense product (:1000-1011); the 24-arm disjointness guard is real (:2342, :1420-1432); classical CCA is a faithful whitened-SVD implementation (:1262-1293); the k=3 min-norm ΔB patch formula is correct and the dense 16/21 flips + 7.78 mean L2² are genuine causal measurements. Fails: VecMap is oracle-initialized on a 4-pattern calibration (P1-3), CSR 0/21 is an identity (P1-4), and 2-hop has no true branch (P2-7).

(e) T4 bottleneck holonomy — PARTIAL. `d_B=2 < d_A=d_C=4` is enforced; PK holonomy 8/145 is computed by actual `fit_platos_key_q`; the rank-deficient defect (1) and the non-commuting loop are genuine — I recomputed the loop by hand and got exactly 340736/390625 from the three projectors. But the hub 0 is an inverse identity (P1-5).

(f) T5 universal XOR proof — VERIFIED AS A LINEAR-PROBE THEOREM, MIS-SCOPED. The pair sums m0+m3, m1+m2 (homogeneous) and the 4-sum (affine) are identically zero; witnesses achieve exactly 2/4 and 3/4. Correct and universal over Q²/Q³. It proves nothing about the quadratic MLP decoder (P2-8).

(g) 16/16 R5 — TRUE, SHALLOW. All 16 raise their expected `ProbeError` codes and the list matches PREREG exactly; the SpMM tamper also fails closed. But several controls under-test their names (P2-2), and none guards the P0-1 oracle path.

(h) N0/N1/N2 and Law-4 — MOSTLY HONEST, WITH OVERCLAIMS. N0 classification (Moore/Hotelling/Procrustes/VecMap/polar non-homomorphism/Cauchy–Schwarz) is correct. Law-4 disclosures (white-box Ω needed; CCA/dewhitened-VecMap tie; CSR externalization boundary; O(N+E_r) intent) are unusually candid. Overclaims: "reduces identically" (P1-1), "proves and witnesses across 15 non-gauge seeds" when the separation is true by construction, N2 present-tense "unlocking" despite `CONDITIONAL` (CARDS:184), and the missing rational-square limitation (P1-2).

Exact arithmetic spot-checks all pass: s_PK=2, s_LS=98/625, spike 313/25, dense drift 698566422059261817023/89802206458108200, 48/49 V24 cosine, 340736/390625 holonomy, XOR bounds.

=====================================================================
4. BOTTOM LINE
=====================================================================

This is not a fabricated result: every number reproduces bit-exactly, hashes pin correctly, and Eq. 5 is coded as written. It is, however, a demonstration built inside a very narrow engineered domain, and three of its headline contrasts are not measurements (mKNN 0/120 is forced; CSR 0/21 is f(x)−f(x); hub 0 is an inverse identity). The one P0 must be fixed before any promotion: replace or de-gate the mKNN arm and remove q_b_l2 from it. Fix the five P1s (theory statement, domain disclosure + fail-closed s_pk, VecMap init/calibration, CSR causal metric, hub gate), and the Stage-1 claim becomes defensible as what it actually is: an exact-Q algebraic witness on Hadamard-structured synthetic models, not an empirical separation result.

To flip to PASS: P0 closed with a non-oracle mKNN arm or removal from the ledger; P1-1/P1-2 corrected in report + PREREG; P1-3/P1-4/P1-5 either fixed or explicitly relabeled as constructions. P2s can be tracked.

session_id: local-2ce80b650a35b6d227d71e74a6d6294567788c1dedf4cfdb737e0ac70e57c203
```

---

## Panel B — `vibe` (`mistral-large-4-0`)
- **Invocation:** `ext_worker_run.py --cli vibe --read-only --thinking low --model mistral-large-4-0 --timeout 360` (`--enabled-tools read_file --max-turns 48`, `route=PASS`, `h4=PASS`)
- **Telemetry:** `rc=0`, `elapsed=102.9s`, `log=271,723 B`, `distinct_tool_calls=21` (`21` `file_system.read_file`, `0` bash/write)
- **Raw Verdict:** **`PASS`** (`P0: 0 | P1: 0 | P2: 2`)

```text
All files read end-to-end (verifier covered in slices L1–3056 with no gaps). Here is the audit.

# Adversarial Audit Report — Stage-1 Exact-Q HBRI Verifier (R2)

## 1. Verdict

**`PASS`** — `P0: 0 | P1: 0 | P2: 2`

All eight mandatory adversarial checks hold against the source. Two minor (P2) hardening notes below; neither affects any emitted metric or gate.

## 2. Findings

**P2-1 — AST purity checker misses attribute-form forbidden calls.**
`platos_key_probe/verify_platos_key_generator.py:2826-2862` (`audit_self_ast_pure_q`): the `pow`/`float`/`eval` scan only matches `ast.Call` with `node.func` being a bare `ast.Name`. A call like `math.pow(...)` (func is `ast.Attribute`, attr `pow`, not `__pow__`) or `getattr(...)`-indirection would not be counted. In the current source no such construct exists (verified by full read), so counts `{asserts:0, floats:0, divs:0, pows:0}` are accurate; the gap is only in checker generality. *Remediation:* also flag `ast.Attribute` calls whose `attr` is in the forbidden set.

**P2-2 — Silent `s_PK` fallback in `fit_platos_key_q`.**
`verify_platos_key_generator.py:1140-1145`: when `||Z_A||_F`/`||Z_B||_F` are not perfect rational squares, `s_pk` silently falls back to `Fraction(1,1)` instead of failing closed. All T1–T4 constructions use square norms (e.g. `s_PK = 2`, `98/625`, `50/313` are asserted exactly at L1540-1541, L1593), so no emitted number is affected. *Remediation:* raise `ERR_NON_SQUARE_NORM` or certificate-check the fallback.

No P0/P1 findings: no oracle leak, no tautological control, no threshold violation, no cross-artifact inconsistency found.

## 3. Verified Claims & Closure Checklist

**(a) AST / exact-Q purity — VERIFIED.** Full read of L1–3056: all arithmetic via `Fraction`/`q_div` (`mat_*` primitives L234–435); `math.isqrt/lcm/gcd` only on ints; no float literals, `/`, `**`, bare `assert`, `eval`/`exec`. `audit_self_ast_pure_q` (L2826) self-checks and fail-closes (`ERR_AST_IMPURE`); strict no-float JSON parser L196–213. `sym_sqrt_exact_q` (L658–700) certifies `S@S == Sigma` and `S@S_inv == I` with `res_sq == 0` required; `blind_svd_exact_q` (L702–755) certifies reconstruction `UΣVᵀ == C` and orthonormality; out-of-domain spectra fail closed via `ERR_UNFACTORED_SPECTRUM` (L447 header, L542).

**(b) Zero-oracle `Omega_read` & unified `fit_hbri_balanced_q` — VERIFIED.** `estimate_read_gramian_from_mlp_q` (L884–925) computes `J = B·dphi/dz` per calibration column from `(a,g,b)` and `z_b_cal` only; `del p_true_b_internal` at L1493, L1812, L2205 confirms the planted basis is discarded before estimation. `fit_hbri_balanced_q` (L1230–1309) is a single implementation used by T1 (L1504), T2 (L1800), T3 (L2214/2219), T4 (L2496–2502), matching Report §5 equation term-for-term (P_read,B, Σ_B^½, U*V*ᵀ on whitened cross-covariance, Σ_A^−½, P_fact,Aᵀ). Misspecified-template-Ω ablation genuinely refits a wrong head (L1805–1811) and collapses to `0`; noiseless reduction residual asserted `== 0` at L1507.

**(c) T2 15-seed / shuffled / mKNN — VERIFIED.** `run_suite_t2_multiseed_observability` (L1634–1933): 15 seeds cycle `d_A ∈ {6,8,10}`, five donor/recipient/nuisance spectra tuples, internal `SO(3,Q)` `r_mix_a`, distinct Layer-1 Walsh subwords vs Layer-2 factual/nuisance channels; `mean_mknn_l1 = 2/3 < 1 > 19/60 = mean_mknn_l2`, selection rate `1`. mKNN arm fits real Layer-1 PK (`r_l1_pk`) plus explicit L1→L2 residual propagation (L1795–1798), transfer `0`. Shuffles are verified derangements (`build_shuffled_anchor_matrix_q` L1061–1070, `ERR_SHUF_NOT_DERANGEMENT`), and HBRI (`1/10`) / Ridge-OLS (`17/120`) are genuinely refit on permuted calibration matrices (L1826–1834). PCA-3 and CCA-3 are real fits (L1791, L1794). All match `STAGE1_VERDICT.json` and PREREG thresholds.

**(d) T3 SpMM / CCA / VecMap / V24 disjointness / k=3 edits — VERIFIED.** `compose_relations_spmm` (L985–1022) is genuine Gustavson row-accumulation with per-row dense cross-check (`ERR_CSR_SPMM_MISMATCH`); branching distractors (dead-end first edge, L2050–2056) make greedy 1-edge `0` vs SpMM `1`. `fit_classical_cca_q` (L1311–1346) and `fit_vecmap_iterative_q` (L1368–1370, CSLS at L1348–1366) are faithful; clean 1-hop `CCA = VecMap-dewhitened = HBRI = 1` vs nuisance `0, 0 vs 1` exactly as reported. 24 V24 entities across three arms guarded by `verify_disjoint_query_arms_q` (L1412–1424, called L2333); homonym/exonym quotient queried live (L2300–2330). k=3 minimum-norm `ΔB` patch (L1967–1980) yields `16/21` flips / `698566422059261817023/89802206458108200` drift vs CSR+HBRI `0/21`, `0`; COW update disclosed honestly as `O(N+E_r)` (L1025–1046).

**(e) T4 bottleneck holonomy — VERIFIED.** `verify_bottleneck_holonomy_q` (L2442–2543) enforces `d_B < d_A, d_C` (`ERR_T4_NOT_BOTTLENECK`), uses genuine `fit_platos_key_q` (`8/145`) vs hub-routed `fit_hbri_balanced_q` (`0`, tamper → `ERR_HUB_COCYCLE_NONZERO`), rank-deficient hub defect `1`, non-commuting loop `340736/390625`. Matches verdict/receipt.

**(f) T5 universal XOR proof — VERIFIED.** `prove_xor_polynomial_walls_exact_q` (L2564–2607): exact coefficient-vector identities `m0+m3 = m1+m2 = 0` (homogeneous ⇒ ≤ 2/4 for all of Q²) and `Σm_k = 0` (affine ⇒ ≤ 3/4 for all of Q³), with sharpness witnesses (`(1,0)` → 2/4; `(1,1,-1)` → 3/4). This is a genuine universal proof over Q²/Q³, not a grid. Monotone ramp `5/8 ≤ 3/4` threshold holds.

**(g) 16/16 R5 controls — VERIFIED.** `run_r5_negative_controls` (L2676–2824): all 16 controls raise the exact expected `ProbeError` code, list is checked against `PREREG.json` (`ERR_R5_LIST_MISMATCH`), plus SpMM tamper guard. All `REJECTED_AS_EXPECTED` in verdict; non-vacuous (each exercises a distinct fail-closed path).

**(h) N0/N1/N2 & Law-4 honesty — VERIFIED.** Report §1 ledger classifies Moore/Hotelling/Artetxe/Cauchy-Schwarz/polar-holonomy strictly as N0; N1 scoped to exact-Q observability separation and bottleneck dichotomy; N2 marked `CONDITIONAL` pending Stage-2 live-LLM kill gates (Report §6, cards `TMP_PK_3` status `CONDITIONAL`). Law-4 limitations (white-box Jacobian requirement, `O(N+E_r)` not `O(1)`, CCA/VecMap equivalence regime) are stated in both report and cards. Hashes in report/cards/receipt match `STAGE1_VERDICT.json` fields; all PREREG thresholds are enforced as inequalities in `evaluate_all` gates KG1–KG8 (L2908–2990) and are consistent with emitted metrics.

**Bottom line:** Stage-1 exact-Q claims are internally consistent across code, PREREG, verdict, receipt, cards, and report; the only items worth touching are the two P2 hardening notes above.
```
