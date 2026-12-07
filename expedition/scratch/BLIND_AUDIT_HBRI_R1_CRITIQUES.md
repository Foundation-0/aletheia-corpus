# Blinded External Panel Critiques — `HBRI` Fundamental Generator & Stage-1 Probe (`R1`)

- **Date (UTC):** `2026-12-05`
- **Directive:** `council-hbri-r1` (`#6696`, `SOP-11` / `H4` Strict Zero-Claude Tier-P1 Pareto Panel, `$0.00` CPU-only)
- **Blinded Prompts:** `prompt_hermes.md` (`4,067 B`, `sha256:381127a9502953e0ede2c8f8cb66637211ddd04336465bbb83c6121a96171108`) & `prompt_vibe.md` (`4,032 B`, `sha256:a8225ccb7f2ac740092c322d0254deff6a42972a5b7edd8069907d3695baa042`; zero vendor/model/tier/CLI/prior-verdict mentions)
- **Snapshot:** `$HOME/.cache/aletheia-snaps/hbri_r1_audit/snap/` (`chmod 0555`/`0444`, `PORTAL_PLATOS_KEY_REPORT.md` `c4788e9c`, `verify_platos_key_generator.py` `c4f08633`, `STAGE1_RECEIPT.md` `213158b2`, `CARDS_PORTAL_PLATOS_KEY.json` `8438d08b`; deleted post-verdict with `SNAP_GONE=1`)

---

## 1. Panel A (`hermes` — `deepseek/deepseek-v4.1-flash-1017`, `263.8s`, `rc=0`)

- **Command:** `PYTHONDONTWRITEBYTECODE=1 python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli hermes --read-only --model deepseek/deepseek-v4.1-flash-1017 --cwd .../snap --prompt .../prompt_hermes.md --log .../hermes.log --timeout 600`
- **Routing / H4 Gate:** `route=PASS h4=PASS`
- **Log Telemetry:** `17,995 B`, `120` lines (`sha256:e8b17e107b889dcbbad8b508db868058a56b6cc8a2607c0465abbdda40b76f20`)
- **Raw Verdict:** `REVISE_STAGE1` (`P0: 2 | P1: 7 | P2: 13`)

````markdown
OVERALL VERDICT: REVISE_STAGE1

Method note: all four files were read in full (14 + 139 + 237 + 1754 lines). The session is read-only and this harness blocks code execution (`python3 -c` and `execute_code` both refused), so no suite was re-run. Arithmetic below was re-derived analytically from the source; provenance was checked with sha256sum.

Provenance check that did pass: sha256(verify_platos_key_generator.py) = c4f086337b6467bbddb2d3e2ed30b4d40ac0c23048d458d690892865c9d4ee74, exactly matching STAGE1_RECEIPT.md L5. PREREG.json and STAGE1_VERDICT.json are not in the directory, so the receipt's prereg hash (L4) and payload hash (L6) cannot be checked and `evaluate_all()` cannot run at all here (it opens PREREG_PATH at L1619).

What genuinely survives (so the review is not one-sided):
  - The T1 scale arithmetic is exact and correct: ||Z_A||=4*25=100, ||Z_B||=4*50=200 -> s_PK=2; cross sum 16*98=1568 -> s_LS=98/625; 25^2+312^2=313^2 so 200/1252=50/313.
  - T4's 8/145 is correct: the defect matrix is [[18,16],[-16,18]]/145, Frobenius^2 = 1160/2025? no - 1160/21025 = 8/145.
  - The T3 anisotropic-scale point is real and non-trivial: one scalar s cannot reproduce per-axis ratios (9, 2, 1/6), and the naive map really does misdecode (5/8). That is a legitimate existence counterexample to "one rotation away".
  - The exact-Q machinery is fail-closed (wrong spectra raise rather than silently return), there are no asserts, no float literals, no `/` or `**` operators, and the 10 R5 controls are genuine domain-valid paths.
  - T5 records its own walls honestly in structure (though see P2).

P0 - CRITICAL / BLOCKING

P0-1. T3's "2-hop composition" and "dark-memory unlock" are the *same single 1-hop computation*; three headline metrics are one number by construction.
  File: verify_platos_key_generator.py L1278, L1290-1293, L1295, L1319-1321.
    L1278: "g_vec = [gamma_test[r][idx] for r in range(3)]"
    L1290-1293: "country_nodes = graph.traverse_1hop(leader_node, 0)" ... "country_offset = country_nodes[0] - 8" ... "g_country_vec = [gamma_test[r][country_offset] for r in range(3)]"
    L1319-1321: "resolved_country = graph.traverse_1hop(resolved_leader, 0)[0] - 8" ... "q_unlocked = mat_vec_q(t_hbri, [gamma_test[r][resolved_country] for r in range(3)])"
  Because resolve_mention("leader_i","*")=i (L1181) and indices_r0=[8+i] (L1175), country_offset == resolved_country == idx. All three arms therefore evaluate the identical vector gamma_test[:,idx] through the identical t_hbri with the identical ctx_bias (L1277), so hbri_1hop_hits == hbri_2hop_hits == dark_hbri_hits necessarily.
  Additionally L1295 "csr_exact_2hop = graph.traverse_2hop(leader_node, 0, 1)[0]" is compared against expected_tier=(idx*3+1)%8 (L1275), which is exactly how indices_r1 was built (L1177) - a tautological self-check.
  No composed operator A_r2 . A_r1 is ever applied anywhere in T3.
  Impact: report L37 "8/8 = 100% 2-hop composition (0 donor LLM needed!)" and L130 "execute exact deterministic multi-hop traversals (A_{r_h}...A_{r_1})" have no independent witness; Stage-2 kill gate 3 (report L139) is built on an untested claim. Also "dark-memory unlock" is not unlocking B's dark memory - it bypasses B's encoder entirely through a dict lookup.

P0-2. The "single Fundamental Generator" is two different estimators; the paper's equation is implemented only in T3, and the dense arm is handed an oracle read subspace.
  Report L107 defines T_HBRI = P_read,B Sigma_B,r^{1/2} U* V*^T Sigma_A,r^{-1/2} P_fact,A^T with the whitened Hankel factorization.
  Code for the dense arm used by T1 and by the T2 120/120 headline, L773-797: "z_b_obs = mat_mul_q(omega_read_b, z_b)"; "p_b_obs, _ = blind_pca_top_k_q(z_b_obs, rank_k)"; "z_b_red = mat_mul_q(mat_transpose_q(p_b_obs), z_b)"; "r_hbri = mat_mul_q(mat_mul_q(p_b_obs, u_k), mat_transpose_q(v_k))". There is no Sigma^{1/2} balancing, no whitening, no P_fact,A. It is observability-projected rank-k Procrustes with a norm-ratio scale.
  Only L800-827 (T3) implements the re-colored form: "g_white = mat_mul_q(inv_std_g, ...)", "core = mat_mul_q(mat_mul_q(std_b_mat, r_w), inv_std_g)".
  The oracle: L1074 "p_read_b = [[q_b_l2[r][c] for c in range(3)] for r in range(8)]" builds Omega_read from the true generative rotation's first three columns (same at L785, L1221, L1412). Omega_read is never estimated from any Jacobian or weight matrix, contrary to the definition at report L103 "Omega_read,m = E[J^T J]". The mKNN and PCA-3 baselines receive no equivalent oracle, and there is no misspecified-Omega ablation.
  Impact: the central unification claim ("T_HBRI reduces identically to Plato's Key", report L108) is never witnessed numerically, and the 120/120-vs-0/120 separation is an oracle-conditioned comparison, not a like-for-like estimator comparison. This is the load-bearing result of the report.

P1 - MATERIAL FLAW / TAUTOLOGY / DISCREPANCY

P1-1. T2's mKNN arm is hard-zeroed, and the "shuffled" control is a second random rotation.
  File L1131-1137:
    "# 1. mKNN selected Layer 1 -> ... overwrites L1 patch before L2 read"
    "if mknn_l1 > mknn_l2: q_mknn = [Fraction(0, 1) for _ in range(8)]"
  Setting the query to zero guarantees 0/120 (all scores 0, bias picks recip_j != donor_i). This is not a simulation of layer-selection damage; it is a hard mask.
  L1082-1087: "z_a_shuf = [[z_a_l2[r][(j + 1) % 16] ...]]" then "cross_shuf = mat_mul_q(...)" then "r_shuf = random_cayley_so_q(8, 6000 + offset)" and L1087 "_ = cross_shuf  # paired-mismatch reference". The shuffled-Procrustes map is computed and thrown away; the reported "shuffled" arm (L1153-1155, "q_shf = ... r_shuf") is a second iid random rotation, statistically identical to r_rand.
  Impact: receipt L11 "vs random 13/120, shuffled 7/60" and report L34 present two independent controls where only one exists; 13/120 and 14/120 are both chance.
  Also L1048-1056 gives A and B the identical lexical channel matrix ch_lex, so mknn_l1 = 1 exactly for every seed; the "mKNN selects shallow Layer 1" rate (reported as 1) is forced by construction.

P1-2. T4's "0/1 HBRI hub holonomy" is an algebraic identity of invertible linear maps, not HBRI, and its premise contradicts the report's motivating geometry.
  File L1388-1397:
    "# Canonical Hub H_S = I_2: T_{m <- H} = Z_m, T_{H <- m} = Z_m^(-1)"
    "t_b_from_a = mat_mul_q(z_b, mat_inv_q(z_a))"
    "t_c_from_b = mat_mul_q(z_c, mat_inv_q(z_b))"
    "t_c_from_a = mat_mul_q(z_c, mat_inv_q(z_a))"
  Chaining gives Z_c Z_b^{-1} Z_b Z_a^{-1} = Z_c Z_a^{-1} identically. Zero holonomy is a group law, not a property of the proposed generator.
  It also requires square full-rank models (mat_inv_q at L317-339), while CARDS L34 motivates the defect precisely with "narrower intermediate width d_B < d_A", where the inverse does not exist and the hub would need pseudo-inverses - and holonomy need not vanish.
  Impact: report L36 and L121 "whereas anchoring to a Canonical Relational Hub gives exact 0/1 holonomy in O(M) fits" is a category error (the hub map is never the HBRI estimator used in T1-T3).

P1-3. T3's transactional-edit contrast is definitional (8 repeated reads vs 3 hand-picked orthogonal queries).
  File L1325-1341:
    "edited_graph = graph.with_transactional_edge_replace(0, 0, 9)"
    "for _ in range(8): if edited_graph.traverse_1hop(0, 0)[0] == 8: csr_edit_leaks += 1"
    "v_edit = [Fraction(1,1), ...]" ; "q_adv = [Fraction(1,1) if c == orth_idx else ... for c in range(4)]" ; "delta_response = vec_dot_q(v_edit, q_adv)"
  The eight CSR "perturbations" are eight identical reads of the array that was just written; the rank-1 "leak" queries are exactly the three basis vectors orthogonal to v_edit=e_0, so the dot product is 0 by construction.
  Impact: report L37 and card L121 "0/8 nullspace reversion vs 3/3 rank-1 weight nullspace leak" measures nothing about retention, interference, or adversarial recovery; it restates array-write determinism and rank-nullity.

P1-4. No whitened-Procrustes / CCA / vecmap baseline in T3 - the only losing baseline is the strawman.
  File L1225: "r_naive, s_naive, _ = fit_platos_key_q(gamma_g_cal, z_b_cal)" (unwhitened orthogonal Procrustes + Frobenius scale).
  T_HBRI as implemented is exactly the CCA/whitened-Procrustes map (whiten both sides, orthogonal Procrustes, rescale). The report itself cites vecmap whitened rotation as a known baseline at L54 ("vecmap whitened rotation ... beat s_PK R in only 7% of pairs").
  Impact: T3's 5/8 -> 8/8 demonstrates "whitening beats no whitening", which is prior art, not a new generator. Stage-2 gate 2 (report L139) compares against naive isotropic CSR Procrustes only, so it can be passed by plain whitening.

P1-5. Novelty ledger overclaims N1; the two "theorems" are classical and the "Hankel" framing is never operationalized.
  CARDS L41 and L43 tag "N1 scale/outlier/cocycle theorems" and "novel ... exact 8/145 holonomy proof"; report L109 calls T1a a theorem.
  T1a (s_LS <= s_PK) is von Neumann/Cauchy-Schwarz: tr(Sigma) <= ||Z_B||_F ||Z_A||_F. T4 is a 2x2 counterexample to polar(Y)polar(X)=polar(YX) - a known non-homomorphism of the polar factor. The re-colored map is CCA. Kalman-Ho-Moore is cited (report L101) but no Hankel matrix, Lyapunov solve, or balanced truncation is computed anywhere in the 1754 lines.
  Impact: defensible labels are N0 for T1a/T4 and N2 for the observability-projected CSR application. The "game changing" claim (report L7-8) is not supported by N1 content.

P1-6. Gate integrity is unverifiable: PREREG.json and STAGE1_VERDICT.json are absent, and KG5 is equality-to-output.
  File L1619-1623 reads PREREG_PATH; L1664-1666: "q_from_str(t4['pk_cocycle_holonomy_frob_sq_q'], ...) == q_from_str(thr['t4_pk_holonomy_exact_q'], ...)".
  An equality gate is meaningful only if the threshold was fixed before the run. The receipt's prereg hash (L4) and payload hash (L6) cannot be checked against any supplied file, and the claimed "3x -I bit-exact 4963a91e..." (report L18, L136) is unattested. The verifier hash does match, so the script is the attested one - the inputs/outputs are not.
  Impact: "overall_pass = True / 8/8 kill gates" is an assertion in a Markdown file, not an auditable result.

P1-7. T2's "15 seeds" is gauge resampling, not statistical evidence.
  File L1041-1046 varies only the four Cayley rotations per offset; the channel matrices, test vectors, noise model, and rank are fixed. HBRI's 120/120 is analytic (the query reduces to the stored whitened key up to scale), so there is no variance to estimate.
  CARDS L74/L129/L189 tag evidence as "BLIND_15_SEED", which implies empirical validation that does not exist.
  Also L1007-1009 "check_disjoint_splits(train_ids=list(range(16)), test_ids=list(range(16,24)))" checks integer label ranges that are never used as indices into the data; the real split is by column construction. Cosmetic control.

P2 - MINOR / HARDENING

  - "200x" outlier is implemented as 12.5x. L963-965 comment "modeling P0rt 200x norm spike" but weights go 24 -> 312 (13x per-channel; ||Z_A|| 100 -> 1252, i.e. 12.5x). Report L35 repeats the 200x framing.
  - T1's clean margin is hand-tuned: L953/L982 use bias=1 while L948 says "use bias=2"; self-score (2*5)^2+4*(2*5) over 8 = 45/8 = 5.625 vs best wrong 4 + 1 = 5. A bias of 1.5 would flip the headline. The mechanism is pure scalar attenuation of a degree-2 kernel: the outlier channel (H row 8) is orthogonal to rows 1-3, so R_pk is unchanged (rank 3, V spans the factual subspace) and only s_PK shrinks. Accurate as stated ("Frobenius scale corrupted by read-null mass") but not a subspace failure.
  - "O(1) transactional updates" (CARDS L121, report L115) vs L717-733: the method deep-copies every indptr and indices list per edit, i.e. O(N+E). "Immutable" is fine; "O(1)" is false.
  - AST checker is narrow. L1583 "isinstance(node, (ast.Div, ast.FloorDiv)) and isinstance(node, ast.Div)" never counts FloorDiv; an AugAssign with Pow would be booked as "divs" (L1587-1588); no scan for pow(), Decimal, numpy, or Fraction.__truediv__. The claimed counts (0/0/0/0) are nevertheless true for this file by inspection: no assert statements, no float literals, no `/` or `**`; the only `//` are on ints (L466, L473, L496-497).
  - "Blind SVD" is not general. L448-484 requires an integer charpoly, integer perfect-square eigenvalues, and 1-dimensional eigenspaces; L126-133 and L1354-1368 require perfect-square rational radicands. Generic rational data raises ERR_NON_SQUARE_Q / ERR_EIGENSPACE_DEGENERATE. Fail-closed is good, but L390 "100% Blind Data-Only Exact-Q Symmetric Eigen / SVD Solver" overstates generality; the constructions are Diophantine-tuned (comment L1011 "Diophantine Pythagorean spectra").
  - T5b is a 25-point grid (L1459-1460, w1,w2 in {-2..2}), not a proof. The <=1/2 bound is true (XOR is not linearly separable) but the code does not establish it for arbitrary rational weights.
  - T5a's 1/2 is hard-coded by the alternating bias: L1442 "strong_mag = Fraction(1,1) if (idx % 2 == 0) else Fraction(10,1)" produces exactly 4/8 by design. Disclosed in the comment, but it is an illustration, not a measurement.
  - Homonym disambiguation is decorative: L1185-1186 register ("mercury","planet")/("mercury","element") but every lookup uses the "*" wildcard (L1181-1183), and resolve_mention's wildcard branch (L698-700) would shadow them if a wildcard existed.
  - L1498 contains dead code: "mat_eye_q(2) + mat_zeros_q(0, 2) if False else [...]". Harmless but it is a dimension error waiting for a refactor.
  - L1012-1024 is a stream-of-consciousness comment block with "wait:" and self-corrections; L1024 says "priv (8,10)" while L1025-1026 use 11/13. Documentation drift consistent with the L948/L953 mismatch.
  - Report L34 conflates PCA-16 (external, 4%) with the probe's PCA-3 ("0/120 in T2 PCA-3"); the probe never fits k=16.
  - KG6 (L1668-1671) does not gate placeholder==1; KG4 (L1656-1663) does not gate dark_memory_own==1/4 though the receipt cites it. Reported values can drift without failing a gate.
  - CARDS ev_num/cost_num/deadline_priority (e.g. L69-73, L185-189) are unverifiable scoring assertions; card 3 status "VERIFIED" (L138) should read "VERIFIED_TOY_CONSTRUCTION".

VERIFICATION MATRIX

  Item            Ruling  Basis
  T1              WARN    s_PK=2, s_LS=98/625, outlier 50/313 all exact and consistent; but the "collapse" is only scalar attenuation of a quadratic kernel (R unchanged), the outlier is 12.5x not 200x, and the margin is tuned (5.625 vs 5.0 at bias 1).
  T2              FAIL    Oracle Omega_read handed to HBRI only; dense "HBRI" is not the stated T_HBRI; mKNN arm hard-zeroed (L1133); "shuffled" control is a second random rotation with cross_shuf discarded (L1086-1087); mKNN=1 at L1 is forced by shared ch_lex.
  T3              FAIL    2-hop and dark-memory arms reduce to the identical 1-hop vector (L1278/L1293/L1321); csr_exact_2hop is tautological (L1295); edit-leak test is definitional (L1329-1341); no whitened/CCA baseline; "O(1)" edit is O(N+E).
  T4              WARN    8/145 independently reproduced and exact; but the "0" is the group identity Z_c Z_a^{-1}, not HBRI, and requires square invertible models that contradict the d_B<d_A motivating case.
  T5              WARN    Walls are honestly disclosed and the XOR bound is true; the 1/2 conflict is hard-coded by alternating bias and the XOR evidence is a 25-point grid, not a proof.
  R5 (10/10)      PASS    All ten fail through genuine domain-valid paths (skew check, zero-norm, split overlap, indptr monotonicity, OOB index, unresolved homonym, quarantine, host-path, tamper, missing prereg key). One dead expression at L1498; several are pure argument guards rather than scientific mutations.
  AST / Exact-Q   PASS    No asserts, no float literals, no `/`, no `**`; only integer `//`. Exact Fraction SVD/PCA/polar/MLP/CSR are fail-closed and correct on the constructed spectra. Caveat: the solver is not general (integer/simple spectra only) and the AST checker is narrow.
  Novelty/Stage-2 FAIL    T1a and T4 are N0 classical results; re-coloring is CCA/whitened Procrustes; no Hankel operator is ever built. Stage-2 as specified can be passed by plain whitening and rests on an oracle Omega.

Stage-2 blockers (concrete)
  1. Omega_read must be estimated (Jacobian/readout Gram), with a misspecified-Omega ablation (random subspace, PCA-of-readout, k=1..16) showing graceful, not cliff-edge, degradation. Every headline number currently assumes the exact subspace.
  2. No noise model. The re-coloring divides by sigma_G; with real 18x-1000x Zipf tails sigma_min -> 0 and whitening amplifies estimation noise. T3 uses sigma_G=(24,12,8), all O(1), noiseless.
  3. Rank is 3, not 32 or 256; no rank sweep, no conditioning analysis, no capacity/interference budget for the single placeholder slot. T5 models the slot as an additive logit bias, not a KV injection.
  4. No test that composes relational operators (A_r2 . A_r1); only CSR traversal plus one map application. Stage-2 gate 3 cannot be evaluated until that composition exists.
  5. No per-relation or tail-frequency stratification; the two relations are hand-coded permutations.
  6. Baseline set must include vecmap/CCA/whitened Procrustes and ridge; otherwise the +10 pp gates are passable by prior art.

Recommended minimum for a Stage-1 revision: implement report L107 literally in the dense arm (or restate the dense estimator as observability-projected Procrustes); relabel the T4 hub as an exact group cocycle and handle d_B < d_A; replace T3's 2-hop and dark-memory arms with genuinely distinct computations (disjoint country index, composed operators); replace the edit-leak contrast with retention and adversarial-recovery measurements; add the whitened baseline; and ship PREREG.json plus STAGE1_VERDICT.json so the hashes and gates are auditable.

session_id: local-8990afe82b7fd483626a6ab3cc75ee6da7a81a609e0280f546792d4fb66ccf5d
````

---

## 2. Panel B (`vibe` — `mistral-large-4-0`, `83.8s`, `rc=0`)

- **Command:** `PYTHONDONTWRITEBYTECODE=1 python3 -I -B $HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py --cli vibe --read-only --thinking low --model mistral-large-4-0 --cwd .../snap --prompt .../prompt_vibe.md --log .../vibe.log --timeout 360`
- **Routing / H4 Gate:** `route=PASS h4=PASS`
- **Log Telemetry:** `158,144 B` raw JSON (`sha256:2848a910ec807d0385a6eaf4d9d9e1f455aaa9c20498eba562c79d18f312270f`), `3` assistant turns, `8/8` `file_system.read_file` tool calls (`0` bash/write), `5,827 B` extracted (`sha256:a934f541a55993cb3069f22c434c64cbc6f968f18edf45e9ccc28a2043ad14`)
- **Raw Verdict:** `REVISE_STAGE1` (`P0: 0 | P1: 4 | P2: 5`)

````markdown
All four files are now fully read (1754-line verifier in 5 slices). Audit complete — findings below.

---

## Overall Verdict: `REVISE_STAGE1`

The probe is internally consistent and its exact-Q/fail-closed machinery (R5, AST purity, no-float discipline) is genuine. But the central "Fundamental Generator" unification is witnessed only by hand-rigged toy instances, several witnesses are partially circular, and there are concrete prose↔code mismatches. Stage-1 empirical claims about real LLMs remain untested (as the report itself admits).

## Severity-Ranked Findings

### P1 — material flaws / discrepancies

1. **T2 "shuffled" null control never uses shuffled data** — `verify_platos_key_generator.py:1103-1107`: `cross_shuf` is computed from column-permuted `z_a_l2`, then discarded via `_ = cross_shuf`; the actual "shuffled" control applies a *second independent random Cayley rotation* (`r_shuf = random_cayley_so_q(8, 6000 + offset)`). So `null_shuffled_acc_q` is a duplicate random control, not a paired-mismatch control. Impact: the receipt's "shuffled `7/60`" is not measuring what it claims.
2. **Receipt/report denominator mismatch for the shuffled control** — `STAGE1_RECEIPT.md` L9 and `PORTAL_PLATOS_KEY_REPORT.md` L40 state "shuffled `7/60`", but the code (`verify_platos_key_generator.py:1176`) computes `Fraction(null_shuf_hits, total_trials)` with `total_trials = 15 seeds × 8 = 120`. The published fraction cannot be reproduced from the code as written.
3. **Circular definition of the Read Gramian** — in T1 (`L941-943`), T2 (`L1075-1077`), T3 (`L1235-1237`), T5 (`L1417-1419`), `omega_read_b` is built *from the ground-truth factual columns of Q_B itself* (`p_read_b = [[q_b[r][c] for c in range(3)]...]`), and the test keys live in exactly that subspace. HBRI's 100% recall is therefore guaranteed by construction: the probe demonstrates that projecting through the true signal subspace works, not that `Ω_read = E[J^T J]` can be *estimated* from data. The report's "Fundamental Theorem" (REPORT L113-116) generalizes from this setup.
4. **Hardcoded Pythagorean rigging presented as theorems** — T1 comments (`L893-899, L933-936`) literally contain the scratch-work ("wait: 49 + 576 = 625…", "312… since 25² + 312² = 313²!!") showing `s_PK = 2`, `s_LS = 98/625`, `50/313` are reverse-engineered constants. These are valid *counterexamples/witnesses*, but the report's "Theorem T1a" (L118) and the executive claims (L39-46) state them as general laws (`s_LS = ρ·s_PK < s_PK` "under uncorrelated write noise") without a general proof — only a single 3-channel instance.

### P2 — minor / hardening

5. **"100% Blind SVD" overclaims generality** — `blind_svd_exact_q`/`positive_int_eigenvalues_from_charpoly` (`L446-480`) only handle *integer perfect-square* spectra and fail closed (`ERR_UNFACTORED_SPECTRUM`) otherwise. Fine for the probe; misleading in the docstring (L389).
6. **T2 mKNN-transfer = 0 is hardcoded** — when `mknn_l1 > mknn_l2`, the "Layer-1 patch" is modeled as the zero vector (`L1131-1132`), which trivially decodes to the biased wrong entity. The 0/120 is a modeling assumption (total overwrite), not a measured collapse.
7. **T5b XOR wall is a finite grid search** (`L1455-1466`, `w1,w2 ∈ {-2..2}`), not a proof over all rationals — though the ≤ 1/2 bound is in fact true for XOR, so impact is low.
8. **AST div-check redundancy** (`L1560`: `isinstance(node, (ast.Div, ast.FloorDiv)) and isinstance(node, ast.Div)`) is clumsy but sound; `AugAssign` with `Pow` increments the `divs` counter, still fail-closed.
9. **Novelty (N0/N1)**: prior-art accounting is honest (Mikolov/Xing/Schönemann/MUSE/Dr. Frankenstein/vecmap explicitly cited, REPORT L58-64). However `T_HBRI` is essentially whitened Procrustes (Σ_B^{1/2}…Σ_G^{-1/2} + polar factor) — closely related to vecmap-style whitening the report itself cites — so the "fundamental generator" novelty rests on the CSR-bridge packaging and exact-Q witnesses, not on a new estimator. Stage-2 gaps: no procedure for estimating Ω_read from a real model, no treatment of non-square intermediate widths, kill gates reference `PCA-32` while the probe only tests rank-3.

## Verification Matrix

| Item | Ruling | Notes |
|---|---|---|
| T1 (s_PK=2 > 98/625; 50/313 outlier; s_HBRI=2) | WARN | Exact and internally consistent, but hand-rigged single instance; circular Ω_read (Finding 3, 4) |
| T2 (15-seed, 120 swaps) | WARN | HBRI 120/120 credible; shuffled control is a duplicate random control + denominator mismatch (Findings 1, 2); mKNN-0 hardcoded (Finding 6) |
| T3 (18x Zipf 5/8 vs 1; 2-hop; dark memory; edit leakage) | WARN | Exact witnesses valid; toy 16-node graph; dark-memory "1/4 native" consistent |
| T4 (8/145 vs 0 holonomy) | PASS | Exact rational cocycle counterexample; tamper detection works (R5 #9) |
| T5 (1/2 conflict bypass; 1/2 XOR wall) | PASS | Honest sharpness walls correctly recorded; XOR via grid search (Finding 7) |
| R5 (10/10 fail-closed) | PASS | All 10 controls hit genuine domain-valid paths with expected codes; no stubs/self-throws |
| AST / Exact-Q purity | PASS | No bare asserts, no float literals, no ast.Div/ast.Pow; `q_div`/`q_isqrt_exact` used throughout; strict no-follow JSON/UTF-8 I/O |
| Novelty / Stage-2 readiness | WARN | N0 honest, but HBRI ≈ whitened Procrustes + hub; Ω_read estimation unspecified; Stage-2 LLM gates untested (Finding 9) |

**Bottom line:** keep the exact-Q verifier and R5/AST machinery; revise before Stage-2 by (a) implementing a genuine shuffled-pairing control and fixing the 7/60 vs /120 discrepancy, (b) specifying how Ω_read is estimated from real model Jacobians rather than defined as ground truth, and (c) downgrading "theorem" language for single-instance witnesses to "exact witness" language.
````
