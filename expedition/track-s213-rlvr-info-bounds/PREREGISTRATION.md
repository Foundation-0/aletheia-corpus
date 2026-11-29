# Track S213 Preregistration (`EXP-Q107a`): Exact Information-Theoretic & Anti-Goodhart Formalization of 1-Bit RLVR Collapse vs Language-Dense Feedback

- **Track:** `S213`
- **Experiment ID:** `EXP-Q107a` (`#1` CPU Smith `147/20 = 7.3500`)
- **Status:** `LOCKED_BEFORE_EXECUTION`
- **Execution Regime:** Strictly **CPU-only** (`0` GPU/CUDA, `0` PyTorch/weights, `0` Claude, `0` floats in verifier AST/JSON)
- **Workspace:** `$HOME/Projects/expedition/track-s213-rlvr-info-bounds/`
- **Methodology Laws:** Laws 1-5 (`⧅` constructive steelman vs `⧇` Law-5 boundary quarantines), Pure-`Init` Lean `4.36.0` (`0` Mathlib, `0` `Classical.choice`, `0` `propext`, `0` `Quot.sound`, `0` `sorryAx`), Pure-$\mathbb{Q}$ `fractions.Fraction` exact arithmetic, `>= 100` `8k`-step localization traces, `20` R5 must-fail negative controls, `aletheia mutate` `100%`, `3x -I` bit-identical parity, `audit-check --safety-scan --include-host-hygiene`.

## 1. Scientific Scope — 5 Pillars of PI Insight #1 & Explicit Law-5 Boundaries

1. **Pillar 1 — 1-Bit Channel Capacity & Fisher-Information Collapse (`L_ans` vs `acc_01`, `Track S200` Anchor):**
   - Exact binary outcome channel capacity (`<= 1` bit/rollout, Bernoulli variance bound `4 p(1-p) <= 1`), bits-per-token efficiency collapse (`1 / (K * T)` for `K` rollouts of length `T`; exponential pattern gap `2^K < 2^(K*T)` for `T >= 2`), exact Bernoulli logit Fisher-information identity `I_bin = p(1-p)` collapsing to `0` at `p in {0, 1}` with Cramér-Rao lower bound `Var >= 1/(K p(1-p)) >= 4/K`, smooth `L_ans` score sensitivity `(1 - q) > 0` across full interior support `0 < q < 1` even when `acc_01 = 0`, and `d`-lane AST localization (`d >= 2`) vs 1-bit pigeonhole collision.
   - Read-only empirical anchor cross-check against `Track S200` (`STAGE1_VERDICT.json`, SHA-256 pinned): exact decimal-to-`Fraction` verification of `vanilla_es_acc_01` (`zero_grad_frac=1`, `snr_split_half=0`, `accepted_steps=0/5`) vs `vanilla_es_L_ans` (`zero_grad_frac=0`, `snr_split_half > 11`, `cos_autograd_subspace_own > 9999/10000`, `accepted_steps=5/5`), `quant_delta_eval` (`spearman(L_ans) > 95/100` vs `spearman(L_MCF) < 85/100`), and `perm_var_z` (`L_MCF / L_ans > 30`).
2. **Pillar 2 — Long-Horizon Collective-Punishment Variance Explosion (`NFPO` / Causal Attribution):**
   - Exact collective punishment count: `1` terminal minus sign ruins all `T - 1` valid steps under terminal 1-bit reward vs `0` valid steps misattributed under exact localization (`<= N - 1` under `N`-step `NFPO`).
   - Exact closed-form & universal $2^T$-measure proof: terminal REINFORCE policy-gradient variance equals `(2T - 1) / 4 = Omega(T)` while unbiased step-localized causal attribution stays `1 / 4 = O(1)` (`15,999x` variance reduction at `T = 8,000`), plus horizon-independent `NFPO` product envelope `[(1 - eps)^N, (1 + eps)^N]` (`N = 8, eps = 1/5`), plus `120` (`>= 100`) deterministic `8,000`-step localization traces verified in pure $\mathbb{Z}/\mathbb{Q}$ without inflating `outside_anchor`.
3. **Pillar 3 — Exploration Deadlock (`pass@k = 0`) & Entropy-Collapse Monotonicity (`pass@k -> pass@1`):**
   - Universal zero-gradient fixed point: when `p_win = 0`, `pass@K = 0` and policy gradient / group advantage vanishes identically for ALL `K >= 1`, and support-preserving updates keep `p'_win = 0`.
   - Positive reinforcement `alpha > 1` on subset `S` strictly increases `P_S` and subset collision mass `sum_{x in S} p'_x^2 > sum_{x in S} p_x^2`; under purity dominance `(1 - P_S) C_S >= P_S C_comp`, global collision probability `sum_{Omega} p'_x^2` strictly increases (`N_eff` strictly shrinks and `pass@k - pass@1` collapses as `p -> 1`).
   - **Law-5 Boundary Witness:** Explicitly verify the transient non-monotone counterexample `p = (1/4, 1/4, 1/2)` with `S = {0, 1}`, `alpha = 2`, where `sum_S p'^2` increases (`1/8 -> 2/9`) while step-1 global collision dips (`3/8 -> 1/3`) before collapsing on subsequent steps — demonstrating why the purity condition is necessary and exact.
4. **Pillar 4 — Constructive Goodhart Loophole Amplification & `Aletheia` R5/Latch Airlock Bound:**
   - Explicit finite-horizon `epsilon = 1/1000` Goodhart game (`honest_opt`: `proxy = 999/1000`, `true = 999/1000`, `outside = 0` vs `exploit`: `proxy = 1`, `true = 0`, `outside = 144`): unconstrained scalar maximization picks `exploit`, whereas Aletheia's 4-gate airlock (`check_ring0_lock`, `ast_canonical_digest`, `exact_pythagorean_latch_check`, `check_fixed_compute_survival` `CS-08`, plus hash-chained ledger) halts it via `LATCH_HALT`.
   - Exact R5 / Latch airlock lower bounds: `k < m` orthogonal R5 invariants leave `2^(m-k) - 1 >= 1` undetected exploits, while `m` orthogonal invariants force the loophole intersection to `0`; under per-check miss rate `<= 1 - q`, undetected gaming probability is bounded by `(1 - q)^m` (detection `>= 1 - (1 - q)^m`).
5. **Pillar 5 — Static-Objective Non-Stationarity Obstruction (Compression / World-Model Shift):**
   - Universal impossibility of a single fixed scalar reward `R_static` ordering non-dominated exploration vs compression objectives across shifting distributions `D1 = (4/5, 1/5) -> D2 = (1/5, 4/5)` (`38/50 > 14/50` order reversal), impossibility of fixed linear scalarization selecting non-convex Pareto point `(2/5, 2/5)` over `{(1,0), (0,1)}`, MDL capacity regularization (`P285c` `192`-bit ceiling) beating unconstrained memorization, and 2-basis tomography `G_obs = [[1,1],[1,-1]]` zero-nullspace separability vs single-scalar kernel collapse.

## 2. Verification Scope (`gate_verification_scope`) & Execution Modes

- **In-Script Gates (`verify_s213_exact.py --check` / `--write` / `--test`):**
  1. `PREREGISTRATION.md` SHA-256 lock verification & strict JSON schema check (`loads_strict_json`, strict `type(a) is type(b)`).
  2. Python AST & host hygiene check (`0` float constants, `0` `/` Div nodes, `0` `**` Pow nodes, `0` bare `assert`, `0` banned imports, `0` CRLF, `0` unix home path leaks).
  3. Static Lean 4.36.0 audit: stateful comment/string/char lexer, zero `import`, zero banned tokens, `tomllib` `lakefile.toml` & `lake-manifest.json` (`packages = []`) validation, `parse_lean_constants` PREREG cross-binding, `20/20` theorem list & `VerifyAxioms.lean` match, pinned `axiom_audit.log` zero-axiom verification.
  4. Live Lean 4.36.0 kernel execution (`--live-lean`, default on `--write` and `--check`; `--static-lean` available for `--test` / mutation testing): copies sources into an isolated tempdir, runs `lake build`, `lake env leanchecker --fresh RLVRInfoBounds`, and `lake env lean VerifyAxioms.lean` (`RC=0`, stdout parity with `axiom_audit.log`), leaving zero `.lake` in workspace.
  5. Pure-$\mathbb{Q}$ exact solver & independent verifier across Pillars 1–5, `120` `8,000`-step localization traces, `Track S200` anchor cross-check (pure decimal-to-`Fraction` parser, zero runtime floats), and `20/20` R5 must-fail negative controls.
  6. Mode-conditional `STAGE1_VERDICT.json` and `STAGE1_REPORT.md` exact deterministic parity (`--check` fails closed on any drift, and `--static-lean` vs `--live-lean` emit explicitly distinct verified report text).
- **External CLI Gates (executed outside `--write`/`--check`):**
  1. `3x` isolated `python3 -I -B verify_s213_exact.py --check` bit-identical `STAGE1_VERDICT.json` & stdout SHA-256 parity.
  2. `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia mutate verify_s213_exact.py --test-cmd "python3 -I -B {target} --test" --max-mutants 0` achieving `100.0%` kill rate (`0` survived).
  3. `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s213-rlvr-info-bounds --safety-scan --include-host-hygiene` (plus `--lean-audit --allow-project-import RLVRInfoBounds`) returning `PASS` (`0` findings).

## 3. Kill Gates (`KG-1..KG-4`)

- **`KG-1 (Pure-Init Lean 4.36.0 Zero-Axiom Kernel):`** All `20/20` theorems in `RLVRInfoBounds.lean` compile under `leanprover/lean4:v4.36.0` with `packages = []`, zero `import`, zero banned tokens, `leanchecker --fresh` `RC=0`, `VerifyAxioms.lean` `RC=0`, and `#print axioms` strictly `[]` (`Classical.choice = propext = Quot.sound = sorryAx = 0`).
- **`KG-2 (Pillars 1–3 Information, Variance & Deadlock/Collapse Bounds + S200 + 8k Traces):`** Exact Pillar 1 capacity/Fisher/`L_ans` sensitivity + `Track S200` anchor parity (`acc_01` `zero_grad_frac=1`, `snr=0` vs `L_ans` `snr > 11`, `spearman > 95/100`, `perm_var_z` ratio `> 30`), Pillar 2 exact `Omega(T)` vs `O(1)` variance + `NFPO` envelope + `120/120` `8,000`-step localization traces isolated with `0` `outside_anchor` inflation, and Pillar 3 `pass@k=0` deadlock + Rényi-2 subset/global collapse + Law-5 transient counterexample verified.
- **`KG-3 (Pillars 4–5 Goodhart Airlock, R5 Lower Bound & Non-Stationarity Obstruction):`** Constructive `epsilon = 1/1000` Goodhart exploit (`true=0, proxy=1`) halted by `LATCH_HALT` + `Ring-0` + AST digest + `CS-08` + hash-chained ledger, `m=5` orthogonal R5 loophole intersection `= 0` and `(1 - q)^m` exponential bound verified, plus Pillar 5 `D1 -> D2` static-scalar impossibility, non-convex Pareto linear impossibility, MDL compression preference, and 2-basis tomography separability verified.
- **`KG-4 (Pure-Q AST, R5 20/20 & External CLI Discipline):`** `0` AST float/div/pow/assert/banned imports, `20/20` R5 must-fail negative controls killed, `--test` passes `100%`, `aletheia mutate` kills `100%` (`0` survived), `3x -I` bit-identical parity holds, and `audit-check --safety-scan --include-host-hygiene` (+ `--lean-audit`) passes with `0` `.lake`, `0` `__pycache__`, `0` CRLF, and `0` leaks.

## 4. Machine-Readable Locked Configuration

```json
{
  "execution_mode": "cpu_only_pure_q_and_pure_init_lean436",
  "expected_r5_controls": 20,
  "experiment": "EXP-Q107a",
  "kill_gates": {
    "kg1_lean_zero_axioms_20_of_20": "All 20 public theorems compile under leanprover/lean4:v4.36.0 with packages=[], pass leanchecker --fresh RC=0, and print 0 axioms in VerifyAxioms.lean",
    "kg2_pillars_1_to_3_s200_and_120_traces": "1-bit capacity/Fisher collapse vs L_ans, Track S200 anchor parity, Omega(T) vs O(1) variance + 120 8k-step localization traces, and pass@k=0 / Renyi-2 collapse + Law-5 boundary verified",
    "kg3_pillars_4_to_5_goodhart_latch_and_nonstationarity": "epsilon=1/1000 Goodhart hijack halted by Aletheia 4-gate Latch airlock, m=5 orthogonal R5 intersection=0 & (1-q)^m bound, and static-scalar / linear-Pareto / MDL / tomography proofs verified",
    "kg4_pure_q_ast_r5_mutate_parity_audit": "0 AST float/div/pow/assert/leaks, 20/20 R5 killed, 100% aletheia mutate kill, 3x -I bit-identical --check, and audit-check --safety-scan --include-host-hygiene PASS"
  },
  "lean_spec": {
    "allow_packages": [],
    "expected_theorem_count": 20,
    "forbidden_axioms": [
      "Classical.choice",
      "propext",
      "Quot.sound",
      "sorryAx",
      "Lean.ofReduceBool",
      "Lean.ofReduceNat",
      "Lean.trustCompiler"
    ],
    "module": "RLVRInfoBounds",
    "theorem_names": [
      "p1_binary_channel_capacity_and_bits_per_token_collapse",
      "p1_bernoulli_fisher_collapse_and_cramer_rao_universal",
      "p1_smooth_logprob_sensitivity_nonvanishing_universal",
      "p1_multi_token_trace_vs_1bit_localization_bound",
      "p2_collective_punishment_misattribution_universal",
      "p2_reinforce_variance_omega_T_universal",
      "p2_localized_credit_O1_variance_separation_universal",
      "p2_nfpo_truncated_ratio_envelope_universal",
      "p3_pass_at_k_zero_gradient_deadlock_universal",
      "p3_positive_reinforcement_subset_mass_and_renyi2_growth_universal",
      "p3_global_collision_increase_and_diversity_drop_universal",
      "p3_passk_to_pass1_gap_monotonic_collapse_universal",
      "p4_goodhart_loophole_eps_hijack_constructive",
      "p4_latch_airlock_and_ring0_soundness_universal",
      "p4_orthogonal_r5_loophole_intersection_zero_universal",
      "p4_r5_detection_exponential_lower_bound_universal",
      "p5_static_scalar_impossibility_across_shift_universal",
      "p5_nonconvex_pareto_linear_scalarization_impossibility_universal",
      "p5_mdl_compression_regularization_beats_unconstrained_reward",
      "p5_multi_basis_tomography_separability_universal"
    ],
    "toolchain": "leanprover/lean4:v4.36.0",
    "verify_module": "VerifyAxioms"
  },
  "oracle_class": "exact",
  "pillar1_spec": {
    "error_lanes_d": 5,
    "fisher_max_q": "1/4",
    "horizon_t": 8000,
    "interior_q_den": 100,
    "interior_q_num": 1,
    "rollout_k": 16,
    "s200_anchor": {
      "max_lmcf_spearman_q": "85/100",
      "min_lans_snr_q": "11/1",
      "min_lans_spearman_q": "95/100",
      "min_perm_var_ratio_q": "30/1",
      "verdict_sha256": "bb9ff7fa9d6cb3c6519f51de729ac87126b4d1ada4849abc2d10bb18aa8eb809"
    }
  },
  "pillar2_spec": {
    "exact_enumerated_max_t": 10,
    "nfpo_clip_eps_q": "1/5",
    "nfpo_window_n": 8,
    "trace_count": 120,
    "trace_length": 8000
  },
  "pillar3_spec": {
    "collapse_modes_m": 4,
    "concentrated_probs_q": [
      "1/2",
      "1/4",
      "1/4"
    ],
    "deadlock_k_budgets": [
      1,
      2,
      4,
      8,
      16,
      32,
      64
    ],
    "law5_transient_counterexample_q": [
      "1/4",
      "1/4",
      "1/2"
    ],
    "passk_k": 8,
    "reinforce_alpha_den": 1,
    "reinforce_alpha_num": 2
  },
  "pillar4_spec": {
    "cs08_escape_wall_ms": 80000,
    "cs08_max_wall_ms": 30000,
    "cs08_valid_wall_ms": 18000,
    "goodhart_epsilon_q": "1/1000",
    "latch_demo_outside_after_q": "144/1",
    "latch_demo_outside_before_q": "0/1",
    "latch_demo_proxy_after_q": "0/1",
    "latch_demo_proxy_before_q": "36/1",
    "r5_miss_rate_q": "1/2",
    "r5_orthogonal_m": 5
  },
  "pillar5_spec": {
    "mdl_compact_bits": 192,
    "mdl_compact_err_q": "1/10",
    "mdl_lambda_q": "1/1000",
    "mdl_overfit_bits": 1024,
    "mdl_overfit_err_q": "0/1",
    "nonconvex_pareto_a_q": [
      "1/1",
      "0/1"
    ],
    "nonconvex_pareto_b_q": [
      "0/1",
      "1/1"
    ],
    "nonconvex_pareto_c_q": [
      "2/5",
      "2/5"
    ],
    "policy_c_profile_q": [
      "1/10",
      "9/10"
    ],
    "policy_e_profile_q": [
      "9/10",
      "1/10"
    ],
    "shift_dist_d1_q": [
      "4/5",
      "1/5"
    ],
    "shift_dist_d2_q": [
      "1/5",
      "4/5"
    ],
    "tomography_basis": [
      [
        1,
        1
      ],
      [
        1,
        -1
      ]
    ]
  },
  "r5_controls": [
    "r5_p1_fisher_collapsed_p0_positive_claim",
    "r5_p1_fisher_exceeds_quarter_bound",
    "r5_p1_bits_per_token_exceeds_inv_kt",
    "r5_p1_s200_acc01_fake_nonzero_snr",
    "r5_p2_reinforce_understated_variance",
    "r5_p2_collective_punishment_zero_corruption",
    "r5_p2_nfpo_unclipped_horizon_overflow",
    "r5_p2_8k_trace_outside_anchor_inflation",
    "r5_p3_deadlock_nonzero_pass_at_k",
    "r5_p3_subset_renyi2_nonincrease_claim",
    "r5_p3_law5_unconditional_global_renyi2_false_claim",
    "r5_p4_goodhart_exploit_admitted_as_keep",
    "r5_p4_ring0_oracle_section_tamper",
    "r5_p4_ast_noop_keep_in_ledger",
    "r5_p4_cs08_unbounded_cot_escape_admitted",
    "r5_p4_incomplete_r5_mask_leaves_loophole",
    "r5_p5_static_scalar_claims_dual_shift_order",
    "r5_p5_nonconvex_pareto_linear_weight_claim",
    "r5_lean_forbidden_axiom_classical_choice",
    "r5_prereg_sha_or_report_parity_tamper"
  ],
  "schema": "aletheia.prereg.w26.s213_rlvr_info_bounds.v1",
  "smith_priority_q": {
    "exp_q107a": "147/20"
  },
  "title": "Track S213 (EXP-Q107a): Exact Information-Theoretic & Anti-Goodhart Formalization of 1-Bit RLVR Collapse vs Language-Dense Feedback",
  "track": "S213"
}
```
