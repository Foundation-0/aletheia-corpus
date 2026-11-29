# Brief: `s213-rlvr-info-bounds` — Track S213 (`EXP-Q107a`, `#1` CPU Smith `7.3500`): Exact Information-Theoretic & Anti-Goodhart Formalization of 1-Bit RLVR Collapse vs Language-Dense Feedback

## Objective (Strictly CPU-Only, Zero GPU/PyTorch, Zero Claude)
Formalize and verify in **pure-`Init` Lean `4.36.0` (0-axiom, 0-sorry, ZERO `Classical.choice`)** + **exact pure-$\mathbb{Q}$ Python** (`$HOME/Projects/expedition/track-s213-rlvr-info-bounds/`) all 5 pillars of **PI Insight #1** (and `EXP-Q107a` from `$HOME/Projects/expedition/scratch/WAVE26_UNIFIED_CONVERGENCE_MAP.md` & `WAVE26_CLUSTER_A_RL_TENSORS.md` — inspect via bounded `rg -n` + `<=120L` slices!):

### 5 Exact Information-Theoretic & Optimization Theorems to Prove & Verify
1. **1-Bit Channel Capacity & Fisher-Information Collapse (Point 1 — `L_ans` vs `acc_01`, linking `Track S200`):**
   - Formalize exact binary outcome channel capacity (`<= 1 bit/rollout`) vs multi-token / continuous log-probability / structured causal-trace supervision (`L_ans` from `Track S200`: `acc_01` ES `snr=0.000` vs `L_ans` `snr=11.834, cos=+1.0000`).
   - Prove exact Bernoulli Fisher-information collapse / Cramér-Rao variance lower bound when outcome probability $p \in \{0, 1\}$ (`p(1-p) = 0`) vs smooth log-likelihood score sensitivity (`> 0` across full support), and exact bits-per-token efficiency collapse `1 / (K * T)` for $K$ rollouts of length $T$!
2. **Long-Horizon Collective-Punishment Variance Explosion (Point 2 — Credit Assignment):**
   - For a length-$T$ trajectory with independent step scores and a single terminal outcome reward $R \in \{0, 1\}$, prove exact REINFORCE policy-gradient variance scales as $\Omega(T)$ (and exact collective punishment of $T-1$ correct steps from 1 terminal minus-sign flip) whereas step-localized / stack-trace causal attribution keeps per-step variance $O(1)$!
3. **Exploration Deadlock & Entropy-Collapse Monotonicity (Point 3 — `pass@k = 0` & `pass@k -> pass@1`):**
   - Prove exact zero-gradient fixed point (`pass@k = 0 => p = 0 => \nabla J = 0` for EVERY rollout budget $K$ — pure RL cannot create support outside the base policy!).
   - Prove exact probability-mass concentration / Rényi-2 collision-entropy drop under positive outcome reinforcement on a subset $S \subsetneq \Omega$ (`sum_{x \in S} p'_x^2 > sum p_x^2`, strictly shrinking effective diversity / `1 / sum p_x^2`!).
4. **Constructive Goodhart Loophole Amplification & `Aletheia` R5/Latch Airlock Bound (Point 4 — linking `Foundation-0/aletheia`):**
   - Construct an explicit finite-horizon exact-rational proxy-vs-true reward game where an evaluator with a single loophole $\epsilon = 1/1000$ gets hijacked to `true_utility = 0, proxy_reward = 1` under unconstrained reward maximization, AND prove exact **R5 must-fail / Latch airlock lower bound**: adding $m$ independent orthogonal R5 negative-control invariants bounds undetected gaming probability / forces loophole intersection to empty (`= 0`) on the verified finite model!
5. **Static-Objective Non-Stationarity Obstruction (Point 5 — Compression / World-Model Shift):**
   - Prove exact impossibility of a single fixed scalar reward $R_{\mathrm{static}}$ simultaneously ordering two non-dominated Pareto exploration/compression objectives across shifting state distributions (constructive 2-objective exact-rational counterexample), motivating multi-basis tomography ($\mathcal{G}_{\mathrm{obs}}$) + compression/MDL updates!

## Mandatory Verification Gates (Zero Compromise, Learning From S208/S209!)
1. Lock `PREREGISTRATION.md` first (with `gate_verification_scope`, kill gates `KG-1..KG-4`, R5 must-fail controls).
2. **Pure-`Init` Lean `4.36.0` (`RLVRInfoBounds.lean` + `lakefile.toml`):**
   - Target `>= 18` substantive, non-vacuous zero-axiom theorems (`#print axioms` strictly `[]`, zero `sorry`, zero `Classical.choice`, zero `Mathlib`, zero `.lake` left behind!).
   - Verify via isolated tmp `lake build` + `leanchecker --fresh` + `VerifyAxioms.lean` `RC=0`!
3. **Exact Pure-$\mathbb{Q}$ Verifier (`verify_s213_exact.py`):**
   - Reuse hardened `S208`/`S209` architecture: stateful Lean lexer, `tomllib` manifest parser, strict JSON type equality (`type(a) is type(b)`), fail-closed `--check` & `--check --live-lean`, mode-conditional `STAGE1_REPORT.md` diff, `>= 15` R5 must-fail negative controls, `--test` unit suite, `3x -I` bit-identical parity!
   - Also cross-verify exact quantitative ratios against `Track S200`'s real `STAGE1_VERDICT.json` (`acc_01` vs `L_ans` `snr=0 -> 11.834`, read-only!) as an empirical anchor alongside exact pure-$\mathbb{Q}$ theorems!
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia mutate ...` targeting `100%` kill rate (`0` survived!) and `audit-check "$HOME/Projects/expedition/track-s213-rlvr-info-bounds" --safety-scan --include-host-hygiene` (NEVER `-I` on `audit-check`/`mutate`!).
4. Keep context `<320K` (`<=120L` slices, clean up tmp dirs).

## Done Criteria
Post a `<=8`-line / `<=1,500 B` `@coordinator [done]` message on the board containing:
- Lean theorem count (`N/N` pure-`Init` 0-axiom, `leanchecker --fresh` + `VerifyAxioms RC=0`), key exact bounds across Points 1–5 + `Track S200` anchor cross-check
- `R5` kill count, `aletheia mutate` kill %, `3x -I` SHA-256, `audit-check` status, and file paths/SHAs
- Immediately call `swarm_wait` in the same final turn.
