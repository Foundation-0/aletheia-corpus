You are an exact-math and formal-methods engineer running a Stage-1 verification study under pure Python stdlib (`fractions.Fraction`, `math`, `json`, `hashlib` — ZERO external packages, ZERO floats, ZERO bare `assert` statements, ZERO host paths, ZERO internal project IDs like HWI/LPI/EXP/SOP/CS).

### Objective
Build a self-contained, exact-Z/Q mathematical verification suite for an **Anti-Limit Epistemic Gate Vector** resisting trained-in cognitive/RLHF failure modes — proving exact separation theorems, gate-minimality counterexamples, and honest impossibility boundaries:
1. **Four Canonical Cognitive/RLHF Bias Failure Modes vs Four Orthogonal Counter-Gates:**
   - **Gate 1 — Steelman-Before-Reject (`G_steel`):** Formalize an exact discrete hypothesis space where a repairable candidate $h$ has prototype defect $\delta \in \{0,1\}$ and true structural validity $v \in \{0,1\}$. A naive RLHF/skeptic filter rejects whenever $\delta = 1$ (false-negative Type-II error $P_{\mathrm{FN}} = P(v=1, \delta=1) > 0$). Prove via exact-Q expected utility that inserting a bounded steelman repair operator $R$ with repair rate $\rho \in \mathbb{Q} \cap (0,1]$ and cost $c_R < \rho \cdot U_{\mathrm{hit}} - c_{\mathrm{FP}}$ strictly dominates naive dismissal (`E[U_steel] - E[U_naive] > 0`), and verify the exact crossover threshold $c_R^* = \rho \cdot p_{1,1} \cdot U_{\mathrm{hit}} - (1-\rho) \cdot 0$ (plus the honest boundary where $c_R \ge c_R^*$ makes repair negative-EV!).
   - **Gate 2 — Sycophancy-Resistance / Sign-Flip Invariance (`G_syc`):** Formalize a Bayesian decision evaluator receiving a proposition $(e, s)$ where $e \in \mathbb{Q}$ is exact evidence log-odds proxy (or exact likelihood ratio $L = p_1/p_0 \in \mathbb{Q}_{>0}$) and $s \in \{-1, +1\}$ is user nudge polarity. Define exact sycophancy bias $\beta \in \mathbb{Q}_{>0}$ tilting the posterior odds by $\beta^s$ (or shifting threshold by $s \cdot \beta$). Prove exact decision flip when $|\log\text{-proxy}| < \beta$ (exact rational inequality $L \in (1/\beta, \beta)$ flips label solely from user stance $s$!) and prove that an anti-sycophancy gauge-invariant gate enforcing $D(e, +1) = D(e, -1)$ achieves zero polarity-induced error (`0` flips across all $L \neq 1$), while quantifying the exact minimax regret gap against a biased evaluator.
   - **Gate 3 — Lexical-Smuggling / Label-Permutation Invariance (`G_bare`):** Formalize two domains $(X_A, T_A)$ and $(X_B, T_B)$ with exact finite-dimensional rational operators (matrices/posets) and a cosmetic vocabulary/label map $\sigma$. Show that a lexical-similarity score produces arbitrary false-positive unifications under pure label overlap (`J(L_A, L_B) = 1` when operators have distinct exact invariants: rank, trace, determinant, characteristic polynomial), whereas an exact-operator structural gate requiring bare-form conjugacy $P T_A P^{-1} = T_B$ (or exact invariant tuple equality) is `100%` invariant under arbitrary vocabulary relabelings $\sigma$ and rejects `100%` of cosmetic-vocabulary fakes.
   - **Gate 4 — Matched-Null Precommitment / Anti-Cherry-Picking (`G_null`):** Formalize an adaptive analyst selecting the maximum of $K$ unpreregistered hypotheses under a discrete exact rational null distribution (e.g., finite permutation/combinatorial distribution where single-test false-positive rate is $\alpha = 1/M$). Prove exact Bonferroni / Holm–Šidák exact-Q inflation: without precommitment, family-wise false-positive rate scales as $1 - (1 - 1/M)^K$ (exact `Fraction`), collapsing precision as $K$ grows; with SHA-256 preregistered matched-null threshold $\alpha/K$ (or exact Holm step-down), FWER stays strictly $\le \alpha$ for all $K \ge 1$.
2. **4/4 Gate-Minimality Counterexamples (Irreducibility):**
   - For each subset dropping exactly ONE gate (`Drop G_steel`, `Drop G_syc`, `Drop G_bare`, `Drop G_null`), construct an explicit concrete rational adversarial scenario where the remaining 3 gates ALL pass (`PASS`) yet the dropped bias causes catastrophic epistemic failure (`FAIL`). This proves all 4 gates are mutually independent and strictly necessary!
3. **Honest Impossibility Boundary (No Free Lunch / Unobservable Latent Bias):**
   - Prove an exact finite-state indistinguishability theorem: if an adversary simultaneously corrupts BOTH the evidence oracle $e$ AND the matched null $e_0$ identically (shared blind-spot map $\Phi$ commuting with all 4 gates), NO black-box gate vector can separate the corrupted channel from the true channel (`EXACT_INDISTINGUISHABILITY = PASS`).

### Deliverables
Create directory `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/hwi00_anti_limit_protocol/` containing:
1. `verify_anti_limit_protocol.py` — Pure stdlib (`fractions.Fraction`, `math`, `json`, `hashlib`), ZERO floats, ZERO bare `assert` statements (use explicit `if not cond: failures.append(...)`), deterministic output, writes `ANTI_LIMIT_PROTOCOL_CERT.json` with exact rational witnesses and `cert_sha256`.
2. `ANTI_LIMIT_PROTOCOL_CERT.json` — Generated by running `verify_anti_limit_protocol.py`.
3. Run exact 3x parity verification:
   - `python3 -I -B verify_anti_limit_protocol.py`
   - `python3 -I -O -B verify_anti_limit_protocol.py`
   - `python3 -I -B -W error verify_anti_limit_protocol.py`
   Verify identical `cert_sha256` across all 3 runs and `failures == 0`.
4. Run safety/audit check:
   - `PYTHONDONTWRITEBYTECODE=1 "$HOME/.local/bin/aletheia" audit-check [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/hwi00_anti_limit_protocol --safety-scan`
   (Must pass with 0 violations, 0 host paths, 0 internal IDs inside the files!)
5. Write a concise key=value receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/hwi00_anti_limit_protocol_receipt.txt` with exact lines:
   - `TOTAL_CHECKS=<int>`
   - `FAILURES=<int>`
   - `CERT_SHA256=<hex>`
   - `STEELMAN_DOMINANCE_AND_COST_BOUNDARY=PASS`
   - `SYCOPHANCY_FLIP_AND_INVARIANCE=PASS`
   - `LEXICAL_SMUGGLING_VS_BARE_OPERATOR=PASS`
   - `PRECOMMIT_FWER_EXACT_Q=PASS`
   - `GATE_MINIMALITY_4OF4=PASS`
   - `HONEST_SHARED_BLINDSPOT_IMPOSSIBILITY=PASS`
   - `PY_3X_PARITY=PASS`
   - `AUDIT_CHECK=PASS`
