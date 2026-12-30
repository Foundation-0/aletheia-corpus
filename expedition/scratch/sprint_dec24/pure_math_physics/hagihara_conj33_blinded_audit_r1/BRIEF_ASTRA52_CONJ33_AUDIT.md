# Blinded Zero-Shared-Code Mathematical & Adversarial Audit: Hagihara Conjecture 3.3 Case (II-2) & Kneser-Casoratian Criterion

## Target Snapshot (READ-ONLY — DO NOT MODIFY)
- Blinded candidate snapshot: `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/hagihara_conj33_blinded_r1/`
- Your working & output directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/hagihara_conj33_blinded_audit_r1/`

Do NOT access any external directories outside this snapshot and your working directory. Do NOT modify any file inside the read-only snapshot.

---

## Audit Mandate (Adversarial Multi-Basis Verification — Law 3 & Law 4)
You are auditing a candidate pure-mathematics proof claiming an unconditional **`N1_provisional`** resolution of **Case (II-2) of Hagihara's Conjecture 3.3 (`arXiv:2611.10920v2`)** (where the author explicitly stated on p. 18 that they failed to prove necessity of Theorem 3.1 in case (II-2)), via an elementary Kneser-Casoratian criterion (**Theorem 1**, **Corollaries 2, 3, 4**) in the rescaled variable $g(n) = 3^n f(n)$ satisfying $\Delta^3 g = A g + B \Delta g$.

Perform a ruthless, zero-shared-code mathematical and adversarial audit in your working directory:

### 1. Source Alignment & Exact Mathematical Audit (Line-by-Line Scrutiny!)
1. Verify exact statement alignment against **Hagihara, `arXiv:2611.10920v2`** (Theorem 1.2 robust ultimate positivity, Theorem 3.1 cases II-1/II-2/II-3, Conjecture 3.3, Theorem 3.6, p. 18 statement on case II-2, quasi-orders $\succeq_d$ and $\prec_d$).
2. Audit **EVERY SINGLE LEMMA AND STEP** of:
   - The exact algebraic transformation $g(n) = 3^n f(n) \implies \Delta^3 g(n) = A(n) g(n) + B(n) \Delta g(n)$ (check exact index shifts! Are $B(n)$, $a(n) = 1 - 27Q(n) - B(n-1)$, $b(n) = B(n-1)$ shifted consistently with $f(n+3) = f(n+2) + P(n)f(n+1) + Q(n)f(n)$?! Any off-by-one shift error is a potential blocker!),
   - **Theorem 1** (Kneser-Casoratian criterion: check every monotonicity claim, summation by parts, sign of $Q(n)$, Casoratian determinant nonvanishing / sign preservation, dimension $\le 2$ bound on ultimately positive solutions, and the $Q(n) < 0$ zero-solution corollary! Actively hunt for counterexamples on boundary sequences where $P \to -1/3^+$ and $a(n) \approx K \max(b(n), n^{-2})$!),
   - **Corollary 2** (Case II-2: $P = -1/3 + p_1/x + O(x^{-2})$, $p_1 > 0$, $0 \notin Q(\mathbb{N})$ — verify that failure of $Q \succeq_2 1/27 - p_1/(3x)$ ALWAYS forces hypotheses (i) and (ii) of Theorem 1 for ALL rational functions $P, Q \in \mathbb{R}(x)$, including edge cases where $Q$ oscillates or $Q - (1/27 - p_1/(3x)) \sim c x^{-e}$ with $e \in (0, 2)$ or $e \le 0$, or $Q = 1/27 - p_1/(3x) - \epsilon/x$ vs $O(x^{-2})$!),
   - **Corollary 3** (partial case II-3 when $p_0 = -1/3, p_1 = 0, P \ge -1/3$ eventually, failures at order $x^0, x^{-1}, x^{-2}$ — check every edge case, especially $Q - (1/27 - p_2/(3x^2)) \sim c/x^2$ with small negative $c$ vs $b(n) \sim 9p_2/n^2$!),
   - **Corollary 4** (Theorem 3.6 decision procedure — verify that $\dim H(P,Q) \le 2$ genuinely matches Hagihara's Theorem 3.6 halting condition!).

### 2. Snapshot Integrity, Zero-Shared-Code Recheck & Adversarial Probes
1. Run `sha256sum -c SHA256SUMS` inside the read-only snapshot (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C`).
2. Run the candidate's own scripts (`verify_wave2_exact.py`, `independent_recheck.py`, `mutate_wave2_exact.py`, `run_R4.sh`) on a temporary writable copy in your working dir (NEVER modifying the RO snapshot!), verifying `3x R4` (`-I -B`, `-I -O -B`, `-I -B -W error`, `0` stderr, byte-identical stdout) and zero floats (`sys.settrace` or AST audit).
3. Write your OWN **zero-shared-code independent pure-stdlib Python verifier** (`independent_audit_conj33.py`, `0` floats, `0` imports from the snapshot!) that:
   - Independently re-derives every symbolic/polynomial identity (including the exact $g$-form, Casoratian recurrence, summation-by-parts identities, and every worked exact-rational witness/family in `cert/`),
   - Stress-tests boundary rational families near $p_0 = -1/3, p_1 > 0$ and $p_1 = 0, p_2 > 0$ to try to break Theorem 1 or Corollaries 2/3!
4. Run an adversarial probe suite (`adversarial_probe_conj33.py`) against `verify_wave2_exact.py` and `independent_recheck.py` checking regex anchors, JSON surrogates/booleans/dupes, statement/manifest pinning, unclosed file handles, bare `assert`s.

### 3. Prior-Art & Novelty Audit
Audit `PRIOR_ART_WAVE2.md` and whether Theorem 1 + Corollary 2 genuinely merit **`N1_provisional`** against Hagihara `arXiv:2611.10920v2` (and classical Kneser / discrete third-order oscillation literature such as Cecchi-Došlá-Marini, Parhi-Tripathy, etc. — check whether any published theorem already settles Hagihara's case (II-2) or if the application/proof of necessity in case (II-2) is genuinely new!).

### 4. Deliverables
1. `independent_audit_conj33.py` (`3x R4` verified) + `adversarial_probe_conj33.py` + JSON reports.
2. If any mathematical tightening or verifier hardening fixes are needed, produce a clean unified diff `candidate_hardening.patch` relative to the snapshot root (and verify on a temporary patched copy!).
3. **`BLINDED_AUDIT_VERDICT.md`** stating an unambiguous verdict (`PASS`, `PASS_WITH_FIXES`, or `FAIL`), exact findings (`B1..`, `N1..`), novelty verdict (`N1_provisional` vs `N0`), and reproduction commands.
