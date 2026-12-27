# Adversarial Cross-Family Mathematical & Formal Audit: High-Dimensional Divisor Tower & Matrix Lift Bounds

You are an independent, skeptical algebraic-geometry, coding-theory, and matrix-analysis referee (`CPU-only`, `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`).
Do NOT trust any claim in the manuscript — attempt to BREAK every single lemma, edge case, ramification step, pole order, genus calculation, and matrix inequality!

## Deliverable Under Review
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_batch_dec27_a/m3_research/deliverable/`
Files: `FINDINGS.md`, `README.md`, `divisor_tower.md`, `matrix_bounds.md`, `open_conjectures_triage.md`, `HighDimDivisorTower.lean`, `verify_divisor_tower.py`, `verify_conjecture_strike.py`, `run_all.py`, `SHA256SUMS`.
Primary raw target for comparison: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_batch_dec27_a/raw_t0/kolin_target/{TARGET.md,AUDIT.md,COUNTEREXAMPLE.md,verify.py}`.

## Mandatory Adversarial Checks (Write Audit Into `m3_research/audit/`)
1. **Line-by-Line Proof Audit of the Artin-Schreier Tower $y_0=x$, $y_i^q - y_i = (x^q - x) y_{i-1}$ (`divisor_tower.md`):**
   - Check characteristic $p \mid q$ vs arbitrary prime power $q = p^r$: does the Artin-Schreier extension $y_i^q - y_i = f_i$ remain irreducible of degree $q$ at EVERY step $i = 1, \dots, k$? Check carefully whether the pole order at $P_\infty$ is ALWAYS coprime to $p$!
   - Compute the exact pole order $m_i = -v_{P_\infty}(y_i)$ and $v_{P_\infty}((x^q-x)y_{i-1})$ by induction!
     - CAUTION: Check $i=1$: $y_1^q - y_1 = (x^q - x)x = x^{q+1} - x^2$, pole order $q+1$ (coprime to $p$!).
     - Check $i=2$: pole order of $(x^q-x)y_1$ at $P_\infty^{(1)}$ is $q \cdot q + (q+1) = q^2 + q + 1$ (coprime to $p$!).
     - Check general $i$: is $m_i = \frac{q^{i+1}-1}{q-1} = 1 + q + \dots + q^i$ ALWAYS $\equiv 1 \pmod p$ (hence coprime to $p$)? Verify whether ANY hidden reduction or Artin-Schreier substitution changes the pole order or ramification filtration!
   - **Check Exact Hurwitz Genus Formula:** Verify the different exponent $d(P_\infty^{(i)} | P_\infty^{(i-1)}) = (q-1)(m_i + 1)$ for general prime power $q = p^r$ (WARNING: is the wild different formula $(q-1)(m+1)$ true for Artin-Schreier extensions of degree $q = p^r$, OR only for prime $p$ and additive polynomials $y^q - y$? CHECK THIS RIGOROUSLY — specifically using Hasse-Arf / ramification groups $G_j$ for the elementary abelian $p$-extension $y^q - y = f$ where $v(f) = -m$, $\gcd(m,p)=1$!).
   - **Check Splitting of Finite $\mathbb{F}_q$-Places & Count $N(F_k) = q^{k+1} + 1$:** Check whether any finite place ramifies or splits differently, and check $P_\infty$ uniqueness and rationality over $\mathbb{F}_q$!
   - **Check $\dim L(G_k) = k + 2$, Full Field Generation, and Ben-Aroya-Ta-Shma Remark 4.3 Hypotheses:** Does $L(G_k)$ really generate $F_k$ over $\mathbb{F}_q$, does $\deg(G_k)/g(F_k) \to 0$, does it satisfy EVERY hypothesis of `kolin_target/TARGET.md` and Ben-Aroya-Ta-Shma Remark 4.3 (and Beelen-Montanucci-Vicino's definition of Homma's projective constant $D(q)$)?
   - **Check the Garcia-Stichtenoth Second Tower Construction** in `divisor_tower.md` with the exact same rigor!
   - **Small-Parameter Independent Exact Verification (`audit_m3.py`):** Write a ZERO-shared-code pure-Python script (ZERO bare `assert`s) that explicitly constructs finite models of the tower over small $\mathbb{F}_q$ ($q = 2, 3, 4, 5, 8, 9, 16$), directly counts rational solutions $(x, y_1, \dots, y_k) \in \mathbb{F}_q^{k+1}$ by brute force for small $k$, checks irreducibility and pole-order Weierstrass semigroups, verifies the exact genus/Hurwitz arithmetic, and verifies the upper-bound vanishing-order proof (`N(F)/deg(G) <= q - 1 + o(1)`).
2. **Audit Conjectures 24 & 26 Matrix Bounds (`matrix_bounds.md` & `verify_conjecture_strike.py`):**
   - Independently check the minor-count argument, Eisenstein nuclear norm bound through $k=15$, and Schatten power bound through $k=6$ (every depth $d \ge 3$) and $k=10$ ($d=3$). Hunt for edge cases, sign errors, normalization constants, or missing lifts!
3. **Verify Existing Code, Lean 4 Proof, & Checksums:**
   - Run `run_all.py` under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`, plus `sha256sum -c SHA256SUMS`.
   - Check `HighDimDivisorTower.lean` with Lean 4 + `$HOME/.local/bin/leanchecker --fresh` (check axioms, check whether any geometric assumption is left unformalized or vacuous!).
4. **Output Deliverables in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_batch_dec27_a/m3_research/audit/`:**
   - `audit_m3.py` (zero-shared-code independent verifier + tampered controls, 3-flag R4 parity `PASS`, 0 bare asserts)
   - `AUDIT_REPORT.md` (clear verdict: `PASS` / `PASS_WITH_CAVEATS` / `GAP_FOUND`, every check itemized, exact Artin-Schreier wild-ramification verification for $q=p^r$, novelty/prior-art caveats)
   - `FINDINGS.md` (`<=30` lines: verdict, exact confirmed/falsified claims, file pointers)
   - `SHA256SUMS` (`sha256sum -c SHA256SUMS` `OK`)
