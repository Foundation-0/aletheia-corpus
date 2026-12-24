Build, verify, and ship a Pure-`Init` Lean 4 (`v4.36.0`, `[]`-axiom, `leanchecker --fresh RC=0`, `0` warnings) + exact-$\mathbb{Z}/\mathbb{Q}$ study in `Foundation-0/math0` formalizing the **Inert Floor-5/2 Supercongruence Coupling, Carry-Harmonic Prime-Lift Mechanism (`-7/24` and Generalized Neighbor Sweep), and Modular-$N^2$ Sub-Lemma Obstruction**:

Study path: `studies/bala-inert-harmonic-and-q21`
Target repo: `Foundation-0/math0`
Branch name: `feat/bala-inert-harmonic-q21-lean`
Worktree CWD: `$HOME/.cache/aletheia-work/math0_inert_harmonic_q21`

Primary certified reference inputs (read these FIRST; NEVER leak internal IDs or host paths into the repo!):
1. `$HOME/Projects/expedition/scratch/track1a_inert_q21_probe/verify_inert_q21_probe.py` (`4,948/4,948` exact checks, `CERT_SHA256=6cf489dabca088bd573109d51fc932a83ab8de65f0885a4f078acfc9ec0a6097`).
2. `$HOME/Projects/expedition/scratch/track1a_inert_q21_probe_receipt.txt`.
3. `$HOME/Projects/expedition/scratch/track1a_cm_asd/FINDINGS.md` and `$HOME/Projects/expedition/scratch/track1a_tate_twist_w4/FINDINGS.md`.
4. Existing `studies/` sibling layout and CI workflows in `Foundation-0/math0`.

Mathematical & Formalization Scope (ALL Pure-`Init`, ZERO `Mathlib`, ZERO `sorry`, ZERO `axiom`, ZERO `propext`, ZERO `Classical.choice`, ZERO `Quot.sound` — EVERY theorem `#print axioms` MUST report `[]`!):
1. **Exact Carry-Harmonic Prime-Lift Mechanism (`s=4, p=7` & Generalized Neighbor Excavation!):**
   - Formally prove in Lean (`[]` axioms) the exact rational carry-harmonic identity behind the $(s=4, p=7)$ odd-depth lift `[2,3,5,6,8,9]`:
     $$-\frac{\binom{4}{2}}{2 \cdot 4^2} - \frac{\binom{6}{3}}{3 \cdot 4^3} = -\frac{7}{24}, \qquad 7 \mid \operatorname{num}\!\left(-\frac{7}{24}\right), \quad 7 \nmid 24.$$
   - **Generalized Carry-Harmonic Neighbor Excavation (in BOTH exact Python AND Pure-`Init` Lean!):** Compute and formalize the generalized carry-harmonic rational sums
     $$H_s = -\sum_{k \text{ carrying for } s} \frac{\binom{2k}{k}}{k \cdot 4^k}$$
     (exact formula matching the depth-1 $p$-adic carry terms from `verify_inert_q21_probe.py`!) across $s \in \{3, 4, 5, 6, 7, 8, 9, 10\}$ and primes $p \in \{5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43\}$: identify EVERY odd prime $p$ dividing the numerator of the $p$-adic carry-harmonic sum and verify in exact integer arithmetic whether it produces the exact $+1$ lift on $v_p(\Delta_1)$ (and on odd-depth raw $\Delta_r$ for inert primes!) — report exact hits and any counterexamples honestly!
2. **Exact Inert Two-Step Coupling & Floor-$\lfloor 5r/2\rfloor - 2$ Induction Theorem (Universal Pure-`Init` Lean `[]`!):**
   - Formulate cleanly over exact integers / valuation functions (`v : Nat -> Nat` or exact `p`-adic divisibility `p^k ∣ x`):
     - Prove universally for ALL $r \ge 2$ that the two-step inert relation ($Q_{21} \ge 3r - 4$ coupled with the base $r=2,3$ valuations $v(Q_0\Delta_2) \ge 3, v(Q_0\Delta_3) \ge 5$) implies the exact sharp floor law
       $$v_p((Q_0 \Delta)_r) \ge \left\lfloor \frac{5r}{2} \right\rfloor - 2 = (2r - 1) + \left(\left\lfloor \frac{r}{2} \right\rfloor - 1\right)$$
       for ALL $r \ge 2$, proving the exact extra-digit formula $\lfloor r/2 \rfloor - 1$ for every $r \ge 4$!
     - Prove the exact odd-depth propagation lemma: if raw $\Delta_1$ gains $+1$ (like $s=4, p=7$ via $-7/24$), two-step inert coupling propagates $+1$ to every odd depth (`[1,3,4,6,7,9] -> [2,3,5,6,8,9]`) while preserving the sharp floor-`5/2` bound on $Q_0 \Delta$ (`[3,5,8,10,13]`)!
3. **Exact Modular-$N^2$ Sub-Lemma Obstruction & Guard Separation (`[]` axioms!):**
   - Formally prove in Lean (`[]` axioms) the exact counterexample at $(s, p, m, n, r) = (3, 5, 1, 1, 1)$ where the normalized truncated constant term of $G(H - N H^2/2)$ has $5$-adic valuation $0 < 2$ (falsifying universal mod-$N^2$ vanishing of the quadratic term for $s \in \{3, 4\}, m \neq 0$), contrasting with the exact $v_p(\Delta_r) \ge 3r$ sufficiency guard ($m = 0$ center and genus-$0$ steps $s \le 2$)!
4. **Exact Residual-4 Obstruction & Jacobsthal Genus-0 Collapse Classification (`[]` axioms!):**
   - Formally certify the exact failure of $(s, p, m, n) = (6, 5, 5, 1)$ at depth $r = 2$ ($v_5 = 3 < 6 = 3 \cdot 2$), ruling out any depth-uniform tower for that row, AND the exact $s = p = 5$ Jacobsthal collapse classification for $(5, 5, 3, 2)$ and $(5, 5, 4, 2)$ (`r = 1..8`).
5. **Standalone Exact Python Verifier (`verify_bala_inert_harmonic_q21.py`):**
   - ZERO bare `assert`s, ZERO floats, deterministic JSON cert `BALA_INERT_HARMONIC_Q21_CERT.json` + `SHA256SUMS`, `3× -I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`), `0` failures.
6. **Verification, Hygiene & Shipping:**
   - `flock /tmp/lean_build.lock lake build` (`v4.36.0`, NO `-j 1`, zero warnings).
   - `flock /tmp/lean_build.lock lake env "$HOME/.local/bin/leanchecker" --fresh <RootModule>` -> MUST exit `0`.
   - EVERY theorem `#print axioms` MUST report `[]`.
   - Run `$HOME/.local/bin/aletheia audit-check studies/bala-inert-harmonic-and-q21` -> MUST `PASS`.
   - `README.md` and PR description in Raz's direct technical voice (author **Ahraz Arifuddin**, ZERO internal IDs like `LPI-*`/`SOP-*`/`Track 1A`/`EXP-*`/`HWI-*`, ZERO host paths, ZERO AI/vendor/CLI mentions, ZERO `Co-Authored-By`). Check repo CI workflows so all checks pass!
   - Commit on branch `feat/bala-inert-harmonic-q21-lean`, push (`git push -q -u origin feat/bala-inert-harmonic-q21-lean`), open PR on `Foundation-0/math0` using `gh pr create --body-file - <<'EOF'`.
7. **Write Receipt:**
   Write concise `<=15` line receipt to `$HOME/Projects/expedition/scratch/math0_inert_harmonic_q21_pr_receipt.txt`:
   - `PR_URL=...`, `COMMIT_SHA=...`, `LEAN_THMS=... (all [])`, `AXIOMS_NONEMPTY=0`, `LEANCHECKER_FRESH=RC0`, `PY_CHECKS=...`, `PY_FAILURES=0`, `PY_3X_PARITY=PASS`, `CERT_SHA256=...`, `SHA256SUMS=PASS`, `AUDIT_CHECK=PASS`, `HARMONIC_NEIGHBORS=...`, `KEY_THEOREMS=...`.
