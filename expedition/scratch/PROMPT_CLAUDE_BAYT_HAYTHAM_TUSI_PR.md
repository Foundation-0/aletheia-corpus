Task: Ship a self-contained Pure-Init Lean 4 (`v4.36.0`, `[]`-axiom, `leanchecker --fresh RC=0`, `0` warnings) + exact-Z/Q Python verifier PR to `Foundation-0/bayt-al-hikma` under `studies/haytham-tusi-faulhaber-discriminant/`.

### Scientific Scope (Clean-Room Historical Mathematics × Exact Algebraic Operator Bridge — Pure Math, ZERO ML)
Formalize two foundational Islamic Golden Age exact algebraic operators on their own historical terms AND their exact algebraic bridge to modern $p$-adic power-sum walls and cubic discriminant barriers — strictly in **Pure-Init Lean 4 (`v4.36.0`, `0` Mathlib, `[]` axioms!)**:
1. **Ibn al-Haytham (*Maqāla fī misāḥat al-mujassam al-mukāfi'*, ~1020 CE) Integral Power-Sum Telescoping Identity (`HaythamFaulhaber.lean`):**
   - Define exact integer/natural power sum `powSum (m n : Nat) : Nat := ∑_{k=1}^{n} k^m` (recursively).
   - Prove **Ibn al-Haytham's Universal Telescoping Theorem** for **ALL** $m, n \in \mathbb{N}$:
     $$(n + 1) \cdot S_m(n) = S_{m+1}(n) + \sum_{p=1}^{n} S_m(p)$$
     (pure structural induction on $n$ with ZERO Mathlib!).
   - Derive and prove in Pure-Init exact closed-form integer identities for $m = 0, 1, 2, 3, 4$ (the exact four powers Ibn al-Haytham proved to compute the volume of a paraboloid of revolution!):
     - $S_0(n) = n$
     - $2 S_1(n) = n(n+1)$
     - $6 S_2(n) = n(n+1)(2n+1)$
     - $4 S_3(n) = n^2(n+1)^2$
     - $30 S_4(n) = n(n+1)(2n+1)(3n^2 + 3n - 1)$
   - **Exact Paraboloid Volume Ratio (`8/15`):** Prove Ibn al-Haytham's exact discrete Riemann-sum pinching inequality for the fourth-power paraboloid (yielding volume ratio `8/15` of the circumscribing cylinder!).
   - **Exact Bridge to the Mod-$p$ Faulhaber $K = p - 1$ Wall (`FaulhaberWall.lean`):**
     - Using exact modular arithmetic (`Nat`/`Int`), prove for all concrete primes $p \in \{3, 5, 7, 11, 13, 17, 19\}$ (and structurally for $m = 1, 2, 3, 4$ via the closed forms for ALL primes $p > m + 1$!):
       - $p \mid S_m(p - 1)$ whenever $1 \le m \le p - 2$ (vanishing below the wall!),
       - $S_{p-1}(p - 1) \equiv p - 1 \pmod p$ (the exact $K = p - 1$ wall discontinuity, matching Fermat's Little Theorem $k^{p-1} \equiv 1 \pmod p$!).
     - Prove the universal theorem: for EVERY prime $p$ and EVERY $m \in \{1, 2, 3, 4\}$ with $p > m + 1$ (specifically $p \ge 3$ for $m=1$, $p \ge 5$ for $m=2,3$, $p \ge 7$ for $m=4$), $S_m(p - 1) \equiv 0 \pmod p$ — directly from Ibn al-Haytham's exact closed forms!
2. **Sharaf al-Dīn al-Ṭūsī (*al-Mu'ādalāt*, ~1170 CE) Algebraic Cubic-Discriminant Barrier (`TusiDiscriminant.lean`):**
   - Formalize al-Ṭūsī's exact algebraic maximum theorem for the cubic family $f_a(x) = x^2 (a - x)$ on $x \ge 0, a > 0$ WITHOUT calculus:
     - **Master Exact Identity (for ALL $a, x \in \mathbb{Z}$):**
       $$4 a^3 - 27 x^2 (a - x) = (3x - 2a)^2 (3x + a)$$
     - **Nonnegativity / Global Upper Bound (`a >= 0, x >= 0`):**
       $27 x^2 (a - x) \le 4 a^3$, with equality if and only if $3x = 2a$ (when $a > 0, x \ge 0$)!
     - **Exact Dual Symmetry (al-Ṭūsī's paired roots $x_1 < 2a/3 < x_2$):** For any $c$ with $0 < 27 c < 4 a^3$, prove exact discriminant factor $\Delta = c(4 a^3 - 27 c) > 0$, and prove exact **quadratic stability margin** near the critical point $x = 2a/3 + \delta$:
       $$4 a^3 - 27 x^2 (a - x) = 27 a \delta^2 + 27 \delta^3$$
       (in cleared integer form for $3x = 2a + d$: $4 a^3 - 27 x^2 (a - x) = d^2 (3a + d)$, showing exact quadratic tangency at the discriminant cliff!).
     - **Exact Extension to $x(a - x)^2$ & Cubic-Family Duality (`x <-> a - x`):** Prove exact duality between the two standard al-Ṭūsī depressed cubics $x^3 + c = a x^2$ and $x^3 + a x = c$ / $x^2(a-x) = c$, plus concrete exact rational witnesses.
3. **`Audit.lean`:** `#print axioms` check confirming `[]` for every exported theorem.

### Workspace & Git Hygiene (STRICT)
1. Clone `https://github.com/Foundation-0/bayt-al-hikma.git` into `$HOME/.cache/aletheia-work/bayt_haytham_tusi_lean` (NEVER `/tmp` tmpfs, NEVER SSH).
2. Configure git identity: `git config user.name "Ahraz Arifuddin"` and `git config user.email "shahid@askaconsult.com"`.
3. Create branch `studies/haytham-tusi-faulhaber-discriminant` from `main`.
4. Inspect existing repo structure (`README.md`, `studies/` or existing Lean dirs) to follow conventions cleanly (`lean-toolchain`: `leanprover/lean4:v4.36.0`).
5. ZERO internal IDs (`LPI-*`, `EXP-*`, `Portal 68*`, `SOP-*`, `CS-*`, `KG-*`, `Track S*`), ZERO `/home/` host paths, ZERO AI/model/CLI names or `Co-Authored-By` trailers anywhere.

### Required Python Exact Verifier & Verification Gates
1. Include clean standalone exact-$\mathbb{Z}/\mathbb{Q}$ verifier `studies/haytham-tusi-faulhaber-discriminant/verify_haytham_tusi.py` (0 bare `assert`s, `int`/`fractions.Fraction` only, deterministic JSON cert) verifying:
   - Ibn al-Haytham's telescoping identity for all $0 \le m \le 12, 0 \le n \le 60$;
   - Exact closed forms $m=0..4$ & paraboloid volume convergence to `8/15`;
   - Mod-$p$ Faulhaber $K = p - 1$ wall for all primes $p \le 97$ and all $1 \le m \le p - 1$;
   - Sharaf al-Dīn al-Ṭūsī's exact identity $4 a^3 - 27 x^2(a-x) = (3x - 2a)^2(3x + a)$, equality characterization, and exact discriminant margins across a full grid of $(a, x)$.
2. Run 3x parity: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` — bit-exact SHA-256 parity, `0` failures.
3. Build and check Lean under `flock /tmp/lean_build.lock`:
   - `flock /tmp/lean_build.lock bash -lc 'cd "$HOME/.cache/aletheia-work/bayt_haytham_tusi_lean/studies/haytham-tusi-faulhaber-discriminant" && lake build'`
   - `flock /tmp/lean_build.lock bash -lc 'cd "$HOME/.cache/aletheia-work/bayt_haytham_tusi_lean/studies/haytham-tusi-faulhaber-discriminant" && lake env "$HOME/.local/bin/leanchecker" --fresh HaythamTusi'`
   - Confirm `0` warnings, `0` `sorry`, `AXIOMS_NONEMPTY=0`, `LEANCHECKER_FRESH=RC0`.
4. Generate & verify `SHA256SUMS` (`sha256sum -c SHA256SUMS`), run `$HOME/.local/bin/aletheia audit-check` (`PASS`).
5. Push branch `studies/haytham-tusi-faulhaber-discriminant` (`git push -q -u origin ...`) and open PR via `gh pr create --body-file - <<'EOF'` in crisp, historically accurate prose (respecting both authors on their own terms, British/natural register, zero hype, zero internal IDs, zero AI mentions).
6. Immediately remove `$HOME/.cache/aletheia-work/bayt_haytham_tusi_lean` post-PR.
7. Write compact receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/bayt_haytham_tusi_pr_receipt.txt`:
   `PR_URL=...`, `COMMIT_SHA=...`, `LEAN_THMS=...`, `AXIOMS_NONEMPTY=0`, `LEAN_WARNINGS=0`, `LEANCHECKER_FRESH=RC0`, `PY_CHECKS=...`, `PY_FAILURES=0`, `PY_3X_PARITY=PASS`, `CERT_SHA256=...`, `SHA256SUMS=PASS`, `AUDIT_CHECK=PASS`, `KEY_THEOREMS=...`.
