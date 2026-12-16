Build, verify, and ship a Pure-`Init` Lean 4 (`v4.36.0`, `[]`-axiom, `leanchecker --fresh RC=0`, `0` warnings) + exact-$\mathbb{Z}/\mathbb{Q}$ study in `Foundation-0/math0` formalizing our certified Carry-Harmonic Polynomial Uniqueness Theorem and Wieferich Double-Lift Exclusion for $p$-adic Bala supercongruences!

Study path: `studies/bala-carry-harmonic-uniqueness`
Target repo: `Foundation-0/math0`
Branch name: `feat/bala-carry-harmonic-uniqueness-lean`
Worktree CWD: `$HOME/.cache/aletheia-work/math0_carry_harmonic`

Primary certified reference inputs (read FIRST; ZERO internal IDs or host paths in the repo!):
1. `$HOME/Projects/expedition/scratch/track1a_weighted_harmonic_receipt.txt` (`13,863/13,863` exact checks, `CERT_SHA256=680842604c57452cfd80cc798b203561089e564660268c648bfa03b0eff1da2c`).
2. Python verifier & JSON cert in `$HOME/Projects/expedition/scratch/track1a_weighted_harmonic/`.
3. Existing `studies/` sibling layout (e.g., `studies/bala-inert-harmonic-and-q21` or latest studies) and `.github/workflows/` in `Foundation-0/math0`.

Mathematical & Formalization Scope (ALL Pure-`Init`, ZERO `Mathlib`, ZERO `sorry`, ZERO `axiom`, ZERO `propext`, ZERO `Classical.choice`, ZERO `Quot.sound` — EVERY theorem `#print axioms` MUST report `[]`!):
1. **Depth-1 Carry-Harmonic Polynomial Law over $\mathbb{F}_p[m]$:**
   - Formalize exact modular / integer arithmetic for the depth-1 $p$-adic carry perturbation polynomial $P_{s,p}(m) = \sum_{j=1}^{\lfloor(s-1)/2\rfloor} c_j(s,p) m^j \in \mathbb{F}_p[m]$ (zero constant term $c_0 = 0$, degree $\le \lfloor(s-1)/2\rfloor$) and the weighted carry-harmonic sum $W(s,p)$.
   - Prove the exact algebraic evaluation identity $P_{s,p}(1) \equiv -4 W(s,p) \pmod p$ across the entire `160`-pair finite grid ($s \in \{3..12\}$, primes $p \in [5, 61]$).
2. **Unique Uniform-in-$m$ Lift Theorem:**
   - Prove in Pure-`Init` Lean (`[]` axioms) that `(s = 4, p = 7)` — where $W(4,7) = -7/24$, $v_7(W(4,7)) = 1$, and $\deg P_{4,7} \le 1$ collapses the polynomial identically to $0 \in \mathbb{F}_7[m]$ — is the **UNIQUE uniform-in-$m$ lift** across all `160` pairs ($s = 3..12$, primes $5 \le p \le 61$).
3. **Exact Pointwise Root Classification over $\mathbb{F}_p^\times$:**
   - Formally prove the exact nonzero $\mathbb{F}_p$-root sets for every lift hit in the `160`-pair grid:
     - `(4, 7)`: `[1, 2, 3, 4, 5, 6]` (uniform lift: all of $\mathbb{F}_7^\times$)
     - `(5, 23)`: `[1]`
     - `(6, 13)`: `[1]`
     - `(9, 11)`: `[1, 7]` (secondary root $m \equiv 7 \pmod{11}$!)
     - `(10, 11)`: `[1, 7]` (secondary root $m \equiv 7 \pmod{11}$!)
     - `(12, 19)`: `[1, 5]` (secondary root $m \equiv 5 \pmod{19}$!)
   - Prove the structural degree separation lemma: for $\deg P \le 1$ with $c_0 = 0$, having a single nonzero root $m = 1$ forces $P \equiv 0$ identically; for $\deg P \ge 2$, $P(1) = 0$ permits isolated pointwise roots without uniform vanishing.
4. **Empty Wieferich Double-Lift Certificate (`506` Pairs):**
   - Formally prove via kernel-checked exact modular/integer valuation certificates that across all `506` pairs ($s \in \{3..24\}$, primes $5 \le p \le 97$), $p^2 \nmid \operatorname{num}(W(s,p))$ — i.e., $\max v_p(W(s,p)) = 1$ and the Wieferich double-lift set is EMPTY!
5. **Higher-Depth (`r = 1..4`) Valuation Separation Witnesses:**
   - Formalize the exact depth-1 valuation separation between `(4, 7)` ($v_7(\Delta_1) \ge 2$ uniformly for $m \in \{-2, -1, 0, 1, 2\}$) and the pointwise pairs ($v_p(\Delta_1) = 2$ at $m = 1$, $v_p(\Delta_1) = 1$ at $m \in \{-2, -1, 2\}$, $v_p(\Delta_1) = 3$ at $m = 0$).
6. **Standalone Exact Python Verifier (`verify_bala_carry_harmonic_uniqueness.py`):**
   - ZERO bare `assert`s, ZERO floats, deterministic JSON cert `BALA_CARRY_HARMONIC_UNIQUENESS_CERT.json` + `SHA256SUMS`, `3× -I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`), `0` failures.
7. **Verification, Hygiene & Shipping:**
   - `flock /tmp/lean_build.lock lake build` (`v4.36.0`, NO `-j 1`, zero warnings).
   - `flock /tmp/lean_build.lock lake env "$HOME/.local/bin/leanchecker" --fresh <RootMod>` -> `RC=0`.
   - EVERY theorem `#print axioms` MUST report `[]`.
   - Run `$HOME/.local/bin/aletheia audit-check studies/bala-carry-harmonic-uniqueness` -> MUST `PASS`.
   - `README.md` and PR description in Raz's direct technical voice (author **Ahraz Arifuddin**, ZERO internal IDs, ZERO host paths, ZERO AI/vendor mentions, ZERO `Co-Authored-By`).
   - Commit on branch `feat/bala-carry-harmonic-uniqueness-lean`, push (`git push -q -u origin feat/bala-carry-harmonic-uniqueness-lean`), open PR on `Foundation-0/math0` using `gh pr create --body-file - <<'EOF'`.
8. **Write Receipt:**
   Write concise `<=15` line receipt to `$HOME/Projects/expedition/scratch/math0_carry_harmonic_pr_receipt.txt`:
   - `PR_URL=...`, `COMMIT_SHA=...`, `LEAN_THMS=... (all [])`, `AXIOMS_NONEMPTY=0`, `LEANCHECKER_FRESH=RC0`, `PY_CHECKS=...`, `PY_FAILURES=0`, `PY_3X_PARITY=PASS`, `CERT_SHA256=...`, `SHA256SUMS=PASS`, `AUDIT_CHECK=PASS`, `KEY_THEOREMS=...`.
