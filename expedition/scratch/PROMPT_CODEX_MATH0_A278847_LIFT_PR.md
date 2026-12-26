Build and ship our **57th Pure-`Init` Lean 4 PR** on **`Foundation-0/math0`** (`studies/a278847-permanent-supercongruence-lift`), formalizing the clean-room symmetric-function permanent factorization, exact odd-$n$ skew-symmetric vanishing at $d=-1$, Frobenius block collapse, and mod-$p^2$ / mod-$p^3$ supercongruence lifts for $M_{n,r}(d) = \operatorname{per}[i^{2r} + d j^{2r}]_{1 \le i,j \le n}$ ($p = 2n+1$ prime; extending OEIS A278847 and Lucas Flowers' `PALOMAR-2026-12-15-000049` mod-$p$ theorem to exact $\pmod{p^2}$ and $\pmod{p^3}$ lifts, 100% clean-room independent code and proofs — zero external code copied).

## Reference Verified Exact-Z/Q Certificate (READ ONLY, our own clean-room prior output)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal686_a278847_p2_lift/verify_a278847_p2_lift.py`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal686_a278847_p2_lift/A278847_P2_LIFT_CERT.json`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal686_a278847_p2_lift/A278847_P2_LIFT_SUMMARY.md`

## Hard Hygiene & Quality Rules
- Clone `https://github.com/Foundation-0/math0.git` (HTTPS ONLY, NEVER SSH or `/tmp`) into `$HOME/.cache/aletheia-work/math0_a278847_lift`.
- Match the EXACT `Foundation-0/math0` study convention used in `studies/bala-morita-depth2-odd-doubling` or existing `studies/` (`lean-toolchain` = `leanprover/lean4:v4.36.0`, `lakefile.toml`, `.gitignore` ignoring `.lake/` and `__pycache__/`).
- **Pure-`Init` Lean 4 ONLY** (NO Mathlib, NO `Std`, NO `sorry`, NO `axiom`, NO custom axioms, ZERO compiler warnings). Every single theorem MUST depend on `[]` axioms (verified by `#print axioms` on ALL exported theorems AND `flock /tmp/lean_build.lock lake env "$HOME/.local/bin/leanchecker" --fresh <RootMod>` exiting `0`; NEVER pass `-j 1` on `v4.36.0`!).
- **Substantive, non-vacuous mathematical theorems (aim for >= 55–80 Pure-`Init` theorems):**
  1. **Exact Permanent of Sum of Rank-1 Matrices (`Permanent.lean`):**
     - Define the exact permanent $\operatorname{per}(M)$ over `Int` via subset/bijection or recursive Laplace expansion AND elementary symmetric polynomials $e_k(a)$ via exact recurrence $e_0(a) = 1$, $e_k(a :: \ell) = e_k(\ell) + a \cdot e_{k-1}(\ell)$!
     - Prove the general algebraic polynomial expansion theorem for ALL $n$ (or via inductive Laplace/subset-sum proof over `List Int`):
       $$\operatorname{per}[a_i + d b_j]_{1 \le i,j \le n} = \sum_{k=0}^n d^k k! (n-k)! \, e_{n-k}(a) e_k(b)$$
       (First prove the exact general subset/bijection identity AND verify exact agreement with direct permanent definition for $n = 1..5$!).
     - Prove the **Exact Skew-Symmetric Permanent Vanishing Theorem** for ALL odd $n$ at $a = b, d = -1$:
       $$a = b \implies \operatorname{per}[a_i - a_j]_{1 \le i,j \le n} = \sum_{k=0}^n (-1)^k k! (n-k)! \, e_{n-k}(a) e_k(a) = 0 \quad (\text{for ALL odd } n = 2m+1 \text{ and ALL } a \in \mathbb{Z}^n!!)$$
       Notice how INSANELY CLEAN AND UNIVERSAL that proof is from the factorization: pairing term $k$ with term $n - k$ in $\sum_{k=0}^{2m+1} (-1)^k k!(n-k)! e_{n-k}(a) e_k(a)$ gives $(-1)^k + (-1)^{2m+1-k} = (-1)^k (1 - 1) = 0$ term by term, proving $M_{n,r}(-1) = 0$ **IDENTICALLY IN $\mathbb{Z}$ FOR ALL ODD $n$ AND ALL $r \ge 1$** with ZERO group-theoretic overhead!!
  2. **Mod-$p^2$ and Mod-$p^3$ Supercongruence Lift Mechanism (`Supercongruence.lean`):**
     - Prove the **General Interior Valuation-Squaring Lemma** (for ALL $n, p, d, a, b$): if $p \mid e_k(a)$ and $p \mid e_k(b)$ for every interior index $1 \le k \le n-1$, then EVERY interior term $c_k = k!(n-k)! e_{n-k}(a) e_k(b)$ is divisible by **$p^2$**, and consequently:
       - **Exact $\pmod{p^2}$ Collapse Theorem:**
         $$\operatorname{per}[a_i + d b_j] \equiv n! \, e_n(a) + d^n n! \, e_n(b) \pmod{p^2}$$
         Specializing to $a_i = b_i = i^{2r}$ gives $e_n(a) = (n!)^{2r}$, hence $M_{n,r}(d) \equiv n!(n!)^{2r}(1 + d^n) \pmod{p^2}$!
       - **Exact $\pmod{p^3}$ Lift Theorem:** writing $e_k(a) = p E_k(a)$ and $e_k(b) = p E_k(b)$ for $1 \le k \le n-1$,
         $$\operatorname{per}[a_i + d b_j] \equiv n!(e_n(a) + d^n e_n(b)) + p^2 \sum_{k=1}^{n-1} d^k k!(n-k)! E_{n-k}(a) E_k(b) \pmod{p^3}$$
         showing exact $v_p \ge 2$ on all interior terms and exact $v_p = 2 \iff E_{n-k} E_k \not\equiv 0 \pmod p$!
     - Prove the **General Block-Collapse Theorem** ($m \mid n$, $e_k \equiv 0 \pmod p$ whenever $m \nmid k$): every non-multiple interior index $k$ ($m \nmid k$) has BOTH $m \nmid k$ and $m \nmid (n-k)$, hence **$p^2 \mid c_k$**, so $\operatorname{per}[a_i + d b_j] \equiv \sum_{t=0}^{n/m} d^{tm} (tm)!(n-tm)! e_{n-tm}(a) e_{tm}(b) \pmod{p^2}$!
  3. **Exact Wilson–Fermat & Newton–Bernoulli Bridges + Finite Prime Certificates (`Certificates.lean`):**
     - Prove the exact algebraic Newton–Girard recurrence $k e_k = \sum_{j=1}^k (-1)^{j-1} e_{k-j} p_j$ and the exact mod-$p$ lift corollary: when $p \mid e_1, \dots, e_{k-1}$ and $p \mid p_j$ ($1 \le j \le k$), writing $e_k = p E_k$ and $p_k = p \pi_k$ gives $k E_k \equiv (-1)^{k-1} \pi_k \pmod p$!
     - Prove the exact Wilson–Fermat algebraic congruence identity for odd primes $p = 2n+1$: $(p-1)! = (-1)^n (n!)^2 \prod_{i=1}^n (1 - p/i)$ (cleared of denominators as integer congruence $(p-1)! \equiv (-1)^n (n!)^2 (1 - p H_n) \pmod{p^2}$ via `Int` modular arithmetic!).
     - Prove exact finite-prime certificates reproducing OEIS A278847 (`n=1..6`, including `n=4 -> 620964`), the exact mod-$p^2$ and mod-$p^3$ lifts for primes $p \in \{5, 7, 11, 13, 17, 19\}$, and exact $d=-1$ even-$n$ high-valuation witnesses (`p=5, r=2, v_5=2`, `p=13, r=6, v_{13}=6`, `p=17, r=8, v_{17}=8`)!
- Include clean-room Python verifier `verify_a278847_p2_lift.py` (copied/cleaned from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal686_a278847_p2_lift/verify_a278847_p2_lift.py`, 0 bare `assert`s, stdlib `int`/`fractions.Fraction` only, 0 floats, 0 internal IDs/host paths), `A278847_P2_LIFT_CERT.json`, `SHA256SUMS`, and concise `README.md` (direct technical prose, author **Ahraz Arifuddin**, citing OEIS A278847 and Lucas Flowers' public `PALOMAR-2026-12-15-000049` cleanly, ZERO internal IDs / AI names / host paths / `Co-Authored-By` trailers).
- Run `3x` Python `-I -B`, `-I -O -B`, `-I -B -W error` bit-exact parity, `sha256sum -c SHA256SUMS`, `flock /tmp/lean_build.lock lake build`, `flock /tmp/lean_build.lock lake env "$HOME/.local/bin/leanchecker" --fresh <RootMod>`, and `"$HOME/.local/bin/aletheia" audit-check studies/a278847-permanent-supercongruence-lift` (`PASS`).
- Ensure `git status` is clean of `.lake/`, `*.olean`, `__pycache__`, temp files.
- Set `git config user.name "Ahraz Arifuddin"` and `git config user.email "shahid@askaconsult.com"`, commit on branch `studies/a278847-permanent-supercongruence-lift`, push (`git push -u origin studies/a278847-permanent-supercongruence-lift`), and open the PR via `gh pr create --title "..." --body-file - <<'EOF'`.
- Write receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math0_a278847_lift_pr_receipt.txt` with exact lines:
  `PR_URL=...`, `COMMIT_SHA=...`, `LEAN_THMS=...`, `AXIOMS_NONEMPTY=0`, `LEAN_WARNINGS=0`, `LEANCHECKER_FRESH=RC0`, `PY_CHECKS=...`, `PY_FAILURES=0`, `PY_3X_PARITY=PASS`, `CERT_SHA256=...`, `SHA256SUMS=PASS`, `AUDIT_CHECK=PASS`, `KEY_THEOREMS=...`.
