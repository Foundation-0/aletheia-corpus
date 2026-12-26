# Frontier Math Convergence Strike (Amazon Ergo Benchmark): Bell Number Periods mod p^s — Hankel Cyclic-Vector Criterion, Exact p-adic Lifting & Lean 4 Formalization

Work inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ergo_bell_periods/`. Create the directory if needed.

Prior Turn-0 portal excavation of `google-deepmind/formal-conjectures` (`OEIS/54767.lean`, PR `#10278` merged today 2026-12-18) is at:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_formal_conjectures/FINDINGS.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_formal_conjectures/REPORT.md`

## Mathematical Problem (Solvable Frontier Convergence: `formal-conjectures` Bell Numbers × Hankel Determinant + p-adic Lifting)
Let $B_n$ be the Bell numbers ($B_0 = 1, B_1 = 1, B_2 = 2, B_3 = 5, \dots$, exponential generating function $e^{e^x - 1}$), and for $n \ge 1$ let
$$a(n) = \min \{ k \ge 1 : \forall m \ge 0,\; B_{m+k} \equiv B_m \pmod n \}$$
be the minimal period of $B_m \bmod n$ (`OEIS A054767`, formalized in `google-deepmind/formal-conjectures/FormalConjectures/OEIS/54767.lean`).

Today's merged PR `#10278` proved only `a 4 = 12` by brute-force `ZMod 12` state enumeration, leaving `a 1 = 1`, `a 2 = 3`, `a 3 = 13`, `a 5 = 781`, higher primes/prime powers (`a 7`, `a 9`, `a 25`, `a (2^s)`), and the general structural theory untouched.

Execute a complete, rigorous mathematical & formal breakthrough across four stages:

### Stage 1 — Exact Hankel-Cyclic-Vector & Artin–Schreier Reduction for $a(p)$ (All Primes $p$)
1. By Touchard's congruence, $B_{m+p} \equiv B_{m+1} + B_m \pmod p$ for all $m \ge 0$, so the state vector $v_m = (B_m, \dots, B_{m+p-1})^\top \in \mathbb{F}_p^p$ evolves via the companion matrix $T_p$ of the Artin–Schreier polynomial $f_p(x) = x^p - x - 1 \in \mathbb{F}_p[x]$.
2. **Prove unconditionally** (using the classical Hankel determinant $\det(B_{i+j})_{0 \le i,j < p} = \prod_{k=0}^{p-1} k! \not\equiv 0 \pmod p$, OR direct irreducibility of $x^p - x - 1$ over $\mathbb{F}_p$!) that the Bell initial vector $v_0$ is cyclic / non-degenerate for $T_p$, and hence for **EVERY prime $p$**,
   $$a(p) = \operatorname{ord}_{\mathbb{F}_p[x]/(x^p - x - 1)^\times}(x) \;\Big|\; \frac{p^p - 1}{p - 1}.$$
3. **Exact Order & Counterexample Audit:** Write an independent exact-integer polynomial-ring script in Python (`python3 -I -B`) computing the EXACT multiplicative order $a(p) = \operatorname{ord}(x)$ in $\mathbb{F}_p[x]/(x^p - x - 1)$ for primes $p = 2, 3, 5, 7, 11, 13, 17, 19, \dots$ (using exact prime factorizations of $(p^p - 1)/(p - 1)$ where feasible cleanly within ~30s!).
   - Explicitly test whether `theorem conjecture : ∀ p, p.Prime → a p = (p^p - 1)/(p - 1)` in `OEIS/54767.lean` holds for all small primes or has any strict-divisor anomaly (check Levine–Dalton / Montgomery–Nahm–Wagstaff literature or small-$p$ factors carefully — NEVER guess; report ONLY what you compute and prove!).
   - Certify `a(2)=3`, `a(3)=13`, `a(5)=781`, `a(7)=137005`, `a(11)=...`, `a(13)=...` with exact prime-factorization multiplicative-order certificates!

### Stage 2 — Exact $p$-adic Lifting & The $p = 2$ Anomaly ($a(p^s)$ for All $s \ge 1$)
1. Notice the striking surprise at $p = 2$: $a(2) = 3$, yet $a(4) = 12 = 4 \cdot a(2)$ (NOT $2 \cdot a(2) = 6$!).
2. Derive and **PROVE** the exact $p$-adic lifting mechanism for $B_m \bmod p^s$ using the umbral / Stirling / Touchard polynomial operator $\Delta_p$ (where $(x)_p = x(x-1)\cdots(x-p+1) \equiv x^p - x \pmod p$, connecting directly to the $K = p - 1$ Faulhaber/Newton-polygon wall!):
   - Prove the **exact all-$s$ formula for $a(2^s)$** (check $a(2)=3, a(4)=12, a(8)=24?, a(16)=48?, \dots$ — compute exact values for $s = 1..8$ FIRST so you have zero guesswork, then prove the general theorem for ALL $s \ge 1$!).
   - Prove the **exact general Hensel / $p$-adic valuation lifting theorem for odd primes $p$**: given the exact $p$-adic valuation $\nu_p$ of the first-lift defect (the Bell–Wieferich obstruction modulo $p^2$ on the $p$-adic umbral operator / Lunnon operator), prove when $a(p^s) = p^{s-1} a(p)$ holds for ALL $s \ge 1$!
   - Explicitly test the Bell–Wieferich lifting condition in exact integers for $p = 3, 5, 7, 11, 13$ (certifying $a(3^s) = 13 \cdot 3^{s-1}$, $a(5^s) = 781 \cdot 5^{s-1}$, $a(7^s) = 137005 \cdot 7^{s-1}$, etc., and checking if ANY prime $p$ exhibits a Wieferich-type $v_p \ge 2$ drop!).
3. Also derive the exact CRT composition theorem $a(mn) = \operatorname{lcm}(a(m), a(n))$ for $\gcd(m,n) = 1$, reducing $a(n)$ for ALL $n \ge 1$ to prime powers $p^s$!

### Stage 3 — Independent Exact-Integer Oracle Verification (3x R4 Parity)
- Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ergo_bell_periods/verify_bell_periods.py` using stdlib exact `int` / `fractions.Fraction` ONLY (zero bare `assert`s, zero `__pycache__`, zero shared code between direct Bell-table computation and algebraic polynomial-ring / $p$-adic lift certificates!).
- Include adversarial negative controls (e.g., perturbed moduli, wrong periods $a(n)/q$ for every prime factor $q \mid a(n)$, fake non-Touchard recurrences, wrong $p=2$ naive guess $a(4)=6$ rejected!).
- Run and verify 3x R4 parity: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` -> identical SHA-256 outputs, RC=0!

### Stage 4 — Standalone Zero-Sorry Lean 4 Formalization (Pure `Init` or Installed Lean 4.36.0)
- Check installed Lean toolchains (`elan toolchain list`; our machine has Lean 4.36.0 + `$HOME/.local/bin/leanchecker`). Before running `lake build`, check `pgrep -fa lake` and host `MemAvailable >= 8 GiB` (`K-06` RAM guard!).
- Create a clean standalone Pure-Init Lean 4.36.0 file `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ergo_bell_periods/BellPeriods.lean` (with `lakefile.toml` / `lean-toolchain` `leanprover/lean4:v4.36.0`) that proves with **ZERO `sorry`, ZERO `native_decide`, ZERO custom axioms** (`lake build` + `$HOME/.local/bin/leanchecker --fresh` RC=0!):
  1. Exact CRT theorem: $\gcd(m,n)=1 \implies a(mn) = \operatorname{lcm}(a(m), a(n))$ (for general periodic sequences and Bell numbers),
  2. Exact Touchard congruence $B_{m+p} \equiv B_{m+1} + B_m \pmod p$ & Artin–Schreier divisibility $a(p) \mid (p^p - 1)/(p - 1)$,
  3. Exact concrete values `a(1) = 1`, `a(2) = 3`, `a(3) = 13`, `a(4) = 12`, `a(5) = 781`, `a(8) = ...`, `a(9) = 39`, `a(25) = 3905` (and `a(7) = 137005` via polynomial-order certificate if clean and fast!),
  4. The general **$p = 2$ all-$s$ lifting theorem** and/or the **general odd-$p$ Hensel lifting theorem** $a(p^s) = p^{s-1} a(p)$ (conditional on the finite mod-$p^2$ non-degeneracy witness, which you discharge unconditionally for $p = 3, 5$!).

## Required Outputs
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ergo_bell_periods/verify_bell_periods.py` (3x R4 parity PASS)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ergo_bell_periods/BellPeriods.lean` (compiled + `leanchecker --fresh` RC=0, `0 sorry`, standard axioms only)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ergo_bell_periods/REPORT.md` (complete proofs, exact tables, Wieferich-Bell lifting analysis, $p = 2$ anomaly explanation, Lean theorem inventory, and upstream `google-deepmind/formal-conjectures` PR readiness)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ergo_bell_periods/FINDINGS.md` (**strictly <=35 lines**: crisp summary of every proved theorem, exact `a(2^s)` & odd-$p$ lifting laws, prime-order audit results, Lean theorem count & `leanchecker` RC=0 receipt, and `3x` R4 Python receipt)

Do NOT push to GitHub or open PRs. Keep Python clean (`python3 -I -B`, zero `__pycache__`).
