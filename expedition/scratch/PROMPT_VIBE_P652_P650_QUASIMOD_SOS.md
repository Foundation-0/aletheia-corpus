You are an exact-arithmetic pure mathematician certifying two clean-room exact-$\mathbb{Z}/\mathbb{Q}$ suites (`P652` prime-detecting quasimodular congruences & `Cor 1.4` counterexample/repair + `P650` closed-form Ball/Box rational SOS partitions of unity).

### Output Directory
Create `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p652_p650_quasimod_sos/` containing:
1. `verify_p652_p650_quasimod_sos.py` (Pure stdlib `int`, `fractions.Fraction`, `math.gcd` — **ZERO floats**, **ZERO bare `assert`s**, **ZERO unseeded RNG**, **ZERO hardcoded `/home/` paths** — use `Path(__file__).resolve().parent`!).
2. `P652_P650_QUASIMOD_SOS_CERT.json` (bit-identical under `python3 -I -B`, `-I -O -B`, `-I -B -W error`, `"all_checks_passed": true`).
3. `FINDINGS.md` (`<=20` lines).

### Exact-$\mathbb{Z}/\mathbb{Q}$ Pillars to Certify (Keep Script Crisp `<=280L`!)

1. **Pillar 1 — Prime-Detecting Quasimodular Forms $b_k(n)$ (`arXiv:2608.18892`):**
   - Define exact integer divisor-sum formulas:
     - $b_6(n) = ((n^2 - n + 1)\sigma_1(n) - \sigma_3(n)) / 6$ (exact integer division `//` with remainder `== 0` checked!),
     - $b_k(n) = (-n^2 \sigma_{k-7}(n) + (n^2 + 1)\sigma_{k-5}(n) - \sigma_{k-3}(n)) / 24$ for even $k \ge 8$ (exact remainder `== 0` checked!).
   - Verify for ALL $n \in [2, 120]$ and $k \in \{6, 8, 10, 12, 14\}$:
     - exact integrality (remainder `0`),
     - $b_k(n) \ge 0$, AND **$b_k(n) = 0 \iff n$ is prime**!
   - Also prove the **exact pairwise-divisor positivity algebraic decomposition** for $b_6(n)$ and $b_8(n)$: for any $n = a b$ with $1 < a \le b < n$, write the exact positive term from pairing divisors $(1, n)$ vs $(a, b)$ so it lifts cleanly to a Pure-`Init` Lean `v4.36.0` proof (`[]` axioms)!

2. **Pillar 2 — Exact Counterexamples to Printed `Corollary 1.4` & Repaired Universal Mersenne Congruence (Including $p = 3$ and $p = 7$!):**
   - Printed `Cor 1.4` claims for Mersenne primes $p \neq 7$: $b_k((p+1)^p n + (p+1)^{p-1}) \equiv 0 \pmod p$.
   - Using exact modular divisor-sum evaluation (computing $\sigma_r(2^e) = (2^{(e+1)r} - 1)/(2^r - 1) \pmod{24 p}$ via modular exponentiation — ZERO huge factorization needed!), verify ALL exact counterexamples:
     - $p = 3, n = 2, k = 6$: $b_6(144) = 792577 \equiv 1 \pmod 3$,
     - $p = 31, n = 0$: $b_6(32^{30}) \equiv 0$ (masked!), $b_8(32^{30}) \equiv 17$, $b_{10}(32^{30}) \equiv 28$, $b_{12}(32^{30}) \equiv 17 \pmod{31}$,
     - $p = 127, n = 0$: $b_6(128^{126}) \equiv 0, b_8(128^{126}) \equiv 0$ (masked!), $b_{10}(128^{126}) \equiv 122$, $b_{12}(128^{126}) \equiv 10 \pmod{127}$.
   - **Repaired Universal Law (`2^{dp} n + 2^{dp-1}` = `(p+1)^p n + (p+1)^p / 2`):**
     - Verify exact $p$-adic valuation / modular vanishing $\sigma_r(2^{dp-1}) \equiv 0 \pmod{p}$ (and $\pmod{9}$ for $p=3$!) for odd $r \in \{1, 3, 5, 7, 9, 11\}$ across primes $p \in \{3, 5, 7, 11, 13, 17, 19, 31, 127\}$ (where $d = \operatorname{ord}_p(2)$)!
     - Verify $b_k(2^{dp} n + 2^{dp-1}) \equiv 0 \pmod p$ for ALL $p \in \{3, 5, 7, 11, 13, 31, 127\}$, $k \in \{6, 8, 10, 12\}$, $n \in \{0, 1, 2, 3, 5, 7\}$ (using exact multiplicativity $\sigma_r(2^{dp-1} (2n+1)) = \sigma_r(2^{dp-1}) \sigma_r(2n+1)$ since $\gcd(2^{dp-1}, 2n+1) = 1$!!)! Notice that **exact multiplicativity + $p$-adic vanishing of $\sigma_r(2^{dp-1})$** gives a **100% UNIVERSAL, FINITE-ARITHMETIC PROOF FOR ALL $n \ge 0$** in Pure-`Init` Lean `v4.36.0`!!

3. **Pillar 3 — Exact Rational SOS Partitions of Unity on the Unit Ball (`Thm 3.7`) & Unit Box (`Thm 3.8`) (`arXiv:2611.06315`):**
   - **Ball (`Thm 3.7`):** With $s = \|z\|^2 = \sum_{j=1}^n z_j^2$ and $g(z) = 1 - s$, define
     $$u_0(z) = \frac{1}{r+1} \sum_{i=0}^r s^i, \qquad u_1(z) = \frac{1}{r+1} \sum_{i=0}^{r-1} (r - i) s^i.$$
     Verify exact polynomial identity $u_0(z) + (1 - s) u_1(z) = 1$ in $\mathbb{Q}[s]$ for ALL $r = 1 \dots 12$ (telescoping sum!) AND verify exact multinomial expansion of $s^i = \sum_{|\alpha|=i} \frac{i!}{\alpha!} z^{2\alpha}$ gives strictly positive diagonal Gram entries $\ge \frac{1}{r+1}$ for $n \in \{1, 2, 3\}, r \in \{1..5\}$!
   - **Box (`Thm 3.8`):** On $[-1, 1]^n$ ($g_j(z) = 1 - z_j^2$), verify the exact tensor-product rational partition of unity $1 = \prod_{j=1}^n (u_0^{(1D)}(z_j) + (1 - z_j^2) u_1^{(1D)}(z_j))$ expands strictly into $Q_r(g_1, \dots, g_n)$ with exact rational nonnegative coefficients for $n \in \{1, 2, 3\}, r \in \{1, 2, 3\}$!

### Verification Gate
Run `verify_p652_p650_quasimod_sos.py` under `python3 -I -B`, `-I -O -B`, `-I -B -W error`, verify bit-identical SHA-256 of `P652_P650_QUASIMOD_SOS_CERT.json` and `"all_checks_passed": true`, verify `"$HOME/.local/bin/aletheia" audit-check --safety-scan [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p652_p650_quasimod_sos/` returns `PASS` with `0` leaks, `0` bare asserts, `0` unseeded RNG, and write a compact receipt (`<=10` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p652_p650_quasimod_sos_receipt.txt`.
