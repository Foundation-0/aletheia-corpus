Test our brand-new `SOP-27` Why-Peel theorem for Track 1A Carry-Harmonic Uniform Lifts (`P_{s,p}(m) ≡ 0 mod p` uniformly in `m`) using exact-$\mathbb{Z}/\mathbb{Q}$ (`int`/`Fraction`/modular arithmetic mod $p$ — ZERO floats, ZERO bare `assert`s)!

CWD: `$HOME/Projects/expedition/scratch/track1a_b1_carry_primes`

Theoretical Setup (from `61,532`-check certified identity):
$$P_{s,p}(m) \equiv \sum_{v \ge 1} B_v(s, p) \left(\binom{m + v}{v} - 1\right) \pmod p, \qquad B_v(s, p) = \sum_{\substack{1 \le k \le (p-1)/2 \\ \lfloor s k / p \rfloor = v}} \frac{\binom{2k}{k}}{k \cdot 4^{k-1}}.$$
Because $\binom{m+v}{v} - 1$ for $1 \le v < p$ are linearly independent over $\mathbb{F}_p[m]$, $P_{s,p}(m) \equiv 0 \in \mathbb{F}_p[m]$ iff $B_v(s, p) \equiv 0 \pmod p$ for EVERY $v \ge 1$!
For $s \in \{3, 4\}$ and EVERY prime $p \ge 5$, $\max_k \lfloor s k / p \rfloor = 1$, so there is ONLY ONE bucket $v = 1$!

Tasks (exact modular arithmetic mod $p$ and mod $p^2$ — super fast in Python!):
1. **Hunt ALL $s = 3$ and $s = 4$ Uniform-Lift ("Carry-Harmonic") Primes for $5 \le p \le 5000$:**
   - Compute $B_1(3, p) \pmod p$ and $B_1(4, p) \pmod p$ for EVERY prime $5 \le p \le 5000$ (`667` primes!).
   - Also check mod $p^2$ (Wieferich-type double lifts!) at every hit!
   - Record EVERY prime $p \le 5000$ where $B_1(3, p) \equiv 0 \pmod p$ or $B_1(4, p) \equiv 0 \pmod p$!
2. **Closed-Form Congruence Test (`Lehmer` / `Sun` / `Fermat quotient` / `Harmonic` Identification!):**
   - Compare $B_1(4, p) \pmod p$ and $B_1(3, p) \pmod p$ against classical $p$-adic invariants for $5 \le p \le 500$:
     - $q_p(2) = (2^{p-1} - 1)/p \pmod p$, $q_p(3) = (3^{p-1} - 1)/p \pmod p$,
     - Partial harmonic sums $H_{\lfloor p/2 \rfloor}, H_{\lfloor p/3 \rfloor}, H_{\lfloor p/4 \rfloor} \pmod p$,
     - Central-binomial sums $\sum_{k=1}^{(p-1)/2} \binom{2k}{k}/(k 4^k) \pmod p$ (recall Sun / Tauraso: $\sum_{k=1}^{p-1} \binom{2k}{k}/(k 4^k) \equiv -H_{(p-1)/2} \pmod p$ or related to $q_p(2)$!),
     - Check whether $B_1(4, p) \pmod p$ or $B_1(3, p) \pmod p$ equals an EXACT rational linear combination of $q_p(2), q_p(3), \left(\frac{-1}{p}\right) E_{p-3}, \left(\frac{-3}{p}\right) B_{p-2}(\chi_{-3}), H_{\lfloor p/4 \rfloor}, H_{\lfloor p/3 \rfloor}$!
   - Also verify whether EVERY hit in $p \le 200$ actually produces a true uniform-in-$m$ valuation lift $v_p(\Delta_1(s, p, m)) \ge 2$ across ALL $m \in \{-2, -1, 0, 1, 2\}$!
3. **Simultaneous Multi-Bucket Hunt for $s \in \{5, 6, 7, 8\}$ ($5 \le p \le 1000$):**
   - Check whether ALL active buckets $B_v(s, p) \equiv 0 \pmod p$ EVER vanish simultaneously for $s \in \{5, 6, 7, 8\}$ and $5 \le p \le 1000$!
4. **Deliverables:**
   - Clean standalone verifier `verify_b1_carry_primes.py` (ZERO floats, ZERO bare `assert`s) -> `B1_CARRY_PRIMES_CERT.json`, `3× -I` parity PASS, `$HOME/.local/bin/aletheia audit-check .` PASS (clean any hidden dotfiles first!).
   - Write crisp `<= 15` line receipt to `./track1a_b1_carry_primes_receipt.txt` AND `$HOME/Projects/expedition/scratch/track1a_b1_carry_primes_receipt.txt`:
     - `CHECKS=...`, `FAILURES=0`, `CERT_SHA256=...`, `PY_3X_PARITY=PASS`, `AUDIT_CHECK=PASS`,
     - `S3_UNIFORM_PRIMES_LE_5000=...`, `S4_UNIFORM_PRIMES_LE_5000=...`,
     - `WIEFERICH_DOUBLE_HITS=...`,
     - `MULTI_BUCKET_HITS_S5_TO_S8=...`,
     - `EXACT_MODP_IDENTITY=...` (if $B_1(3,p)$ or $B_1(4,p)$ matches a classical invariant!),
     - `ACTUAL_DELTA1_LIFT_CHECK=...`.
