You are a frontier number-theory researcher running a systematic 5-Lens Neighbor Excavation on a newly discovered exact supercongruence theorem:

DISCOVERED THEOREM (ALREADY VERIFIED ON 118,789 EXACT CHECKS):
Let $a_k(s,p) = \lfloor s k / p \rfloor$ and $w_k = \frac{\binom{2k}{k}}{k \cdot 4^{k-1}} \pmod p$ for $1 \le k \le (p-1)/2$, odd prime $p \ge 5$, integer $s \ge 1$.
For the depth-1 Bala-family polynomial $P_{s,p}(m) \equiv \sum_{v \ge 1} B_v(s,p) \left(\binom{m+v}{v} - 1\right) \pmod p$ where $B_v(s,p) = \sum_{1 \le k \le (p-1)/2,\; a_k(s,p)=v} w_k \pmod p$:
- For $s \in \{3, 4\}$, EVERY prime $p \ge 5$ has $a_k(s,p) \in \{0, 1\}$, so $P_{s,p}(m)$ collapses to a SINGLE bucket $B_1(s,p) \cdot m \pmod p$, where
  $$B_1(s,p) \equiv 8 q_p(2) - 4 \sum_{k=1}^{\lfloor p/s \rfloor} \frac{\binom{2k}{k}}{k \cdot 4^k} \pmod p.$$
- Across ALL 1,752 primes $5 \le p \le 15{,}000$, $B_1(s,p) \equiv 0 \pmod p$ holds UNIQUELY for $(s=4, p=7)$ and $(s=3, p=3109)$!
- And at $(s=3, p=3109)$, exact mod-$3109^3$ computation confirmed $v_{3109}(\Delta_1(3, 3109, m)) = 2$ UNIFORMLY for all 7 tested nonzero $m$ ($\ge 3$ at $m=0$), where
  $$\Delta_1(s, p, m) = \sum_{k=0}^{p-1} \binom{sk+m}{k} \binom{2k}{k} (-4)^{-k} \quad \text{or check exact definition from prior script!}$$

FIRST: Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_p3109_prediction_receipt.txt` and locate the exact prior definition of $\Delta_1(s,p,m)$ and $\Delta_r(s,p,m)$ in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_p3109_prediction/` or `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_symmetry_q21/` so you match the EXACT mathematical convention with zero drift!

HYGIENE RULES:
- ZERO bare `assert`s in Python (use explicit checks / `RuntimeError`).
- ZERO absolute host paths (`[REDACTED_SECRET:unix_home_path]`) inside output JSON/MD/receipt files.
- Clean hidden dotfiles (`.agents .aws .claude .cursor .eden .envrc .gemini .hg .husky .mcp.json .muse .sl __pycache__`) from CWD before finishing.

5-LENS NEIGHBOR EXCAVATION EXPERIMENTS (write a fast, exact, 0-shared-code Python script `verify_p3109_neighbors.py` in your CWD):

1. **LENS 1 — Exact Lifted Depth-2 Shadow Polynomial $P^{(2)}_{3,3109}(m)$ & $P^{(2)}_{4,7}(m)$:**
   - Using the EXACT definition of $\Delta_1(s,p,m)$:
     - At $(s=4, p=7)$: compute $\Delta_1(4, 7, m) \pmod{7^4}$ for $m \in \{0, 1, \dots, 13\}$ and ALSO $\Delta_2(4, 7, m) \pmod{7^6}$ (or higher!) for $m \in \{0..6\}$. Does $p=7, s=4$ lift at depth $r=2$ too, or only $r=1$? What is the exact polynomial $(\Delta_1(4, 7, m) / 7^2) \pmod 7$ as a function of $m$?
     - At $(s=3, p=3109)$: compute $\Delta_1(3, 3109, m) \pmod{3109^3}$ for $m = 0, 1, 2, 3, 4, 5, 6$ (fast exact mod-$p^3$ sum!). Extract $Q(m) := (\Delta_1(3, 3109, m) / 3109^2) \pmod{3109}$. Use exact Lagrange interpolation mod $3109$ to determine the EXACT degree and exact coefficients of $Q(m)$! Does $Q(m)$ have degree 1, 2, or 3? Check if it predicts $Q(7), Q(137), Q(-1), Q(-2)$ with 0 error!

2. **LENS 2 — Classical Arithmetic Identification of $B_1(3,p)$ and $B_1(4,p) \pmod p$:**
   - For primes $5 \le p \le 400$ (split by $p \bmod 12 \in \{1, 5, 7, 11\}$ and by $p \bmod 3$, $p \bmod 4$!):
   - Compute exact mod-$p$ values of:
     - $B_1(3,p)$, $B_1(4,p)$
     - Fermat quotients $q_p(2), q_p(3), q_p(5)$
     - Harmonic partial sums $H_{\lfloor p/2 \rfloor}, H_{\lfloor p/3 \rfloor}, H_{\lfloor p/4 \rfloor}, H_{\lfloor p/6 \rfloor} \pmod p$
     - Quadratic/cubic residue / Legendre symbols $(3/p), (-1/p), (2/p)$
     - Higher harmonic sums $H^{(2)}_{\lfloor p/3 \rfloor}, H^{(2)}_{\lfloor p/4 \rfloor}$
     - Apéry / Sun–Tauraso central binomial sums $\sum_{k=1}^{\lfloor p/3 \rfloor} \frac{1}{k\binom{2k}{k}}$ or $\sum_{k=1}^{(p-1)/2} \frac{\binom{2k}{k}}{4^k}$ (note $\sum \binom{2k}{k}/4^k$ relates to $(-1)^{(p-1)/2}$!).
   - Test exact linear relations over $\mathbb{F}_p$ (separately on each residue class mod 12, AND globally!) using exact linear algebra over $\mathbb{Q}$ / $\mathbb{F}_p$. ALSO check what special arithmetic properties $p = 3109$ satisfies ($3109 \bmod 12 = 1$, $q_{3109}(2)$, $q_{3109}(3)$, $H_{\lfloor 3109/3 \rfloor} \pmod{3109}$, $3109 = a^2 + 3b^2$ representation, $B_{p-3} \pmod p$, $E_{p-3} \pmod p$)!
   - Even if $B_1(3,p)$ and $B_1(4,p)$ are genuinely independent of $q_p(2), q_p(3)$ (which would prove they define NEW Sun–Tauraso-type prime classes!), report that negative result cleanly and quantitatively!

3. **LENS 3 — Fast Extended Carry-Prime Hunt ($15{,}000 < p \le 40{,}000$ for $s=3,4$) Using Montgomery Batch Inversion:**
   - Note $w_1 = 2$, $w_{k+1} = w_k \cdot \frac{k(2k+1)}{2(k+1)^2} \pmod p$, OR even simpler without ANY per-step inversion: keep numerator $U_k$ and denominator $V_k$, or just compute `inv[k] = pow(k, -1, p)` via Montgomery's $O(p)$ linear recurrence `inv[1] = 1; inv[i] = -(p // i) * inv[p % i] % p`!
   - WAIT: with `inv[i] = p - (p // i) * inv[p % i] % p`, you need ZERO `pow()` calls inside the loop! Let's check speed: for $p = 35{,}000$, `p // 3` is `11,666` steps -> ~2 ms per prime in Python, so ALL ~2,500 primes in `(15000, 40000]` take ONLY ~5 seconds total!!
   - First cross-validate this fast $O(p)$ formula against the direct exact formula on ALL $5 \le p \le 200$ AND confirm it hits `(4, 7)` and `(3, 3109)` on `5 <= p <= 15,000` with 0 discrepancy.
   - Then hunt ALL primes $15{,}000 < p \le 40{,}000$ for BOTH $B_1(3,p) \equiv 0 \pmod p$ AND $B_1(4,p) \equiv 0 \pmod p$! If any new sporadic prime turns up, IMMEDIATELY test it out-of-sample mod $p^3$ on $\Delta_1(s,p,m)$!

4. **LENS 4 — Leading-Bucket Degree-Drop Primes for $s = 5, 6, 7, 8$ ($p \le 5{,}000$):**
   - For $s \ge 5$, $P_{s,p}(m)$ has generic degree $v_{\max}(s,p) = \lfloor s(p-1)/(2p) \rfloor = \lfloor (s-1)/2 \rfloor$ (for large $p$).
   - Whenever the TOP bucket $B_{v_{\max}}(s,p) \equiv 0 \pmod p$, the polynomial degree of $P_{s,p}(m)$ drops by 1!
   - Hunt ALL primes $5 \le p \le 5{,}000$ for $s \in \{5, 6, 7, 8\}$ where:
     (a) the top bucket vanishes ($B_{v_{\max}}(s,p) \equiv 0 \pmod p$), OR
     (b) ALL buckets vanish ($B_v(s,p) \equiv 0 \pmod p$ for all $v \ge 1$ — full uniform lift!).
   - Verify any hit directly on $\Delta_1(s, p, m) \pmod{p^2}$!

5. **LENS 5 — Reflection & Parity Identities for $B_v(s,p)$:**
   - Test our reflection carry law $a_k(p-s, p) = k - 1 - a_k(s, p)$ and see what exact algebraic symmetry it forces on the bucket vector $(B_0, B_1, \dots)$ and on $P_{s,p}(m)$ vs $P_{p-s, p}(m)$! Specifically, test if $s + s' = p$ forces a closed-form relation between $P_{s,p}(m)$ and $P_{s',p}(m)$ (e.g., evaluating at $m = -1$ or $m = -2$)!

RUN ALL THREE R4 VERIFICATIONS:
- `python3 -I -B verify_p3109_neighbors.py`
- `python3 -I -O -B verify_p3109_neighbors.py`
- `python3 -I -B -W error verify_p3109_neighbors.py`

Write `P3109_NEIGHBORS_CERT.json`, `P3109_NEIGHBORS_SUMMARY.md` (`<= 60` lines), clean hidden dotfiles from CWD, and write a compact receipt (`<= 28` lines) to BOTH `./track1a_p3109_neighbors_receipt.txt` AND `$HOME/Projects/expedition/scratch/track1a_p3109_neighbors_receipt.txt` with `CHECKS_PASSED=.../...`, `CERT_SHA256=...`, exact degree/formula of $P^{(2)}_{3,3109}(m)$ and $P^{(2)}_{4,7}(m)$, exact `15,000 < p <= 40,000` hunt results, Lens 2 relation/independence verdict, Lens 4 degree-drop hits, Lens 5 reflection identity, and `VERDICT=PASS`.
