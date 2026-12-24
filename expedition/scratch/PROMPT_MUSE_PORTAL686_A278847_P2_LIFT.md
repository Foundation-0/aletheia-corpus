You are an independent number-theory researcher running an exact-Z/Q $\pmod{p^2}$ and $\pmod{p^3}$ supercongruence lift probe on newly minted Palomar certificate **Portal 686** (`lflowers01/oeis-a278847` — half-order additive permanent $\operatorname{per}[i^{2r} + d \cdot j^{2r}] \pmod{2n+1}$)!

FIRST: Read the `Portal 686` (`oeis-a278847`) entry near the tail of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md` (use `rg -n "Portal 686|a278847|lflowers01"` and read its lines cleanly) so you have the EXACT matrix dimensions, indexing ($0$-based vs $1$-based), and mod-$p$ formula!

HYGIENE RULES:
- ZERO bare `assert`s in Python (use explicit checks / `RuntimeError`).
- ZERO floats — exact `int` / modular arithmetic ONLY.
- ZERO host paths (`[REDACTED_SECRET:unix_home_path]`) in output JSON/MD/receipt files.
- Clean hidden dotfiles (`.agents .aws .claude .cursor .eden .envrc .gemini .hg .husky .mcp.json .muse .sl __pycache__`) from CWD before exiting.

EXACT-Z/Q PROBE (`verify_a278847_p2_lift.py` in CWD `$HOME/Projects/expedition/scratch/portal686_a278847_p2_lift`):
1. Implement fast Ryser's algorithm (`O(n 2^n)` exact integer arithmetic) for the exact integer permanent
   $$M_{n,r}(d) = \operatorname{per}\big[i^{2r} + d \cdot j^{2r}\big]_{1 \le i, j \le n}$$
   (also test $0$-indexed or exact index range matching Portal 686's `A278847` definition — verify exact match with OEIS A278847 for small $n$ first!).
2. For odd primes $p = 2n + 1 \in \{3, 5, 7, 11, 13, 17, 19\}$ (so $n = (p-1)/2 \in \{1..9\}$; Ryser for $n=9$ is $9 \cdot 2^9 = 4608$ ops — instantaneous! Even $p = 23$ ($n=11$, $11 \cdot 2^{11} = 22{,}528$ ops) and $p = 29$ ($n=14$, $14 \cdot 2^{14} = 229{,}376$ ops) run in < 1 second!):
   - First verify Portal 686's mod-$p$ theorem for all $r \ge 1$ and $d \in \mathbb{Z}$ (Frobenius half-block collapse!).
   - **THE FRONTIER QUESTION ($\pmod{p^2}$ & $\pmod{p^3}$ LIFT!):**
     For $p = 2n + 1 \in \{5, 7, 11, 13, 17, 19, 23\}$ (and $p = 29$ for $d \in \{1, -1, 2\}$):
     (a) What is $v_p(M_{n, r}(d))$ as a function of $p, r, d$? Does $M_{n,r}(d) \equiv 0 \pmod{p^2}$ or $\pmod{p^3}$ for special $(r, d)$ or ALL $d$ when $p \equiv 1$ vs $3 \pmod 4$?!
     (b) Treat $M_{n, r}(d) = \sum_{k=0}^{n} c_k(p, r) d^k$ as a polynomial in $d$! What is $v_p(c_k(p, r))$ for EACH coefficient $k = 0..n$? Remember $\operatorname{per}[i^{2r} + d j^{2r}] = \sum_{k=0}^{n} d^k \binom{n}{k} \dots$ — WAIT: by multilinearity of the permanent,
         $$c_k(p, r) = k! (n - k)! \, e_k(1^{2r}, \dots, n^{2r}) \, e_{n-k}(1^{2r}, \dots, n^{2r}) \quad \text{OR CHECK EXACT FORMULA!!}$$
         HOLD ON!! Verify whether $\operatorname{per}[a_i + d b_j] = \sum_{k=0}^{n} d^k \, k!(n-k)! \, e_{n-k}(a) \, e_k(b)$ is an **EXACT ALGEBRAIC IDENTITY** for ALL vectors $a, b$!!
         CHECK IT! In the expansion of $\operatorname{per}[a_i + d b_j] = \sum_{\sigma \in S_n} \prod_{i=1}^n (a_i + d b_{\sigma(i)})$, choose a subset $S \subset [n]$ of size $k$ where we pick $d b_{\sigma(i)}$ and on $[n] \setminus S$ we pick $a_i$: for each fixed $S$ (product $\prod_{i \notin S} a_i$) and fixed image $T = \sigma(S)$ of size $k$ (product $\prod_{j \in T} b_j$), there are EXACTLY $k!(n-k)!$ bijections $\sigma$ sending $S \to T$!
         SO:
         $$\operatorname{per}[a_i + d b_j] = \sum_{k=0}^{n} d^k \, k!(n-k)! \, e_{n-k}(a_1, \dots, a_n) \, e_k(b_1, \dots, b_n)!!$$
     (c) **OH!! TEST THAT EXACT SYMMETRIC-FUNCTION FACTORIZATION!!**
         When $a_i = b_i = i^{2r}$ ($1 \le i \le (p-1)/2$):
         - For $r = 1$ ($a_i = i^2$): $\prod_{i=1}^{(p-1)/2} (X - i^2) \equiv X^{(p-1)/2} - 1 \pmod p$!!
         - THEREFORE **EVERY INTERMEDIATE ELEMENTARY SYMMETRIC POLYNOMIAL $e_k(1^2, \dots, n^2)$ FOR $1 \le k \le n - 1$ IS DIVISIBLE BY $p$!!**
         - AND THEREFORE **$e_{n-k}(1^2,\dots,n^2) \cdot e_k(1^2,\dots,n^2)$ IS DIVISIBLE BY $p^2$ FOR EVERY $1 \le k \le n - 1$!!**
         - **WAIT A SECOND!!** THAT MEANS FOR $r = 1$ (AND EVERY $r$ WITH $\gcd(2r, p-1) = 2$!), THE ENTIRE INTERIOR SUM $1 \le k \le n-1$ VANISHES $\pmod{p^2}$, LEAVING ONLY $k = 0$ AND $k = n$ — **A BRAND-NEW $\pmod{p^2}$ AND $\pmod{p^3}$ SUPERCONGRUENCE:**
           $$M_{n,r}(d) \equiv n!\, (1 + d^n) \cdot (n!)^{2r} + p^2 \sum_{k=1}^{n-1} d^k k!(n-k)! \frac{e_{n-k}}{p}\frac{e_k}{p} \pmod{p^3}!!$$
         - **CHECK THE $k=0$ AND $k=n$ TERMS MOD $p^2$ AND MOD $p^3$!!**
           $(n!)^2 \equiv (-1)^{n+1} \pmod p$ (Wilson's theorem!), AND by Lehmer/Morita/Wolstenholme, what is $e_k(1^2, \dots, n^2) / p \pmod p$?! It's related to **Bernoulli numbers $B_{p-1-2k}$ / harmonic numbers**!!
         - **AND WHAT HAPPENS AT $d = -1$ WHEN $n$ IS ODD ($p \equiv 3 \pmod 4$)??**
           $1 + (-1)^n = 0$!! SO BOTH $k = 0$ AND $k = n$ **CANCEL IDENTICALLY TO ZERO**, MAKING $M_{n,r}(-1)$ DIVISIBLE BY **$p^2$** (OR EVEN **$p^3$**?!) FOR EVERY $p \equiv 3 \pmod 4$!!
     - TEST EVERY SINGLE ONE OF THOSE PREDICTIONS EXACTLY FOR $p \in \{5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43\}$ (using the exact symmetric-function formula $O(n^2)$ validated 100% against Ryser's algorithm $O(n 2^n)$ on $n \le 9$!!)!
     - Also check $p \mid (r \text{ vs } (p-1)/2)$ (general $\gcd(2r, p-1) = 2g$ block collapse!) — does $e_k(1^{2r}, \dots, n^{2r})$ vanish $\pmod p$ whenever $g \nmid k$ (giving $p^2$ on all non-multiples of $g$ and closed-form $\pmod{p^2}$ / $\pmod{p^3}$ lift in terms of Wilson quotients $w_p = ((p-1)!+1)/p$ and Fermat quotients $q_p(2)$)?!

3. Run under ALL three R4 flags (`-I -B`, `-I -O -B`, `-I -B -W error`), write `A278847_P2_LIFT_CERT.json`, `A278847_P2_LIFT_SUMMARY.md` (`<= 55` lines), clean hidden dotfiles, and write a compact receipt (`<= 25` lines, ZERO host paths) to `./portal686_a278847_p2_lift_receipt.txt` with `CHECKS_PASSED=.../...`, `CERT_SHA256=...`, `SYMMETRIC_IDENTITY=VERIFIED`, `MOD_P2_LAW=...`, `MOD_P3_LAW=...`, `D_MINUS1_LIFT=...`, `BERNOULLI_WILSON_BRIDGE=...`, `VERDICT=PASS`.
