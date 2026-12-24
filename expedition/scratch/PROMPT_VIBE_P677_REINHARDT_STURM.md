Exact-$\mathbb{Z}/\mathbb{Q}$ Discovery Probe: **`P677` Bingane–Audet Isodiametric 16-Gon Degree-12 Polynomial × Reinhardt $2^m$-Gon Exact Algebraic Sturm-Chain Hierarchy ($n = 4, 6, 8, 16$)**!

Output directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p677_reinhardt_sturm_hierarchy/`.

CRITICAL PACING RULE: Do NOT do lengthy algebra in prose! On your FIRST tool turn, create `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p677_reinhardt_sturm_hierarchy/verify_p677_reinhardt_sturm.py` and iterate directly via Python exact arithmetic (`int` and `fractions.Fraction`, ZERO floats, ZERO bare `assert`s).

EXACT MATHEMATICAL SPECIFICATION:
1. **Exact-$\mathbb{Q}$ Sturm Root Isolation Engine (Zero Floats, Pure `int`/`Fraction`):**
   - Implement exact $\mathbb{Q}[x]$ polynomial arithmetic, primitive part (`gcd` clearing), exact derivative, exact Euclidean remainder Sturm sequence, and exact sign-variation counter $V(a) - V(b)$ certifying existence AND uniqueness of every real algebraic root inside an exact rational bracket $[a, b]$ with width $< 10^{-40}$ via exact rational bisection!
2. **Exact Algebraic Perimeter Hierarchy for Unit-Diameter Convex $n$-Gons ($n = 4, 6, 8, 16$):**
   - **$n = 4$:** Regular square $P_{\mathrm{reg},4} = 2\sqrt{2}$ ($P^2 = 8$, exact deg-1 polynomial in $P^2$) vs unachievable Reinhardt cap $R_4 = 8\sin(\pi/8) = 4\sqrt{2-\sqrt{2}}$ (exact deg-2 minimal polynomial of $R_4^2$: $(x-32)^2 = 512 \iff x^2 - 64x + 512 = 0$, root $\approx 9.372583$ so $R_4 \approx 3.061467$).
   - **$n = 6$ (Even with odd divisor — Reinhardt ceiling IS achieved!):** Regular hexagon has diameter $1 \implies$ perimeter $P_{\mathrm{reg},6} = 6 \sin(\pi/6) = 3$ ($P^2 = 9$). Optimal Reinhardt isodiametric 6-gon achieves the Reinhardt ceiling $P_6^* = R_6 = 12 \sin(\pi/12) = 3(\sqrt{6}-\sqrt{2})$ with exact minimal polynomial in $x = P^2$: $(x - 18)^2 = 243 \iff x^2 - 36x + 81$? Wait: check $(3(\sqrt{6}-\sqrt{2}))^2 = 9(8 - 4\sqrt{3}) = 72 - 36\sqrt{3}$, so $(x - 72)^2 = 3888 \iff x^2 - 144x + 1296 = 0$! Certify via exact Sturm that $9 < (P_6^*)^2 < 10$ ($P_6^* \approx 3.1058285 > 3$).
   - **$n = 8$ (Audet–Hansen–Messine 2007 Optimal Isodiametric Octagon):**
     - Regular 8-gon perimeter: $P_{\mathrm{reg},8} = 8\sin(\pi/8) = 4\sqrt{2-\sqrt{2}} \approx 3.061467$ (exact deg-2 poly for $P^2$: $x^2 - 64x + 512 = 0$).
     - Unachievable Reinhardt cap: $R_8 = 16\sin(\pi/16) = 8\sqrt{2-\sqrt{2+\sqrt{2}}} \approx 3.121445$ (exact deg-4 minimal polynomial for $R_8^2$ derived via iterated cosine half-angle $T_4(\cos\theta)=0$!).
     - **Equilateral optimal isodiametric 8-gon (Audet–Hansen–Messine / Mossinghoff):** Let $c = \cos\alpha$ be the cosine of the central step angle of the optimal equilateral unit-diameter 8-gon (side $s = \sqrt{2-2c}$, perimeter $P = 8s$), OR derive the exact Audet–Hansen–Messine non-equilateral & equilateral optimal 8-gon polynomial in $\mathbb{Z}[x]$ directly from the exact trigonometric diameter-graph equations (check BOTH the equilateral 8-gon and the global optimal 8-gon — remember: for $n=8$, Audet–Hansen–Messine 2007 proved the **global** maximum-perimeter unit-diameter 8-gon is **equilateral** and unique, with perimeter $P_8^* \approx 3.121147134$, controlled by the exact degree-6 integer polynomial in $x = P^2$ or cosine variable! Verify its exact polynomial by symbolic elimination in exact `int`/`Fraction` or `SymPy` [remember `SymPy` is exact symbolic!] AND verify every coefficient directly from the exact geometric chord constraints!).
   - **$n = 16$ (`P677` Exact Bingane–Audet Equilateral 16-Gon Degree-12 Polynomial):**
     - Exact polynomial from `P677` (`Wangzhonghan311/reinhardt16`):
       $$P_{16}(c) = 4096 c^{12} - 2048 c^{11} - 12288 c^{10} + 6656 c^9 + 12800 c^8 - 7680 c^7 - 4992 c^6 + 3680 c^5 + 192 c^4 - 592 c^3 + 192 c^2 - 14 c - 1.$$
     - Certify via exact Sturm sequence:
       1. Irreducibility / squarefree check (`gcd(P_16, P_16') = 1`) and exact count of ALL real roots of $P_{16}$ in $(-1, 1)$!
       2. Exact uniqueness of the root $c^* \in (9808/10000, 9809/10000)$ AND refine to rational bracket width $< 10^{-40}$!
       3. Certify exact squared perimeter $L_{16}^2 = 256(2 - 2c^*) = 512(1 - c^*)$ lies strictly between $P_{\mathrm{reg},16}^2 = (16\sin(\pi/16))^2$ and $R_{16}^2 = (32\sin(\pi/32))^2$, AND certify the exact Bingane–Audet decimal enclosure `3.1352878880...` to 35+ exact decimal digits via exact integer square-root bounds!
3. **5-Lens Neighbor Excavation (`U-1..U-5`):**
   - Compute exact rational enclosures for the **Reinhardt Gap Closure Ratio**
     $$\eta_n := \frac{R_n - P_n^*}{R_n - P_{\mathrm{reg},n}} \quad \text{and} \quad 1 - \eta_n = \frac{P_n^* - P_{\mathrm{reg},n}}{R_n - P_{\mathrm{reg},n}}$$
     at $n = 4, 6, 8, 16$! Look closely at $\eta_4 = 1$, $\eta_6 = 0$, $\eta_8 \approx 0.00496$, $\eta_{16}$ — how does the relative deficit scale from $n=8$ to $n=16$ ($\eta_8 / \eta_{16}$)? Does it scale like $2^2=4$, $2^3=8$, or $2^4=16$? Certify the exact rational interval for $\eta_8$, $\eta_{16}$, and $\eta_8 / \eta_{16}$!
   - Also check whether $P_{16}(c)$ has a hidden Chebyshev / cosine-substitution factorization or palindromic/cyclotomic structure when written in $s = \sqrt{2-2c}$ or $t = 2c$!

4. **Deliverables in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p677_reinhardt_sturm_hierarchy/`:**
   - `verify_p677_reinhardt_sturm.py` (exact `int`/`Fraction`, 0 floats, 0 bare `assert`s — pure Python standard library ONLY so `-I -B` works cleanly everywhere!), emitting `P677_REINHARDT_STURM_CERT.json`.
   - Run `3× -I` (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`), confirming bit-identical SHA-256 and `all_checks_passed: true`.
   - Run `$HOME/.local/bin/aletheia audit-check --safety-scan` on `verify_p677_reinhardt_sturm.py`, `P677_REINHARDT_STURM_CERT.json`, and `FINDINGS.md` (all MUST PASS).
   - Write compact `FINDINGS.md` (`<=30` lines) + concise `<=10`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p677_reinhardt_sturm_receipt.txt`.
