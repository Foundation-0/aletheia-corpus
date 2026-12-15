Exact-$\mathbb{Z}/\mathbb{Q}$ Cross-Portal Discovery Probe: **`P677` (`Wangzhonghan311/reinhardt16` — Bingane–Audet Isodiametric 16-gon Degree-12 Polynomial) × `Foundation-0/incentre-lattices` Exact Algebraic Sturm-Chain Hierarchy ($n = 4, 6, 8, 16$)**!

Output directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p677_reinhardt_sturm_hierarchy/`.

PACING DIRECTIVE: Keep context reads under 80 lines each and begin writing `verify_p677_reinhardt_sturm.py` within your first 4 tool turns so the full `3× -I` run, `FINDINGS.md`, `audit-check`, and receipt finish well inside budget.

CONTEXT TO INSPECT FIRST (keep short):
1. Check `P677` entry in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md` (`rg -n -C 5 "P677"`).
2. Check if any Reinhardt / polygon files exist in `[REDACTED_SECRET:unix_home_path]/Projects/incentre-lattices` (`ls` only, <=20 lines).

SCIENTIFIC OBJECTIVE (EXACT $\mathbb{Z}/\mathbb{Q}$ ARITHMETIC ONLY — `int` and `fractions.Fraction`, ZERO floats, ZERO bare `assert`s):
1. **Exact-$\mathbb{Q}$ Sturm Sequence Engine (Zero Floats!):**
   - Implement an exact rational polynomial ring $\mathbb{Q}[x]$ and exact **Sturm sign-variation root counter** $V(a) - V(b)$ (clearing denominators / primitive parts in exact `int`) to certify **existence AND uniqueness** of a real algebraic root in an exact rational bracket $[a, b]$ with width $< 10^{-30}$ (or arbitrary precision via exact rational bisection!), PLUS exact rational sign evaluation of $P(x)$ at endpoints.
2. **Exact Algebraic Perimeter Hierarchy for Unit-Diameter Convex $n$-gons ($n = 4, 6, 8, 16$):**
   - **$n=4$ (Baseline degeneracy):** Regular square perimeter $2\sqrt{2}$ ($P^2 = 8$), achieved by a continuous 1-parameter family of orthodiagonal unit-diameter quadrilaterals (verify exact algebraic identity $s_1+s_2+s_3+s_4 \le 2\sqrt{2}$ via Cauchy–Schwarz / exact squared-perimeter bound).
   - **$n=6$ (Exact Graham–Reinhardt Hexagon — Area vs Perimeter Distinction!):**
     - **CRITICAL Law-2/3 check:** Does ANY unit-diameter hexagon beat the regular hexagon's **perimeter** ($3$), or did Reinhardt prove that **every $n$ with an odd prime divisor** achieves max perimeter $2n \sin(\pi/(2n))$? Wait: **CHECK THIS EXACTLY!!**
       - Regular $n$-gon of diameter $1$: for **odd $n$**, regular $n$-gon has perimeter $2n \sin(\pi/(2n))$ (Reinhardt 1922 proved this IS optimal for all odd $n$!).
       - For **even $n$ with an odd factor** ($n = 6, 10, 12, \dots$, e.g. $n=6 = 2 \cdot 3$): regular $6$-gon has diameter $1 \implies$ side length $1/2 \implies$ perimeter **$3.0$**, whereas Reinhardt (1922) proved there is an **optimal isodiametric 6-gon** (with an equilateral-triangle Reuleaux skeleton!) achieving strictly greater perimeter $2 \cdot 3 \cdot \sin(\pi/6)$? Wait: $6 \cdot 2\sin(\pi/12) = 12 \sin(15^\circ) = 3(\sqrt{6}-\sqrt{2}) \approx 3.1058285 > 3$!! YES!! For $n = 2m$ with odd $m \ge 3$ (like $n=6$), the **regular $2m$-gon has perimeter $2m \cdot 2\sin(\pi/(2m))? $ No, circumdiameter $1 \implies$ side $ = \sin(\pi/(2m))$, perimeter $ = 2m \sin(\pi/(2m))$** ($n=6$: $6 \sin(\pi/6) = 3.0$), whereas Reinhardt's optimal $6$-gon reaches $2n \sin(\pi/(2n)) = 12 \sin(\pi/12) = 3(\sqrt{6}-\sqrt{2}) \approx 3.10583 > 3$!
       - **ONLY powers of 2 ($n = 2^m \ge 4$)** CANNOT reach the Reinhardt upper bound $2n \sin(\pi/(2n))$!
         - $n = 4$: regular $4$-gon perimeter $4\sin(\pi/4) = 2\sqrt{2} \approx 2.8284 < 8\sin(\pi/8) \approx 3.0615$.
         - $n = 8$: regular $8$-gon perimeter $8\sin(\pi/8) \approx 3.06147$; **Audet–Hansen–Messine (2007) optimal Reinhardt 8-gon** achieves perimeter $P_8^* \approx 3.121147 > 3.06147$ (strictly below the unachievable Reinhardt cap $16\sin(\pi/16) \approx 3.121445$!) controlled by an **EXACT integer minimal polynomial**! Derive & verify the exact Audet–Hansen–Messine 8-gon polynomial in $\mathbb{Z}[x]$ from the exact geometric system (diameter-graph chord angles $\alpha_i$, $\sum \alpha_i = \pi/2$, perimeter $P = 2 \sum \sin(\alpha_i/2)$ or cosine variable $c$!), prove its unique root by exact Sturm sequence, and certify $P_{\mathrm{reg},8}^2 < (P_8^*)^2 < (16\sin(\pi/16))^2$ in exact $\mathbb{Q}$!
         - $n = 16$: Verify `P677`'s exact **Bingane–Audet 16-gon degree-12 minimal polynomial** (look up its exact coefficients from `P677` notes / derive from the exact Bingane–Audet 16-gon chord-angle system if stored locally, or check `frontier_portals.md` / cached `palomar` metadata; NEVER hallucinate coefficients — if the exact deg-12 polynomial isn't cached locally, derive & certify the exact $n=4, 6, 8$ + general $n=2^m$ **Reinhardt gap** $2n\sin(\pi/(2n)) - n\sin(\pi/n)$ & exact Mossinghoff/Bingane algebraic lower-bound family for $n=16$ from first principles!).
3. **5-Lens Neighbor Excavation (`U-1..U-5`):**
   - Compare **exact algebraic degree growth** of the optimal isodiametric $2^m$-gon perimeter polynomial across $m = 2, 3, 4$ ($n = 4, 8, 16$), AND test the **exact Reinhardt deficit ratio** $\frac{2n\sin(\pi/(2n)) - P_n^*}{2n\sin(\pi/(2n)) - n\sin(\pi/n)}$ in exact rational intervals — quantifying how tightly the optimal $2^m$-gon hugs the unachievable Reinhardt ceiling $2n\sin(\pi/(2n))$!
4. **Deliverables in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p677_reinhardt_sturm_hierarchy/`:**
   - `verify_p677_reinhardt_sturm.py` (exact `int`/`Fraction`, 0 floats, 0 bare `assert`s), emitting `P677_REINHARDT_STURM_CERT.json`.
   - Run `3× -I` (`-I -B`, `-I -O -B`, `-I -B -W error`), confirming bit-identical SHA-256 and `all_checks_passed: true`.
   - Run `$HOME/.local/bin/aletheia audit-check --safety-scan` on `verify_p677_reinhardt_sturm.py`, `P677_REINHARDT_STURM_CERT.json`, and `FINDINGS.md` (all MUST PASS).
   - Write compact `FINDINGS.md` (`<=30` lines) + concise `<=10`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p677_reinhardt_sturm_receipt.txt`.
