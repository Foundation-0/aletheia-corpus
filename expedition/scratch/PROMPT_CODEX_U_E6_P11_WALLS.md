Frontier exact-number-theory falsification & second-wall excavation strike: **`U-E6-P11` — Testing the $K = p - 1$ Faulhaber Wall Prediction at $p = 11$ ($K = 9$ vs $K = 10$, `62 vs 63`, `11r - 37`) and Hunting Higher Walls ($K = 5..10$ at $p = 5$, $K = 7..8$ at $p = 7$, and Genus-1 `s = 3, 4, 6`)**.

### Primary Source Context to Read First (Ground Truth!)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_tate_twist_w4/FINDINGS.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/track1a_tate_twist_w4/grid.cpp` & `verify.py`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math_to_math_convergence_weave/E6_TROPICAL_CROSSING_PEEL.md` (specifically Section `T2` — the exact Newton-polygon proof of the $K = p - 1$ Faulhaber wall, critical slope $\mu_{\mathrm{crit}}(p) = (p-4)/(p-3)$, and exact prediction at `p = 11, K = 10, r = 9 -> 62 vs 63`!)

### Strict Verification & Hygiene Rules
- Exact integer / `Fraction` / modular arithmetic ONLY (ZERO floating point!).
- ZERO bare `assert` statements in any Python script (`if not ...: raise RuntimeError(...)`).
- Reproducible `3× -I` parity (`PYTHONDONTWRITEBYTECODE=1 python3 -I -B`, `-I -O -B`, `-I -B -W error`) on your final verifier script (`<25s` per run; you may also compile an ultra-fast C++ helper with `g++ -O3` if helpful for the larger `p = 11` / `K = 10` modular checks, verified independently by exact Python spot-checks!).
- **Honest `Law 4`:** If ANY prediction (`p = 11, K = 10 -> 62 vs 63`, `K = 9 -> 0 drops`, or a higher-wall hypothesis) is FALSIFIED or sharper/looser than predicted, report the EXACT minimal counterexample and actual valuation formula!
- Keep `/home/` paths and internal tracking codes out of `FINDINGS.md` and `U_E6_P11_CERT.json` (put them only in the receipt if needed).

### Exact Experimental Targets (Workspace: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/u_e6_p11_faulhaber_walls/`)
1. **Target 1 — Sharp Test of the `T2` `p = 11` Prediction (`K = 9` vs `K = 10`):**
   - For $s \in \{1, 2\}$ ($a = -4$), compute exact $p$-adic valuations of $\big(\prod_{j=3}^K D_j\big) \Delta_r$ at $p = 11$ across representative $(m, n)$ (including $m = -122$ or $m \equiv -1 \pmod{11}$, $m = -1$, $m = 0$, $m = 1$, $m = 6$, etc.):
     - At **$K = 9$ ($< p - 1$):** Test whether the naive triangular bound $10r - 28$ holds with **`0` drops**!
     - At **$K = 10$ ($= p - 1$):** Test whether the bound drops by EXACTLY `-1` from naive $11r - 36$ (`63` at $r = 9$) to **`11r - 37` (`62` at $r = 9$)**! Exhibit explicit minimal drop witness `(p=11, s, m, n, r=9 -> 62 vs 63)` AND check the exact 3-subregime breakdown (`Regime A/B/C`)!
   - Bonus if fast: spot-check **`p = 13, K = 11` (naive $12r - 45$) vs `K = 12` ($13r - 55$ vs predicted $13r - 56$)**!
2. **Target 2 — Hunting the SECOND & HIGHER Faulhaber / von Staudt–Clausen / Artin–Hasse Walls (`p = 5`, `K = 5, 6, 7, 8, 9, 10` and `p = 7`, `K = 7, 8`):**
   - For `p = 5`, $s \in \{1, 2\}$, push $K$ PAST the first wall $K = 4$ all the way through **`K = 5, 6, 7, 8 (= 2p-2), 9 (= 2p-1), 10 (= 2p)`** (for $r$ up to $K$ or $K+1$ as fast exact modular arithmetic allows)!
   - Compute the exact **empirical deficit** $\delta_p(K) = \max_{m, n, r} \Big[\big((K+1)r - \binom{K-1}{2}\big) - v_p\!\big((\prod_{j=3}^K D_j)\Delta_r\big)\Big]$ for EACH $K = 3, 4, 5, 6, 7, 8, 9, 10$ at $p = 5$ (and $K = 3..8$ at $p = 7$)!
   - **CRITICAL QUESTION:** Compare the empirical deficit $\delta_p(K)$ directly against the **exact Newton polygon of $\log T(a)$ AND of $T(a) = \exp(\log T(a))$**!
     - Does $\delta_5(K)$ jump at **`K = 8` (`2p - 2`)**, **`K = 9` (`2p - 1`)**, or **`K = 7`**, and WHY?!
     - Does the **Artin–Hasse / Legendre factorial term $\frac{1}{n!}$ in $T(a) = \exp(\log T(a))$** OR **von Staudt–Clausen $B_{2(p-1)}$** create a **multi-step staircase of Newton-polygon corners** at $d = p, 2p - 1, 2p, \dots, p^2$?!
     - Derive and verify the EXACT closed-form formula for the deficit staircase $\delta_p(K)$!
3. **Target 3 — Does the $K = p - 1$ Wall Appear in Higher-Genus / CM Curves (`s = 3, 4, 6`) OR Other $a \ne -4$ Parameters?**
   - Test `s = 3, 4, 6` (both ordinary and inert primes $p = 5, 7$) with higher iterated $D_k$ / $Q_k$ operators, AND test whether changing the parameter $a$ (e.g. $a \in \{-1, -2, -3, -4, 1, 2\}$) preserves or shifts the $K = p - 1$ wall!
4. **Deliverables:**
   - Save `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/u_e6_p11_faulhaber_walls/verify_faulhaber_walls.py` (`3× -I`, `0` bare asserts, `<25s`) + `U_E6_P11_CERT.json` + concise `FINDINGS.md` (`<=35` lines, verbatim formulas & witnesses).
   - Run `$HOME/.local/bin/aletheia audit-check --safety-scan` on `verify_faulhaber_walls.py`, `U_E6_P11_CERT.json`, and `FINDINGS.md`.
   - Write a compact `<=12`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/u_e6_p11_receipt.txt` with exact verdicts on `p=11` (`K=9` vs `K=10`), the exact `p=5` deficit staircase $\delta_5(3..10)$, any new walls found in `s=3,4,6` / other $a$, script SHA-256, and `3× -I` status.
