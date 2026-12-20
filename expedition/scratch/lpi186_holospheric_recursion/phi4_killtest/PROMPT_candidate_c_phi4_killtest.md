# Fast Exact Kill Test — Candidate C: $\Phi_4$ Second Davenport Peak ($m=6$) & Higher-Rank Break ($R=3$)

## Mission
Execute the preregistered falsifiable kill test from our Dec-20 Holospheric Recursion & `math0#274` SOP-27 peel inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi186_holospheric_recursion/phi4_killtest/`:

1. **Rank-2 Kill Test at $m = 6$ ($n = 6^3 + r = 216 + r$ for $r = 1, 2, 3, 4, 5, 6$):**
   - Compute exact $\mu(n, 2, 3)$ (or prove exact lower/upper bounds on $\mu(n, 2, 3)$ vs $q = m^2 = 36$) for $n = 217, 218, 219, 220, 221, 222$!
   - **Kill gate:** Does the cliff persist for ALL $1 \le r \le 5$ ($\mu(216+r, 2, 3) < 36$) AND break at **$r = 6$** ($n = 222 = 6 \cdot 37 = 6 \Phi_4(6)$ achieving $\mu(222, 2, 3) \ge 36$, and even $= 36$)?
   - Check the explicit CRT product witness on $\mathbb{Z}/6\mathbb{Z} \times \mathbb{Z}/37\mathbb{Z}$ directly AND test whether ANY $q = 36$ witness exists for $n = 217..221$ (optimize canonical cyclic-kernel search cleanly in pure exact integer Python!).
   - Also check general $m \ge 2$ constructive lower bound: does the CRT lift of the rank-1 kernel $(-m, 1)$ in $C_{m^2+1}$ ALWAYS give an explicit $q = m^2$ witness in $C_{m(m^2+1)}^2$ (proving $\mu(m(m^2+1), 2, 3) \ge m^2$ for ALL $m \ge 2$!)? Test explicitly for $m = 2, 3, 4, 5, 6, 7, 8, 9, 10, \dots, 30$ AND find the exact closed-form generator triple $(g_1, g_2, g_3)$ in $\mathbb{Z}/(m^3+m)\mathbb{Z}^2$!!
2. **Higher-Rank Discriminant ($R = 3$, $m = 2$, peak $n = 2^4 = 16$, $q = 2^3 = 8$):**
   - Compute exact $\mu(n, 3, 4)$ for $n = 16, 17, 18, 19, 20, 21, 22, 24$ to discriminate whether the rank-3 cliff breaks at $r = m = 2$ ($n = 18$), $r = m^2 = 4$ ($n = 20$), or $r = m^3 = 8$ ($n = 24$)!
   - Also check the general-$R$ CRT lift on $n = m(m^R + 1)$ or $n = m^k(m^{R+1-k} + 1)$!

## Output & Verification
- Write `verify_phi4_killtest.py` (ZERO floats, ZERO `math`, ZERO bare `assert`s — raise `RuntimeError`), run 3-mode R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`), verify byte-identical SHA-256.
- Write concise `<=28`-line receipt at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi186_holospheric_recursion/phi4_killtest/RECEIPT.md` with exact verdict (`SURVIVES` or `FALSIFIED`), exact values for $m=6$ and $R=3, m=2$, closed-form generator formula if proved, and 3-mode R4 SHA-256.
