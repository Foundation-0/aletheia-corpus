# Independent Adversarial Mathematical Audit — Coprime Divisor Gaps (#1100) & Binomial Carry Sieve (#1095)

You are an independent adversarial referee auditing the mathematical proofs and verification scripts in `erdos_1100_1095/` (`README.md`, `carry.md`, `chambers.md`, `fibonacci.md`, `carry.py`, `chambers.cpp`, `fibonacci.py`, `verify.py`, `independent.py`, `independent_orders.py`, `replay.py`, `mutations.py`, `certificate.json`).

## Primary Audit Targets (Highest Priority)
1. **Asymptotic Upper Bound on Erdős #1095 (`carry.md`):**
   - Audit EVERY step of the proposed proof of $\limsup_{k \to \infty} \frac{\log g(k)}{k} \le 1 - \gamma - \log(\pi/4)$ (improving on the classical LCM exponent `1`).
   - Check specifically:
     (a) Exact definition of the centred bad-prime indicators, Kummer carry inequalities, and CRT/short-interval discrepancy ($K^j/T$ bound — verify whether independence is secretly smuggled or genuinely avoided!).
     (b) Truncation at degree $d = \lceil \mu + N^{5/6} \rceil$, exact cancellation on failed coordinates except at the truncation shell, orthogonality after squaring, fourth-moment estimate on the boundary shell, and the exact prime-omission optimization yielding $1 - \gamma - \log(\pi/4)$!
     (c) Any hidden constant blowup, interval length vs prime-power cutoff mismatch, $p \le k$ prime-power vs prime confusion (Kummer carries for $p^e \le k$!), or sign/factor-of-2 error!
2. **Exact Frontier Value `G(8) = 62` on Erdős #1100 (`chambers.md`, `chambers.cpp`, `independent_orders.py`, `fibonacci.md`):**
   - Audit the lower-bound witness attaining `62` (is it a genuine squarefree $8$-prime integer with exact $62$ coprime consecutive divisor pairs?) AND the upper-bound proof (`<= 62` via dual suffix-potential relaxation + `128` surviving score-`63` orders failing a common exact zero-sum linear trade — check for any missing symmetry case, pruning bug, or unsound relaxation!).

## Output Format (Concise Referee Verdict)
Return a structured adversarial referee report with:
- `VERDICT_1095_ASYMPTOTIC`: `PASS` | `PASS_WITH_MINOR_FIX` | `FAIL_GAP_FOUND`
- `VERDICT_1100_G8_EXACT`: `PASS` | `PASS_WITH_MINOR_FIX` | `FAIL_GAP_FOUND`
- `MINIMAL_COUNTEREXAMPLE_OR_GAP`: Exact equation, file:line reference, and whether any gap is repairable or fatal.
- `JOINT_PR_READINESS`: `READY` | `REPAIR_FIRST` | `HOLD`
- Concise bulleted line-by-line audit findings (`<=50` lines total).
