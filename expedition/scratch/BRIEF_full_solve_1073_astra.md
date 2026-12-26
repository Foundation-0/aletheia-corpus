# Pure-Mathematics Full-Resolution Follow-Up: Erdős Problem #1073 (Astra Ultra)

## Objective
Attempt a **complete full resolution** of **Erdős Problem #1073**:
Let $A(x)$ be the number of composite integers $u < x$ such that $u \mid n! + 1$ for some $n \ge 1$. Determine whether $A(x) \le x^{o(1)}$ (verify exact statement on `erdosproblems.com/1073`!).

## Step 0 — Absorb Prior Investigation (Do Not Redo Prior Work)
Read the prior brief, dossier, and ALL files already produced by the prior Opus run:
- Dossier: `#1073` section of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/WAVE2_FULL_SOLVE_TARGETS.md`
- Prior working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_1073/` (`analysis/`, `census/`, `controls/`, `ext_oeis/`, `heuristic/`, `lean/`, `oracle/`, `parity.sh`).
The prior Opus run reached its 30-minute cap right after building the census, heuristic/exponential-sum analysis, oracle, controls, Lean skeleton, and `parity.sh` (before writing `REPORT.md`). Absorb everything it computed so you immediately build strictly beyond it!

## Step 1 — Full-Closure Mathematical Investigation
Work inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_1073_astra/`.
- Confirm live-open status on `erdosproblems.com/1073`, `teorth/erdosproblems`, `humanfia/math`, `1337isnot1337/solved-conjectures`, and `0thernes`.
- Push hard on BOTH directions:
  1. **Unconditional Upper Bounds on $A(x)$:** Note $u < x$ composite with $u \mid n! + 1$ implies every prime factor $p \mid u$ satisfies $p > n$ AND $n! \equiv -1 \pmod p$, so $n < P^-(u) \le \sqrt{u} < \sqrt{x}$! Even better: for $u = p_1 \cdots p_r$ ($r \ge 2$), $u \mid n!+1$ means $u$ is a composite divisor of $n!+1$ in $(n^2, x)$!
     - What is the sharpest **unconditional** upper bound on $A(x)$? Can you beat trivial $O(x^{1/2})$ or $x^{1/2+o(1)}$? Check $A(x) = \sum_{n < \sqrt{x}} \#\{\text{composite } u < x : u \mid n! + 1\}$ — remember how many divisors $n!+1$ can have below $x$ (via $u \le x$ and $P^-(u) > n$: every such $u$ has $\Omega(u) \le \frac{\log x}{\log(n+1)}$!!)!
     - WAIT A SECOND! Look at that exact factorization bound:
       If $n \ge x^{\alpha}$, then $u < x$ with $P^-(u) > n \ge x^\alpha$ has AT MOST $\lfloor 1/\alpha \rfloor$ prime factors! And for fixed $n$, how many primes $p > n$ can divide $n!+1$? Wait: $n! + 1 \le n^n$, so $\omega(n!+1) \le n$ — wait: for $n = x^{\alpha}$, there are $\le \binom{n}{2}$ semiprimes, which is too big unless we ALSO count across $n$!
     - What about fixing $u$ vs fixing $n$, or Wilson primes ($u = p^2 \mid (p-1)!+1$), or **exact counting of $A(x)$** by combining:
       (i) large $n$ (say $n > x^{\theta}$): use the exact divisibility / exponential-sum / multiplicative-order / smooth-shift / divisor-bound machinery;
       (ii) small $n$ ($n \le x^{\theta}$): use exact counting of $n$-rough divisors of $n!+1$ below $x$!
     - Test carefully whether ANY unconditional power saving $A(x) \ll x^{c}$ (with $c < 1$ or $c < 1/2$ or $c < 1/3$!) or conditional GRH/abc/Elliott–Halberstam bound is provable!
  2. **Lower Bounds / Structure of Witness Families & Exact Census:**
     - What does the exact census of $A(x)$ (and Opus's exponential-sum heuristic + `ext_oeis/` data) show? Are there algebraic families of composite $u \mid n!+1$ (e.g., $n!+1$ with two factors $p q < x$ where $n!+1$ itself is small, i.e., $n!+1 < x$ gives at most $O(\log x / \log\log x)$ values of $n$!)?
     - Isolate the exact analytic/algebraic barrier to $A(x) \le x^{o(1)}$ (e.g., bounding pairs of primes $p, q$ with $pq < x$ and $n! \equiv -1 \pmod{pq}$ for a common $n < \min(p,q)$ — notice this is a **2-prime Wilson-type coincidence**!).
- Wrap every compiled helper with `timeout -k 5 <seconds>` and guarantee ZERO child processes survive exit.

## Step 2 — Rigorous Verification Standard
- Write `REPORT.md`, two independent zero-shared-code exact-integer verification oracles (`0` floats in core, `0` bare `assert`s, `>= 25` negative controls, `3/3` R4 parity, `PYCACHE=0`), and Lean 4 formalization (`0 sorry`, `leanchecker --fresh` RC=0) for all proved theorems/lemmas (building on Opus's `lean/` if clean).

## Step 3 — Compact Receipt (<= 20 Lines)
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/full_solve_1073_astra_receipt.txt` with exact fields `PROBLEM=#1073`, `PRIOR_MODEL_DIR=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_1073`, `STATUS`, `CLOSURE_TYPE`, `PRIOR_ART_CHECK`, `EXACT_RESULT`, `WITNESS_OR_PROOF_PATH=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_1073_astra/REPORT.md`, `INDEPENDENT_ORACLE`, `NEGATIVE_CONTROLS`, `LEAN4_STATUS`, `R4_PARITY`, `CORE_FLOATS=0`, `BARE_ASSERTS=0`, `PYCACHE=0`, `HONEST_CONFIDENCE`, `KNOWN_GAPS_OR_CAVEATS`.
