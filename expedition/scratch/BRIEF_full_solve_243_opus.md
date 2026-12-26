# Pure-Mathematics Full-Resolution Research Task: Erdős Problem #243 (ALETHEIA-SCOPE: pure-math)

## Objective
Attempt a **complete full resolution** of **Erdős Problem #243** (strictly increasing sequences with rational reciprocal sum and fast growth forcing eventual Sylvester recurrence $a_{n+1} = a_n^2 - a_n + 1$).

## Step 1 — Read Exact Problem Statement & Forum Evidence First (Mandatory)
Read the exact record for `#243` in:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/FULL_SOLVE_CANDIDATES_RANKED.json`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/FULL_SOLVE_CANDIDATES_RANKED.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_live_evidence/extracted.json`
Verify EVERY exact hypothesis ($\lim a_n / a_{n-1}^2 = 1$? $\lim a_n^{1/2^n} > 1$? $\sum 1/a_n \in \mathbb{Q}$? Compare carefully against known theorems of Badea, Erdős–Straus, Duverney, Hančl, etc. cited in the forum comments and `falsification_trap_check`!).

## Step 2 — Mathematical Strategy (Open to BOTH Full Proof AND Full Disproof!)
Think sharply about the exact operator governing rational tails $r_n = \sum_{k=n}^\infty \frac{1}{a_k} = \frac{p_n}{q_n} \in \mathbb{Q}$:
- If $r_n = \frac{p_n}{q_n}$ in lowest terms, then:
  $$r_{n+1} = r_n - \frac{1}{a_n} = \frac{p_n a_n - q_n}{q_n a_n}$$
- Compare $a_n$ with $\lceil 1/r_n \rceil = \lceil q_n / p_n \rceil$ (greedy Egyptian fraction step)!
  - In Sylvester's recurrence, $p_n = 1$ eventually, so $r_n = 1/q_n$ and $a_n = q_n + 1$, giving $r_{n+1} = \frac{1}{q_n(q_n+1)}$ so $q_{n+1} = q_n(q_n+1) = a_n(a_n - 1)$ and $a_{n+1} = a_n^2 - a_n + 1$!
  - What happens when $p_n \ge 2$?
    - Look at the exact size of $p_n$ vs $a_n / a_{n-1}^2 \to 1$!
    - Since $r_n = \frac{1}{a_n} + \frac{1}{a_{n+1}} + \dots = \frac{1}{a_n} \left(1 + \frac{1}{a_n} + O(a_n^{-2})\right)$ (because $a_{n+1} = (1 + o(1)) a_n^2$!!):
      $$\frac{p_n}{q_n} - \frac{1}{a_n} = \frac{p_n a_n - q_n}{q_n a_n} = \frac{1 + o(1)}{a_{n+1}} = \frac{1 + o(1)}{a_n^2}!!$$
    - WAIT A SECOND!! STOP AND STARE AT THAT EQUATION!!
      Let $\Delta_n = p_n a_n - q_n \ge 1$ (positive integer!). Then:
      $$\frac{\Delta_n}{q_n a_n} = \frac{1 + o(1)}{a_n^2} \implies \frac{\Delta_n a_n}{q_n} = 1 + o(1) \implies q_n = (1 + o(1)) \Delta_n a_n!$$
      Wait — plug that into $p_n = \frac{q_n + \Delta_n}{a_n}$:
      $$p_n = \Delta_n \cdot (1 + o(1)) + \frac{\Delta_n}{a_n}!!$$
      WAIT A MINUTE!! Since BOTH $p_n$ and $\Delta_n$ are POSITIVE INTEGERS, does $p_n = (1 + o(1)) \Delta_n$ ALREADY force $p_n \approx \Delta_n$ — wait: what if $p_n$ grows?!
      Check the EXACT numerator reduction $p_{n+1} \mid \Delta_n$!!
      Because $r_{n+1} = \frac{\Delta_n}{q_n a_n}$, in lowest terms $p_{n+1} = \frac{\Delta_n}{\gcd(\Delta_n, q_n a_n)} \le \Delta_n$!!
      HOLD EVERYTHING!!
      - If $a_{n+1} / a_n^2 \to 1$, compare $p_{n+1} \le \Delta_n$ with $\Delta_n = p_n \cdot \frac{a_n^2}{a_{n+1}} (1 + O(1/a_n))$!
      - If $a_{n+1} \ge a_n^2 - a_n + 1$ isn't assumed, can $a_{n+1} / a_n^2 \to 1$ from BELOW ($a_{n+1} = (1 - \varepsilon_n) a_n^2$ with $\varepsilon_n \to 0$) allow $p_n \to \infty$ (yielding an EXPLICIT COUNTEREXAMPLE sequence with $a_{n+1}/a_n^2 \to 1$, $\sum 1/a_n \in \mathbb{Q}$, and NEVER Sylvester!!)?!
      - WHOA!! CHECK THAT IMMEDIATELY!!
        Suppose we TRY to construct a non-Sylvester sequence with $r_n = p_n / q_n \in \mathbb{Q}$, $p_n \to \infty$ slowly (say $p_n \approx \log n$ or $p_{n+1} = p_n + 1$!), by picking $a_n$ slightly SMALLER than $q_n / p_n$? Wait: $a_n$ must be GREATER than $q_n / p_n$ so $p_n a_n - q_n = \Delta_n \ge 1$!
        Wait: if $p_n a_n - q_n = \Delta_n \ge p_n + 1$, then $a_n \ge \frac{q_n + p_n + 1}{p_n}$, so:
        $$r_{n+1} = \frac{\Delta_n}{q_n a_n} \approx \frac{\Delta_n}{p_n a_n^2} \implies a_{n+1} \approx \frac{1}{r_{n+1}} \approx \frac{p_n}{\Delta_n} a_n^2!!$$
        WAIT A SECOND!!
        IF $\Delta_n = p_n + 1$ (so $\gcd(\Delta_n, q_n a_n) = 1$ gives $p_{n+1} = p_n + 1$!), THEN:
        $$\frac{a_{n+1}}{a_n^2} \approx \frac{p_n}{p_n + 1} \longrightarrow 1 \quad \text{AS } p_n \to \infty!!$$
        HOLD ON!! STOP EVERYTHING AND TEST THAT!!
        Wait — if $p_n$ grows linearly ($p_n = n + c$), then $\frac{p_n}{p_n + 1} = 1 - \frac{1}{n+c} \to 1$, AND $\prod \left(1 - \frac{1}{n+c}\right)$ STILL allows $\lim a_n^{1/2^n} > 1$ (because $\sum \frac{1}{n 2^n} < \infty$!!)!
        CHECK THE EXACT CONDITION OF ERDŐS #243 IN `FULL_SOLVE_CANDIDATES_RANKED.json` RIGHT NOW! Does it require $\lim a_n / a_{n-1}^2 = 1$ (in which case choosing $\Delta_n = p_n + 1$ with $\gcd(p_n+1, q_n a_n) = 1$ might literally construct an **EXPLICIT ELEMENTARY COUNTEREXAMPLE** closing `#243`!!), OR does it have a stronger condition?!
        Test BOTH directions (exact counterexample construction AND proof obstruction) rigorously against the EXACT verbatim statement of `#243`!

## Step 3 — Strict Verification Bar
Save all work cleanly in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/full_solve_243/`.
- Check the EXACT verbatim statement and ALL literature/forum notes on `#243` before claiming anything!
- If you achieve a full disproof (explicit counterexample sequence) OR full proof:
  - Write a completely self-contained, airtight mathematical proof checking EVERY quantifier (strictly increasing, exact limit $\lim a_n / a_{n-1}^2 = 1$, exact convergence $\sum 1/a_n = p_1/q_1 \in \mathbb{Q}$, exact proof that $a_{n+1} \ne a_n^2 - a_n + 1$ infinitely often!).
  - Build TWO independent zero-shared-code exact integer/rational verifiers (`0` floats, `0` bare `assert`s, `3/3` R4 parity, `>=25` negative controls) checking finite initial segments and recurrence invariants.
  - Formalize in Lean 4 if elementary and feasible!
- **Honesty Rule:** Never weaken or misread `#243`. If the exact statement has an extra condition that blocks the construction and resists closure, report `STATUS=PARTIAL_UNSOLVED` honestly.

## Step 4 — Compact Receipt
Write `<=25` lines to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/full_solve_243_receipt.txt`:
```
PROBLEM=#243
STATUS=FULL_SOLVE_PROVED | FULL_SOLVE_DISPROVED | PARTIAL_UNSOLVED
CLOSURE_TYPE=COUNTEREXAMPLE | PROOF | EXPLICIT_CONSTRUCTION | OBSTRUCTION_ONLY
EXACT_RESULT=<1-2 crisp sentences>
WITNESS_OR_PROOF_PATH=<path>
INDEPENDENT_ORACLE=PASS | FAIL | NA
NEGATIVE_CONTROLS=<K/K>
LEAN4_STATUS=VERIFIED_0_SORRY | NOT_ATTEMPTED | PARTIAL
R4_PARITY=3/3 | NA
CORE_FLOATS=0
BARE_ASSERTS=0
PYCACHE=0
HONEST_CONFIDENCE=HIGH | MEDIUM | LOW
KNOWN_GAPS_OR_CAVEATS=<none or exact description>
```
