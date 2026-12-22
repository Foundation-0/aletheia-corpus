Task: Public pure mathematics and standalone pure-Init Lean 4 breakthrough strike on Exact Collatz Cycle Diophantine Obstructions & Parity-Vector Exclusion Theorems (`Foundation-0/math0` target, inspired by `pml777/collatz-cycle-bound`).
Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi272_opus56_math/collatz`.
Strict rules: Pure math & formal verification ONLY. Zero em/en dashes. Zero bare `assert`s. Zero `sorry`. Compile Lean strictly via single-file `~/.elan/bin/lean <file.lean>` (do NOT run `lake build`). Claim ZERO full proof of the Collatz conjecture (strict Law 4 honesty!).

Mathematical Target (Exact Certified Algebraic Obstructions for Non-Trivial Collatz Cycles):
For a positive integer cycle of odd length `k >= 1` and total halving count `S >= 1` (`2^S > 3^k`), the Bohm-Sontacchi / Steiner exact cycle equation is:
  `(2^S - 3^k) * x_0 = sum_{i=0}^{k-1} 3^{k-1-i} * 2^{A_i}` with `0 = A_0 < A_1 < ... < A_{k-1} < S`.
Deliverables:
1. **Standalone Zero-Axiom Pure-Init Lean 4 (`CollatzCycleObstructions.lean`, ZERO imports, ZERO `sorry`, `#guard_msgs in #print axioms` targeting `[]`):**
   Formally prove a tight suite of exact Diophantine cycle-exclusion theorems (zero floats, pure `Nat`/`Int`):
   - **Exact Bohm-Sontacchi Cycle Equation & Positivity/Bounds:** Derive the exact cycle identity from iterated `T(x) = (3x+1)/2^{a_i}`, prove `2^S > 3^k` for any positive cycle, and prove the exact universal cycle minimum/maximum sandwich inequalities:
     `3^k - 2^k <= (2^S - 3^k) * x_0` (Wait: verify the EXACT sharp lower & upper bounds on `sum 3^{k-1-i} 2^{A_i}` for strictly increasing `0 = A_0 < A_1 < ... < A_{k-1} <= S-1`! Specifically:
     Lower bound `A_i = i` gives `sum 3^{k-1-i} 2^i = 3^k - 2^k`;
     Upper bound `A_0 = 0, A_i = S - k + i` gives `3^{k-1} + 2^{S-k+1} * (3^{k-1} - 2^{k-1})`!)
   - **Exact 1-Circuit (Steiner) Uniqueness Theorem (`m = 1`):** Prove in pure-Init Lean 4 that any positive 1-circuit cycle (`A_i = i` for `i < k`) forces `(2^S - 3^k) | (3^k - 2^k)`, hence `2^S - 3^k <= 3^k - 2^k` (for `x_0 >= 1`), and derive the exact sharp structural obstruction `2^S + 2^k <= 2 * 3^k`, plus prove explicitly that for ALL `1 <= k <= 12` (or via exact divisibility / 2-adic / 3-adic congruences), the ONLY positive 1-circuit cycle is the trivial `{1}` cycle `(k=1, S=2, x_0=1)`!
   - **Exact Small-Length Non-Existence (`k = 1, 2, 3, 4, 5`):** Prove completely axiom-free in pure-Init Lean 4 that there is NO non-trivial positive integer Collatz cycle with `k in {1, 2, 3, 4, 5}` odd steps (using exact upper-bound `S` caps + finite case elimination over `S` and `A_i` — completely unconditional over ALL `x_0 >= 1` and ALL `S >= 1`!!).
   - **Exact `p`-adic / 3-adic Invariant & Sign-Flip Obstruction:** Prove `gcd(2^S - 3^k, 6) = 1` and exact `mod 3`, `mod 4`, `mod 8` congruence constraints on any hypothetical cycle.
   Compile strictly with `~/.elan/bin/lean` exit code 0!
2. **Independent 3-Mode R4 Exact-`int`/`Fraction` Python Verifier (`verify_collatz_cycles.py`):**
   - Independently verify ALL algebraic inequalities, ALL `k <= 10` non-trivial cycle exclusions (and 1-circuit / 2-circuit exclusions up to `k <= 200` using exact `int` arithmetic and continued-fraction convergents of `log_2(3)` via exact rational Stern-Brocot / `2^S` vs `3^k` integer comparisons — ZERO floats!), and verify 3-mode R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare asserts).
3. Write a concise <=35L report `REPORT_LPI272E_COLLATZ.md` with exact theorem names, axiom lists, `k` exclusion horizon, SHA-256 hashes, and strict Law-4 honesty (`0` claim of full Collatz proof).
