# Hostile Blinded Mathematical, Lean & Verification Audit: Exact Upper Bound A(27,6,11) <= 65719 for Binary Constant-Weight Codes

You are performing a completely independent, hostile, read-only adversarial audit of the pure-mathematics and Lean 4 verification bundle in your current working directory.

## Scope & Instructions
Inspect EVERY file in the snapshot: `verify_a27_6_11.py`, `independent_checks.py`, `mutate_a27_6_11.py`, `run_r4.py`, `A27_6_11.lean`, `MANUSCRIPT.md`, `README.md`, `a27_6_11_certificates.json`, `R4_RECEIPT.json`, and `SHA256SUMS.txt`. Do not trust claims in receipts or prose; check every mathematical proof step, exact-integer/rational inequality, Lean theorem statement and proof, mutation check, and R4 gate directly from source (and by executing checks if shell execution is available; if read-only without shell, verify completely from source).

Specifically audit:
1. **Mathematical Soundness of `A(27,6,11) <= 65719`:**
   - Check the exact Johnson / integer-variance / multiplier inequality derivation from first principles! Is the necessary inequality truly valid for EVERY binary constant-weight code of length 27, weight 11, minimum Hamming distance 6 and size $M$?
   - Check the exact boundary $M = 65720$ (deficit `531063658125/1156 > 0`), the monotonicity / reduction for ALL $M \ge 65720$ (does failing at `[65720, 66079]` truly cover ALL $M \ge 65720$, e.g. by shortening/puncturing or direct monotonicity for every $M \ge 65720$ without gaps?!), and the multiplier optimality claim (`t = 19/68`, `H(t) = 800/86411`).
   - Check the prior-art comparison numbers (`66078` and `65756` at `t = 0`) for exact honesty and accuracy.
2. **Lean 4 Kernel Proof (`A27_6_11.lean`):**
   - Are the 15 theorems mathematically non-vacuous (do they actually formalize the combinatorial bound / arithmetic contradiction rather than mere arithmetic tautologies)? Check for any `sorry`, `axiom`, `native_decide`, or hidden assumptions!
3. **Independence, Mutations & R4 Sealing:**
   - Is `independent_checks.py` genuinely independent (zero circular witness reuse, pure exact integer arithmetic, zero bare `assert`s)?
   - Do the 50 planted mutations in `mutate_a27_6_11.py` alter genuine mathematics/logic (not assertions), and are unexpected exceptions strictly excluded from semantic kills (0 crash-as-kill)?
   - Does `run_r4.py --check` leave all certificate/receipt files untouched (strictly read-only `--check`), enforce byte-identical 3-mode `-I` parity, verify complete `SHA256SUMS.txt` coverage, and reject host paths / internal IDs?
4. **Prose & Release Hygiene (`MANUSCRIPT.md`, `README.md`):**
   - Do all numbers, formulas, citations, and scope qualifiers match code exactly with zero overclaiming, zero local filesystem paths, and zero internal IDs?

## Required Output Format (Stdout Only — Read-Only Environment)
Do NOT attempt to write or modify any files. Begin your final response with this exact single header line:
`VERDICT: PASS | P0:0 | P1:0 | P2:0` (replacing verdict with `PASS`, `PASS_WITH_FIXES`, or `FAIL`, and counts with exact integers).

Then report:
- **P0 (Blocking mathematical, Lean, soundness, or verification-cheating defects)** with `file:line`, concrete counterexample, and exact repair.
- **P1 (Material correctness, completeness, or coverage defects)** with `file:line`, concrete failure mode, and exact repair.
- **P2 (Minor clarity, wording, or hygiene nits)** with `file:line` and concise fix.
- **Verified Strengths** (brief concrete list of exact theorems and invariants verified directly from source).
