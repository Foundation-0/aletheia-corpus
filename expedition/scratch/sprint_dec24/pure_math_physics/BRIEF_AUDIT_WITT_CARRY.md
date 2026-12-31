# Hostile Blinded Mathematical & Verification Audit: All-Prime Witt-Carry Obstruction & Global-Locus Converse Refutation Bundle

You are performing a completely independent, hostile, read-only adversarial audit of the pure-mathematics bundle in your current working directory.

## Scope & Instructions
Inspect EVERY Python verification file, independent oracle, mutation harness, R4 runner, manifest/receipt, and Markdown report (`README.md`, `STUDY_REPORT.md`, etc.) in the snapshot. Do not trust claims in receipts or prose; check every mathematical proof, finite-field / integer-arithmetic computation, tangent-rank and dual-pairing calculation, vanishing theorem, and converse refutation directly from source code (and by executing independent checks if shell execution is available in your sandbox; if read-only without shell, verify directly by full source inspection).

Specifically audit:
1. **Mathematical Soundness & Proof Completeness:**
   - Is the binary 28-term Fano witness in 3x7x7 over F_2 mathematically valid (exact tangent rank 146/147, dual pairing 1 mod 2, carry outside tangent span, identical global union despite nonzero carry)?
   - Does the odd-prime (10p+2)-term construction in 3x(2p+2)x(2p+2) actually hold universally for all odd primes p (not just the tested p in {3,5,7,11}), and are all edge cases / divisibility conditions proved rigorously without hidden assumptions?
   - Are the length-7 vanishing proof (139 support patterns) and thin-mode vanishing proof (dim <= 2, 2048 binary pencils) complete, non-vacuous, and free of symmetry-reduction omissions?
   - Does the converse refutation strictly disprove the claimed converse?
2. **Exact-Arithmetic Verification & Zero-Shared-Code Independence:**
   - Are both primary and independent verifiers strictly exact-arithmetic (`int`, `fractions.Fraction`, Bareiss/exact linear algebra, zero floats, zero bare `assert`s)?
   - Is the independent oracle genuinely independent (not re-implementing the same subtle bug or skipping edge checks)?
3. **Mutation Harness & R4 Sealing:**
   - Do mutations alter the underlying mathematics/logic (not merely test assertions), and are unexpected exceptions strictly excluded from semantic kills (0 crash-as-kill)?
   - Does `run_r4.py` enforce 3-mode `-I -B` / `-I -O -B` / `-I -B -W error` byte-identical parity, complete `SHA256SUMS.txt` inventory, read-only `--check` (no overwriting receipts/certs during `--check`), and host-path/hygiene cleanliness?
4. **Prose & Release Hygiene:**
   - Do Markdown documents match every exact number, prime range, theorem hypothesis, and scope boundary in code with zero overclaiming, zero local machine paths, and zero internal tracking IDs?

## Required Output Format (Stdout Only — Read-Only Environment)
Do NOT attempt to write or modify any files. Start your final response with this exact single header line:
`VERDICT: PASS | P0:0 | P1:0 | P2:0` (replacing verdict with `PASS`, `PASS_WITH_FIXES`, or `FAIL`, and counts with exact integers).

Then report:
- **P0 (Blocking mathematical, soundness, or verification-cheating defects)** with `file:line`, concrete counterexample, and exact fix.
- **P1 (Material correctness, completeness, or coverage defects)** with `file:line`, concrete failure mode, and exact fix.
- **P2 (Minor clarity, wording, or hygiene nits)** with `file:line` and concise fix.
- **Verified Strengths** (brief concrete list of invariants and theorems confirmed directly from source).
