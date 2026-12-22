# Positive-part differences, Round 2 summary

- **Exact values, every dimension:** h(1..10) = 1, 2, 3, 4, 5, 6, 6, 7, 8, 8. New: h(8) = 7, h(9) = 8, h(10) = 8 (N2 candidate, exact; no new literature search).
- **h(n) = n - 1 holds only at n = 7, 8, 9 in this range.** It fails at n = 10.
- **h(11) = 9 is provisional:** the upper bound is exact, but the lower bound rests on one exhaustive compiled run that the verifier does not reproduce.
- **Verifier SHA-256:** `bff41f199fe26d3f1b6b502c18eb921b06bb05dc218e069a9374bddcd59463a5` (`verify_posdiff_why_peel.py`)
- **3-mode R4 parity: PASS.** All exit 0 with identical output (SHA-256 `311ad3ab...eb58a4`), about 8.5 s each. No `assert`, no floats.
- **Repair:** the inherited verifier had no entry point, so it exited 0 without checking anything. A driver was added before the parity runs.

**Bedrock**
- Upper side, proved: the band L-1 <= a+b <= L+1 in [0,L]^2 has 3L+1 points and 2L+2 values. L = 2 gives (7, 6) and L = 3 gives (10, 8).
- Lower side, certified: a finite classification that covers all dimensions. No short conceptual reason is known.
- The threshold is d = 2, where incomparable pairs first exist. Helly and Radon play no role.

**Top 2 unlocks**
1. Confirm h(11) = 9 with independent code, then classify 9 values to decide h(12) and h(13), each 9 or 10.
2. Formalize the band theorem in Lean for the math0#307 follow-up, then h(8) >= 7 by a decision tree with linear certificates.
