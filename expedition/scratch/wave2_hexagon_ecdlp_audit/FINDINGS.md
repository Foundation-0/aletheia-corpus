# W2-1 · Hexagon 2612.02490v1 · Partial audit

**Decision** — No basis here for a public refutation, a `math0` PR or a lattice-algorithm salvage claim.
I did not validate or refine the proposed ECDLP attack. No mathematical counterexample is claimed.
`L` means `ec_dlog_lean/ec-dlog-lean-v1/lean/ec-dlog-lean/`. `T` means `evidence/tex/`.

1. **Lean · N1 static checks passed. Proof validity open here.**
   The tagged subtree matches all 566 files. See `ec_dlog_lean/ref.json:2–8` and `runs/base.txt:3–10`.
   The two headers have existential constants at `L/certified/ECSolve/Verification.lean:30,35`.
   The machine and clock precede the input. The bound counts TM0 steps at `L/certified/ECSolve/Specification.lean:73–96`.
   Zero unmasked marker hits across 527 Lean files. The 18 archived axiom lists agree at `L/verification/axioms.txt:1–18`.
   Lean 4.30.0-rc2 was absent from `ec_dlog_lean/installed.txt:1–10`. No build or proof replay ran.

2. **Shoup and Proposition 3.2 · N0 scope only.**
   `T/nets.tex:115–121` states a support equivalence. Shoup’s experiment is at `evidence/shoup.pdf`, p. 4, Theorem 1.
   No simulation or contradiction established. Proposition 3.2 and Lemmas 4.1 and 6.1 received no algorithmic tests.

3. **Explicit bound · N1 transcription checked. Runtime open here.**
   `../portal_hexagon_2612_02490/REPORT.md:21` omits the radical in `T/main.tex:79` and `T/introduction.tex:11`.
   Recovered `T/cost.tex`. Equation (10.5) is `T ≤ D_* (Y^10 + Y^6 n^(d/2))` at lines 150–152.
   Line 177 describes conditional supplementary checks. No crossover or broken inequality established.
   Saroha addresses ePrint 2026/3020 at `../portal_hexagon_2612_02490/eprint3145.html:217`.

4. **Gaussian · N0 identities and N1 examples. Complexity open here.**
   The cited Elkies–Kieffer v2 factor is `2^O(g log² g)` at `T/gaussian.tex:12` and `evidence/ek-page3.txt:26–29`.
   Five independent fixed values use rational bounds or exact symmetry at `verify_hexagon_claims.py:279–335`.
   These do not test the algorithms or time bounds of A.1 or 9.1 at `T/gaussian.tex:3–10` and `T/windows.tex:3–16`.

**Three-mode parity passed for these checks only.** See `runs/SHA256SUMS:1–4` and `runs/base.txt:11–18`.
No push, PR or publication.
