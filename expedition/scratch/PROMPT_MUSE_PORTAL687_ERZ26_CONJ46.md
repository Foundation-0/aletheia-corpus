You are running a clean-room exact-Z/Q mathematical probe on **Portal 687** (`[ERZ26]` Conjecture 4.6 — log-concavity of big-descent polynomials $B_n(t; 123, 132)$, noted as OPEN in `kpcpark/big-descents-real-rooted` `README.md`).

RULES:
- Use public GitHub raw HTTPS (`urllib.request` with `User-Agent: aletheia-probe`) ONLY to read the mathematical definitions and open conjecture statements in `https://raw.githubusercontent.com/kpcpark/big-descents-real-rooted/palomar/README.md`. DO NOT copy any Lean or Python code from that repo.
- Write a 100% independent clean-room Python script `./verify_erz26_conj46.py` using ONLY Python stdlib exact `int`/`fractions.Fraction` (0 floats, 0 bare `assert`s, deterministic JSON cert).
- Work strictly inside CWD and write `./portal687_erz26_conj46_receipt.txt` (<= 25 lines, key=value format) and `./ERZ26_CONJ46_SUMMARY.md` (<= 35 lines).

EXACT TASKS:
1. Confirm the exact definition of big-descent statistic $\mathrm{bdes}(\pi)$ and the pattern-avoiding classes $\mathrm{Av}_n(123, 132)$ (and verify your brute-force permutation enumeration reproduces the small-$n$ values of $B_n(t; 132)$ and $B_n(t; 123, 132)$ against `README.md` for $n \le 9$).
2. Derive an exact transfer-matrix / DP recurrence for $B_n(t; 123, 132)$ (remember: a $(123, 132)$-avoiding permutation places $n$ either at position $n$ or at position $n-1$? Wait — check from first principles where the maximum element $n$ or minimum element $1$ can sit in $\mathrm{Av}_n(123, 132)$! Verify the DP agrees 100% bit-for-bit with brute-force permutation enumeration for ALL $n = 1..9$!).
3. Compute $B_n(t; 123, 132)$ exactly in `int` up to $n = 200$ (or as high as finishes cleanly in < 15s) via the verified DP recurrence, and test:
   - Exact **log-concavity**: $c_k^2 \ge c_{k-1} c_{k+1}$ for all $k$ and all $n$ (record minimum margin $c_k^2 - c_{k-1} c_{k+1}$ and whether ANY counterexample exists!).
   - Exact **ultra-log-concavity** (Newton's inequality): $\frac{c_k^2}{\binom{d}{k}^2} \ge \frac{c_{k-1}}{\binom{d}{k-1}} \frac{c_{k+1}}{\binom{d}{k+1}}$ — does ULC hold or fail?
   - Exact **real-rootedness & interlacing**: test via exact rational Sturm sequence (`fractions.Fraction`) for $n = 1..30$ whether $B_n(t; 123, 132)$ is real-rooted (or has non-real roots — which would explain WHY `[ERZ26]` only conjectured log-concavity instead of real-rootedness!!).
   - Closed-form generating function $F(x, t) = \sum_{n \ge 0} B_n(t; 123, 132) x^n$: derive the exact rational GF $P(x,t)/Q(x,t)$ and exact finite-order linear recurrence $B_n(t) = \sum_{j=1}^r a_j(t) B_{n-j}(t)$!
   - If real-rootedness OR an explicit induction / quadratic-form / transfer-matrix positivity witness proves Conj 4.6 for ALL $n \ge 1$ unconditionally, state the exact algebraic proof seam for a Pure-`Init` Lean 4 formalization!
4. Run 3x `-I -B`, `-I -O -B`, `-I -B -W error` bit-exact parity checks on `./verify_erz26_conj46.py`, write `./ERZ26_CONJ46_CERT.json`, `./ERZ26_CONJ46_SUMMARY.md`, and `./portal687_erz26_conj46_receipt.txt` (including `CHECKS_PASSED`, `CERT_SHA256`, `EXACT_RECURRENCE`, `LOG_CONCAVE_UP_TO_N`, `REAL_ROOTED_VERDICT`, `PROOF_SEAM`, `VERDICT=PASS`).
