ALETHEIA-SCOPE: pure-lean

# Continuation Strike: Finalize Complete Proof & Verification Package for Hagihara Conjecture 3.3 (`arXiv:2611.10920v2`)

## Status of Already-Completed Work in This Directory
Your previous run in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus54_hagihara_conj33_complete/` completed the core mathematical derivation and built:
- `CLAIMS_SPEC.md` (162 lines: R1–R12)
- `build_cert.py` -> `cert/conj33_certificate.json` (15 exact rational witnesses `W1..W13`, `W1c`, `W2c`; 4 exact orbits `O1..O4`)
- `verify_conj33_complete.py` (`ACCEPT (14 checks)` cleanly passes `V00..V13` on `cert/conj33_certificate.json`!)

It hit the 2700s wall timeout RIGHT before finishing the remaining verification artifacts and the complete theorem-by-theorem report. **DO NOT redo finished work unnecessarily** — build directly on the verified files already in this directory!

---

## Remaining Deliverables to Complete (All Mandatory)

1. **Tighten & Audit Every Mathematical Corner Case Before Writing the Report:**
   Verify carefully (and patch `CLAIMS_SPEC.md` / `build_cert.py` / `verify_conj33_complete.py` ONLY if any subtle corner case is uncovered!):
   - **Exhaustive Case Coverage of Conjecture 3.3:** Check the exact statement of Theorem 3.1, Condition `(II)`, and Conjecture 3.3 in `arXiv:2611.10920v2` (including `P(x), Q(x) in R(x)` vs `Q(x)` — verify whether your analytic proof works for ALL real rational functions `P, Q in R(x)` in Hagihara's hypothesis `-1/3 - 1/(9x^2) <=_3 P <_2 1 - 2/x`, `0 not in Q(N)`, while exact rational witnesses check `Q(x)`!).
   - Verify **every failure order $e$** in every subcase has ZERO uncovered gap:
     - $Q(x) \sim c x^e$ with $e \ge 1, c < 0$ (handled by Lemma `Qinf`, check `|P(n)| <= 1` vs `p0 = 1` where `P(n) = 1 + p1/n + ...` with `p1 < -2` so `0 < P(n) < 1` for all large $n$, hence `|P(n)| <= 1` DOES hold for ALL `-1/3 - 1/(9x^2) <=_3 P <_2 1 - 2/x`!! State and prove this explicitly!).
     - $Q \to q_0 < r_0(p_0)$ (failure at $x^0$, Lemma `P`).
     - Case `(II-1)` with $a \in (1/3, 1)$ AND $a = 1$ ($p_1 < -2$): failure at $x^{-1}$ ($\sqrt{n}$ regime) AND failure at $x^{-2}$ (Euler regime). Check whether any other order or degenerate parameter value (e.g. $s = 1/2$, $r_0 = 0$, $k = 1$, $a = 1/2$, $p_1 = 0$, $k + \beta_1 = 0$, $q_0 = 0$) causes division by zero or requires a sub-argument!
     - Case `(II-2)` ($p_0 = -1/3, p_1 > 0$): verify failure at $x^0, x^{-1}, x^{-2}$ (confirm exact truncation order $d$ of $R_P$ in `(II-2)` in Hagihara Theorem 3.1 — is $d = 2$ i.e. $Q \succeq_2 R_P$ so failure occurs at $e \ge -1$, or does `(II-2)` also have an $x^{-2}$ term? Verify verbatim against `arXiv:2611.10920v2`!).
     - Case `(II-3)` ($p_0 = -1/3, p_1 = 0, p_2 \ge -1/9$, INCLUDING BOTH $p_2 \in [-1/9, 0)$ AND $p_2 = -1/9$ AND $p_2 \ge 0$): failure at $x^0, x^{-1}, x^{-2}, x^{-3}$. Specifically double-check $e = -2$ when $p_2 \in [-1/9, 0)$: in `CUBE`, $A = -\kappa n^{-2}(1+O(1/n))$, $h = \kappa^{1/3} n^{-2/3}$, so $B/h^2 = O(n^{-2} / n^{-4/3}) = O(n^{-2/3}) \to 0$ EVEN WHEN $p_2 < 0$!! Confirm that explicitly!
     - Double-check **Dominant-Pair Lemma (`DPL`)** proof completely from first principles (NO unproved citation of Levinson/Poincare-Perron/Birkhoff-Trjitzinsky!):
       - Give an explicit, self-contained **invariant-cone / backward-contraction proof** showing that:
         (i) Any solution entering the cone $|r(n)| \le \eta |w(n)|$ stays inside it for all large $n$, with $|w(n)|$ nonvanishing and argument advancing by $\sum \psi_n = \infty$ (with step bound $\limsup \psi_n < \pi/2$), forcing $\operatorname{Re}(t w(n))$ to change sign infinitely often while $|l(n)| / |w(n)| \to 0$, hence $g(n)$ has infinitely many sign changes!
         (ii) Conversely, the set of solutions that NEVER enter the dominant cone $|r(n)| \le \eta |w(n)|$ for all large $n$ (i.e. satisfying $|w(n)| \le \eta^{-1} |r(n)|$ eventually) is a **linear subspace of dimension $\le 1$**! Prove this rigorously (e.g., if two linearly independent solutions $X^{(1)}, X^{(2)}$ both stayed in $|w| \le C|r|$ for all $n \ge N_0$, pick a nonzero linear combination $X = c_1 X^{(1)} + c_2 X^{(2)}$ with $r(N_1) = 0$ and $w(N_1) \ne 0$ for sufficiently large $N_1$ — Wait: verify that $X^{(1)}, X^{(2)}$ CANNOT satisfy $r(n) \equiv 0$ or be collinear in $r$ without hitting $w(N_1) \ne 0, r(N_1) = 0$! Because the ambient space has dimension 3, $r \in \mathbb{R}$ is 1-dimensional, so ANY 2-dimensional subspace of solutions has a nonzero element $X$ with $r(N_1) = 0$ at ANY large $N_1$! Since $X \ne 0$ and the recurrence is invertible via $0 \notin Q(\mathbb{N})$, $(r(N_1), w(N_1)) \ne (0, 0)$, hence $w(N_1) \ne 0$ and $|r(N_1)| = 0 \le \eta |w(N_1)|$, immediately entering the dominant cone and contradicting $|w(n)| \le C|r(n)|$!! Verify whether $(r(n), w(n))$ is invertible / injective from the 3D state space at $n = N_1$ — that makes the $\dim \le 1$ proof a **5-line airtight gem**!).
       - Check the exact sign of $\rho(n)$ (including $\rho(n) < 0$ at $a = 1, 1 - k = -1$!) and check that `DPL` only uses $|\rho(n)|$ and never assumes $\rho(n) > 0$.
       - Check how "robustly ultimately positive" is defined in Hagihara `arXiv:2611.10920v2` (e.g., open cone / dense / positive-measure / non-empty interior in $\mathbb{R}^3$ of initial values $(f(0), f(1), f(2))$) and verify explicitly why `dim(span(ultimately positive solutions)) <= 1` implies NO robustly ultimately positive solution exists! (Also check the **converse** direction: does Theorem 3.1 of Hagihara ALREADY prove sufficiency `(II) => robustly ultimately positive`, or is Conjecture 3.3 specifically the necessity direction? Cite Theorem 3.1 accurately and honestly!)
   - **Check `verify_conj33_complete.py` Hardening:** Ensure `verify_conj33_complete.py` enforces canonical JSON / strict duplicate-key & depth checks, rejects extra/unexpected keys or non-regular files/symlinks, pins `MANIFEST`, `STATEMENTS`, `PROTO`, AND has zero floats, zero `/` operator (uses `Fraction` / `//`), zero `assert`s.

2. **Blind Zero-Shared-Code Independent Re-Checker (`independent_recheck.py`):**
   - Implement `independent_recheck.py` strictly from `CLAIMS_SPEC.md` ONLY (zero imports from `verify_conj33_complete.py` or `build_cert.py`; zero floats; `int` / `fractions.Fraction` only; zero bare `assert`s; independent algebraic/series evaluator).
   - Must verify ALL 12 claims (`R1..R12`) and ALL 15 exact rational witnesses (`W1..W13`, `W1c`, `W2c`) from scratch and exit 0 with deterministic stdout.

3. **Adversarial Mutation Harness (`mutation_test.py`):**
   - Test both `verify_conj33_complete.py` (including mutating every single check `V00..V13`, witness field, manifest, statement pin, float injection, duplicate key, extra field) AND `independent_recheck.py`.
   - Must achieve **100% mutation kill rate** (zero survivors!) with explicit counts printed deterministically.

4. **`3x R4` Parity Verification (`run_r4.sh` or direct commands logged in report):**
   - Run `verify_conj33_complete.py`, `independent_recheck.py`, and `mutation_test.py` under all three R4 modes:
     1. `python3 -I -B`
     2. `python3 -I -O -B`
     3. `python3 -I -B -W error`
   - Verify `9/9` exit 0, `0` stderr, and byte-identical stdout SHA-256 across all three modes for each script.

5. **Complete Standalone Report (`OPUS54_HAGIHARA_CONJ33_COMPLETE_REPORT.md`):**
   - Exact theorem statements matching Hagihara `arXiv:2611.10920v2` (Theorem 3.1, Theorem 3.4, Conjecture 3.3, exact definition of robustly ultimately positive, exact notation $\preceq_d, \prec_d, R_P$).
   - Complete, self-contained, publication-grade proof of:
     - The Dominant-Pair Lemma (`DPL`),
     - Lemma `Qinf`, Lemma `P`,
     - Case `(II-3)` complete proof (Euler $x^{-3}$ including $p_2 \in [-1/9, 0)$ and $p_2 = -1/9$, Cube-root $x^{-1}, x^{-2}$),
     - Case `(II-2)` complete proof,
     - Case `(II-1)` complete proof (both $a \in (1/3, 1)$ and $a = 1, p_1 < -2$, covering $x^{-1}$ and $x^{-2}$),
     - Full case-exhaustion table proving ZERO uncovered combinations under `-1/3 - 1/(9x^2) <=_3 P <_2 1 - 2/x` and `0 not in Q(N)`.
   - Honest Law-4 novelty tag (`N1_provisional` pending independent cross-family blinded audit + full prior-art verification), honest scope/boundary audit, exact verification table (all 14 checks, `independent_recheck.py`, `mutation_test.py` kill counts, `3x R4` stdout SHA-256s).
   - Keep prose clean (no host paths, no internal IDs in mathematical theorem text).

Execute cleanly, verify every script exits 0 with `3x R4` parity, and stop once `OPUS54_HAGIHARA_CONJ33_COMPLETE_REPORT.md` is complete and verified.
