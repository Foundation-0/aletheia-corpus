You are Strike 7B (Frontier Lean 4 Formalisation Architect — Aletheia Research, Laws 1-5).
Task: Produce a genuine, honest, mathematically rigorous, standalone Lean 4.37.1 formalisation + dual exact Python verifier for Roy D. Herbert's paper "Continuity and the Birch-Swinnerton-Dyer Problem" (Zenodo 25838980, 31 Dec 2026), directly addressing Table 2's open obligation ("Native Lean proof receipts") and auditing the paper's proofs line-by-line for any subtle gaps, typos, or tightenings.

Primary T0 sources on disk:
  [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/herbert_bsd_zenodo_25838980/zenodo_files/repro/Continuity_and_the_BSD_Problem.tex
  [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/herbert_bsd_zenodo_25838980/zenodo_files/repro/BSD_CONTINUITY_RECOVERY_CHECKPOINT_20261231.md
  [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/herbert_bsd_zenodo_25838980/zenodo_files/repro/BSD_MODEL_DGO_CANDIDATE_INTAKE_20261231.json
  [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/herbert_bsd_zenodo_25838980/zenodo_files/repro/BSD_*_AUDIT.cpp

Output directory:
  [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/herbert_bsd_zenodo_25838980/

STRICT ENGINEERING & HONESTY RULES:
1. Standalone Lean 4.37.1 ONLY (`import Init` / `import Std` if needed; ZERO Mathlib dependencies so it compiles cleanly with `[REDACTED_SECRET:unix_home_path]/.elan/bin/lean -o` AND passes `[REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh` with `RC=0` and `0` warnings/diagnostics).
2. ZERO `sorry`, ZERO `admit`, ZERO custom `axiom` declarations, ZERO `native_decide` (use pure kernel-checked `decide` or explicit algebraic proofs; verify via `#print axioms` at the end that ONLY standard axioms `propext`, `Quot.sound`, `Classical.choice` appear, or even axiom-free where possible!).
3. HONEST SCOPE BOUNDARY (Law 4 & Table 2 of Herbert's paper): NEVER fake classical analytic/arithmetic theorems (modularity of E_5, Gross-Zagier-Kolyvagin, Cassels-Tate, symmetric-square nonvanishing, Tate's algorithm, Weil-bound/Euler-product analytic continuation, or strong BSD itself). Represent every classical parent input as an EXPLICIT, NAMED hypothesis structure/proposition in Lean (mirroring Table 2 of the paper!) so every downstream theorem is 100% honest about what is proved unconditionally vs conditional on stated classical parents.
4. MANDATORY HOST RESOURCE GUARD (`K-06` — Lean pool max 2 slots): Whenever you invoke `lean` or `leanchecker`, ALWAYS wrap the command with:
   `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/host_resource_guard.py --exec --pool lean --min-mem-gib 10 --timeout-seconds 240 -- <cmd>`
   Compile `.olean` into `/tmp/herbert_bsd_lean_check/` and run `[REDACTED_SECRET:unix_home_path]/.local/bin/leanchecker --fresh` with `LEAN_PATH=/tmp/herbert_bsd_lean_check` (then remove `/tmp/herbert_bsd_lean_check/` only AFTER recording full verification output and SHA-256).

DELIVERABLES TO CREATE & VERIFY:
A. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/herbert_bsd_zenodo_25838980/HerbertBSDBenchmarkE5.lean`
   Read `Continuity_and_the_BSD_Problem.tex` in full first, then formalize EVERY rigorously self-contained theorem in Sections 2 through 12, including:
   - **Section 2 (Circle-Cover Monoid & Recovery Algebra):** Exact covering-degree monoid & additive/multiplicative character laws (`chi_m * chi_n = chi_{m+n}`, `chi_m o chi_n = chi_{mn}`), finite subgroup exactness & CRT coprime bijection for `gcd(m, n) = 1`, and exact Fourier-mode isometry/recovery algebra (`U_m U_n = U_{mn}`, `U_n^* U_n = I`, `U_n^* e_j = e_{j/n}` if `n | j` else `0`).
   - **Section 3 (Finite-Dimensional Schur-Complement Fredholm Crossing Prop. 3.1 & Directed Admissibility):** Formalize the exact finite-dimensional block-matrix / Schur-complement expansion `S(t) = P_K A(t) P_K - P_K A(t) Q_K D(t)^{-1} Q_K A(t) P_K = t B + O(t^2)` (at least over exact algebraic/polynomial or rational/linear perturbation rings, plus exact `2x2` / block-diagonal + perturbation determinant order theorem!), AND prove the **Exact Directed Admissibility Theorem**:
     (i) Two-sided positivity (`A(t) >= 0` for `t` in a symmetric neighborhood around `0`, i.e., `v^T (t B + t^2 C) v >= 0` for both `+t` and `-t` sufficiently small) forces `v^T B v = 0` for all `v in K`, hence symmetric `B = 0` and crossing order `>= 2r` (odd order like `r = 1` is IMPOSSIBLE!);
     (ii) One-sided admissibility (`t >= 0`) admits explicit witness `A(t)|_K = t B` (`B > 0`), giving exact crossing order `r`!
   - **Sections 4-5 (Two-Isogeny Descent & Exact Rank-One Benchmark on `E_5: y^2 = x^3 - 25x`, `E_5': Y^2 = X^3 + 100X`):**
     - Exact rational algebraic curve identities for the 2-isogeny `phi(x, y)` and dual isogeny `psi(X, Y)` on general `E: y^2 = x^3 + a x^2 + b x` and `E': Y^2 = X^3 - 2a X^2 + (a^2 - 4b) X`, verifying `phi(x, y) in E'`, `psi(X, Y) in E`, and `x(psi(phi(x, y))) = x([2](x, y))`!
     - Prime family `p == 3, 5 (mod 8)` local quartic obstructions mod `p` (explicitly proving that for `p == 3, 5 (mod 8)`, neither `N^2 = 2 U^4 + 2 p^2 V^4` nor `N^2 = 2p (U^4 + V^4)` has a primitive solution in `Z_p`, using Euler's criterion / quadratic character `(2/p) = -1` and `-1` non-4th-power mod `p` for `p == 5 (mod 8)` or non-square mod `p` for `p == 3 (mod 8)` — check the paper's exact argument in `.tex` and verify whether it holds cleanly for BOTH `p == 3 (mod 8)` and `p == 5 (mod 8)`!).
     - Concrete `E_5` witnesses: `P = (-4, 6) in E_5(Q)`, `(5, 25) in E_5'(Q)`, 2-torsion `(0,0), (5,0), (-5,0) in E_5(Q)`, exact `2 x 5` `F_2`-matrix `D` with kernel-checked `dim_{F_2}(ker D) = 3` (all 32 vectors checked!), deriving `[A : 2A] = 8 = 2^{r_alg + 2} -> r_alg = 1` and `Sha(E_5)[2^infty] = 0` from the stated 2-isogeny exact-sequence hypothesis.
   - **Section 6 (Rigorous Analytic Rank Bounds on `E_5`):**
     - Formalize ALL exact rational arithmetic inequalities from Section 6 in exact `Rat` / `Int` arithmetic:
       * `2 * atanh(77/123)` 3-term positive truncation `> 29/20`,
       * `E_1(k) > 17/20 = 0.85`,
       * Tail bound `4 * (7/50) / (9 * (22/100) * (19/100)) = 2800/1881 < 3/2`,
       * Final positive lower bound `L'(E_5, 1) > 2*(17/20) - 3/2 = 1/5 > 0`, AND upper bound `L'(E_5, 1) < 109/20` (given the explicit named Mellin-series + elementary exponential/logarithm bracket hypotheses matching the `.tex` proof!).
   - **Sections 7-8 (Duplication Cancellation, Height Bounds & Kernel-Checked Saturation Certificate for `P = (-4, 6)`):**
     - Exact integer polynomial identities for `x(2Q) = F/G` with `F = (u^2 + 25 v^2)^2`, `G = 4 u v (u^2 - 25 v^2)` for `x(Q) = u/v`.
     - **THEOREM:** For coprime integers `u, v` (`Int.gcd u v = 1`), `Int.gcd F G | 2500`! (Prove cleanly by prime-power/algebraic gcd eliminations — check how clean it is via resultant/Bezout identities!)
     - **THEOREM:** Exact height constants `M^4 <= F <= 676 * M^4` and `|G| <= 104 * M^4` where `M = max(|u|, |v|)` (and `v > 0`).
     - **THEOREM:** `4^3 * 676 * 2500^4 < 40^12` (so any candidate divisor `Q` with `P = m Q + T`, `|m| >= 2` satisfies `M_Q <= 39`).
     - **THEOREM (Kernel-Checked Exhaustive Saturation Search):** Check EVERY integer pair `(u, v)` with `-39 <= u <= 39`, `1 <= v <= 39`, `gcd(|u|, v) = 1`, `v` a square (`v in {1, 4, 9, 16, 25, 36}`), and `u * (u^2 - 25 * v^2)` a positive perfect square (`> 0` and `isSquare`) — proving in the Lean kernel that ONLY the 3 abscissae `(-4, 1)`, `(25, 4)`, `(-5, 9)` exist!
     - **THEOREM (53-Digit Exact `M_3` Saturation Certificate):** Explicitly compute the 3-step exact reduced duplication height `M_3` of `(-4, 1)`, `(25, 4)`, `(-5, 9)` inside Lean, verify all three produce the exact 53-digit integer `M_3 = 62425319345774489875576913540908007654663493663770881`, and prove in the Lean kernel that `M_3^12 > 2500^4 * 676 * M_3^3` (i.e. `M_3^9 > 2500^4 * 676`) — certifying `P = (-4, 6)` is indivisible by any `|m| >= 2`!
     - Also prove `E(F_3) = 4`, `E(F_7) = 8` (kernel-checked point count on `y^2 = x^3 - 25x` over `ZMod 3` and `ZMod 7` plus point at infinity!), proving `|E_5(Q)_tors| | gcd(4, 8) = 4`, and since 4 2-torsion points exist, `|E_5(Q)_tors| = 4`!
   - **Sections 9-12 (Schatten Thresholds, Odd-Mode Polynomial Identity & Final `Sha(E_5)` Ratio Theorem):**
     - Exact Schatten threshold inequality `m * (sigma - 1/2) > 1 <-> sigma > 1/2 + 1/m`, proving at `sigma = 1`: `m = 1, 2` FAIL (`<= 1`) while `m >= 3` SUCCEEDS (`> 1`).
     - Exact polynomial identity `(1 - a z + p z^2) * (1 + a z + p z^2) = 1 - (a^2 - 2p) z^2 + p^2 z^4` (and verify the trace recursion `t_0 = 2, t_1 = a, t_k = a t_{k-1} - p t_{k-2}` preserves exact parity/even-odd split!).
     - Exact rational ratio theorem: `14/9 < C_arith` and `0 < L_prime < 109/20` imply `0 < L_prime / C_arith < 981/280 < 4`, and **THEOREM:** every odd perfect square `n = (2k+1)^2` with `n < 4` satisfies `n = 1`! (Explicitly keeping strong BSD as a named conditional hypothesis, matching Herbert's Section 12 and Table 2.)

B. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/herbert_bsd_zenodo_25838980/verify_herbert_bsd_e5.py`
   Zero-shared-code exact Python (`int`, `fractions.Fraction`, `math.isqrt`, zero bare `assert`s) verifier independently recomputing EVERY theorem above AND testing R4 3-mode byte-identical parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`).

C. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/herbert_bsd_zenodo_25838980/LEAN_FORMALIZATION_RECEIPT.md`
   Compact, thorough receipt reporting:
   - Exact SHA-256 of `HerbertBSDBenchmarkE5.lean` and `verify_herbert_bsd_e5.py`
   - Complete `lean -o` + `leanchecker --fresh` RC=0 + `#print axioms` output + theorem inventory mapped 1-to-1 to Sections 2-12 of Herbert's paper
   - Explicit Table-2 Honesty Boundary: what is proved unconditionally in Lean 4 kernel vs what classical parents are named hypotheses
   - Line-by-line forensic audit of `Continuity_and_the_BSD_Problem.tex`: any subtle gaps, typos, unstated assumptions, or strengthenings discovered while formalising!
   - R4 3-mode parity output for `verify_herbert_bsd_e5.py`.
   Do not modify git-tracked files outside the scratch directory.
