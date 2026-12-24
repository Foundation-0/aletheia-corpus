# Wave 2 Follow-up W2-1b: Formal Lean Specification Audit of ec-dlog-lean-v1 & Pure Lattice-Theta Audit of Theorem A.1 (hexagonmath.org/2612.02490v1)

Work inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_hexagon_vibe_followup/`. Create the directory if needed.

All source files are ALREADY downloaded locally:
- Lean 4 project (`ec-dlog-lean-v1`, 527 Lean files): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_hexagon_ecdlp_audit/ec_dlog_lean/ec-dlog-lean-v1/lean/ec-dlog-lean/`
- Paper LaTeX sources (`main.tex`, `introduction.tex`, `nets.tex`, `windows.tex`, `cost.tex`, `gaussian.tex`, etc.): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_hexagon_ecdlp_audit/evidence/tex/`
- Prior partial audit: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_hexagon_ecdlp_audit/FINDINGS.md`

## Mission (Pure Formal-Methods Specification Tomography + Pure Lattice-Theta Mathematics)
Execute two rigorous, completely concrete mathematical audits with exact `file:line` citations and exact-$\mathbb{Q}$ Python checks (`python3 -I -B`, 3x R4 parity, zero bare `assert`s, zero `__pycache__`):

1. **Formal Lean 4 Specification Fidelity Audit (`certified/ECSolve/Specification.lean`, `Verification.lean`, `Primary`, `TraceCRT.BinaryPT`, `Gauss.polynomial`):**
   - Read the EXACT Lean 4 definitions behind `theorem elliptic_discrete_logarithm : ∃ c : ℝ, 0 < c ∧ SearchAt c` and `theorem all_finite_fields : ∃ c : ℝ, 0 < c ∧ AllFieldsAt c`!
   - Trace every single definition all the way down to Mathlib primitives:
     * What is `SearchAt c`, `OrderAndSearchAt c`, `AllFieldsAt c`?
     * What is the computational model (`TM0`, `P scaledWord`, `scaledWord`)? Is `scaledWord` genuinely encoding $L_q[1/2, c] = \exp(c \sqrt{\ln q \ln \ln q})$ bit steps on a standard single-tape Turing machine, OR is there a scaling / input-length / unary-vs-binary / clock-encoding discrepancy?
     * How is the elliptic curve over $\mathbb{F}_q$ encoded (`Specification.every_field`, input tape bits, curve parameters, points $P, Q$)? Is the curve arbitrary (including prime fields $\mathbb{F}_p$ of prime order $r$, supersingular/ordinary, non-smooth order), or restricted by an implicit field/degree/size/smoothness hypothesis?
     * Check `Gauss.polynomial` and the exact chain of dependencies (`algorithm_program`, `Algorithm.pair_program`, `Algorithm.search_tape`) — verify there are no vacuous preconditions (`False -> ...`), degenerate input ranges, or hidden assumptions!
     * Check how `ec-dlog-lean-v1` resolves Shoup's generic-group lower bound mathematically: WHAT exact non-generic field/curve structure does the proof use (e.g., lifting to $\mathbb{C}$ / analytic / Weil / division polynomials / lattice theta / elliptic nets / CRT traces)? And why does `T/nets.tex` Proposition 3.2 NOT contradict Shoup (or DOES it have a hidden blowup in $c$ or a specification flaw)?

2. **Pure Lattice-Theta / Gaussian Summation Proof Audit (`T/gaussian.tex` Theorem A.1 & `T/windows.tex` Theorem 9.1):**
   - Read `evidence/tex/gaussian.tex` and `evidence/tex/windows.tex` IN FULL!
   - Theorem A.1 claims to compute an unrestricted $s$-dimensional discrete lattice Gaussian sum in time $2^{O(s)} (N + P)^{O(1)}$ (improving Elkies–Kieffer v2's $2^{O(g \log^2 g)}$).
   - Audit EVERY step of the proof of Theorem A.1 (and trace its Lean formalization inside `ec-dlog-lean/` — where is `Gauss.polynomial` proved in Lean?!):
     * What exact mathematical technique eliminates the $\log^2 s$ factor in the exponent (Voronoi reduction, Poisson summation, theta-function functional equation, recursive projection, LLL/HKZ, etc.)?
     * Is the proof of Theorem A.1 completely rigorous and unconditional (even standalone, completely independent of curves!), OR is there a hidden restriction on the Gram matrix / conditioning / bit-precision $P$ / dimension $s$, or an error in the complexity bound?
     * Implement an exact-$\mathbb{Q}$ / high-precision Python prototype (`verify_gaussian_thm_a1.py`, 3x R4 parity) reproducing Theorem A.1's exact recursion/formula on small lattices ($s = 1, 2, 3, 4$, including $A_2, D_4$ and skewed Gram matrices) and compare against direct enumeration!

3. **Explicit Constant / Crossover Check of `T/cost.tex` Eq. (10.5):**
   - Read `evidence/tex/cost.tex` IN FULL. Check the exact formula for $D_*$, $Y$, $d$, $B$, $A_{\text{rad}}$, and compute the exact order of magnitude of the implied constant / crossover threshold $q_0$ where the claimed bound beats $q^{1/2}$ (comparing against Saroha's refutation of the sister paper `ePrint 2026/3020` in `ePrint 2026/3145`).

## Required Outputs
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_hexagon_vibe_followup/verify_gaussian_thm_a1.py` (3x R4 parity PASS)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_hexagon_vibe_followup/REPORT.md` (verbatim Lean definitions of `SearchAt`/`AllFieldsAt`/`scaledWord`, exact non-generic mechanism, full Theorem A.1 audit + proof sketch + Lean module pointers, and `cost.tex` constant/crossover calculation)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_hexagon_vibe_followup/FINDINGS.md` (**strictly <=35 lines**: crisp verdicts on (1) Lean `SearchAt`/`AllFieldsAt` specification fidelity — GENUINE vs BUGGY with exact file:lines, (2) non-generic mechanism vs Shoup, (3) Theorem A.1 $2^{O(s)}$ lattice Gaussian validity & salvageability for `incentre-lattices`/`point-charges`/`SiliQuant`, (4) `cost.tex` crossover $q_0$)

Do NOT push to GitHub or open PRs. Keep Python clean (`python3 -I -B`, zero `__pycache__`).
