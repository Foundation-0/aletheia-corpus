ALETHEIA-SCOPE: pure-lean
# Blinded Adversarial Audit: All-Ranks Sharp Gap Bound for the (k+2)-nd Degree of an Intersecting Family

## Mission
Perform a rigorous, completely independent, adversarial mathematical and computational audit of the self-contained read-only proof package located at:
- Snapshot directory (READ-ONLY): `$HOME/.cache/aletheia-snaps/hr3519_all_ranks_blinded_r1`
- Output directory (WRITABLE, your CWD): `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/hr3519_blinded_audit_r1`
- Final verdict deliverable: `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/hr3519_blinded_audit_r1/BLINDED_AUDIT_VERDICT.md`

The package claims a computer-assisted proof of the all-ranks sharp bound (Huang–Rao Question 5.1, `1337isnot1337/solved-conjectures#3519`):
> For every integer $k \ge 2$ and $n \ge 2k+3$, if $\mathcal F \subseteq \binom{[n]}{k}$ is intersecting, then its $(k+2)$-nd largest vertex degree satisfies $d_{k+2}(\mathcal F) \le \binom{n-2}{k-2}$, and additive gap 3 is the least universal gap.

## Strict Audit Rules
1. Treat every lemma, inequality, constant, index shift, quantifier, boundary condition, and finite-to-infinite handoff in `HR3519_ALL_RANKS_REPORT.md` as guilty until proved airtight.
2. Do NOT copy or import any code from the snapshot. Write your OWN completely independent zero-float Python (`int` and `fractions.Fraction`, no `float`, no bare `assert`) audit script(s) inside your writable CWD (`audit_scripts/`) to re-verify:
   - Exact finite inequalities across the ENTIRE claimed finite window ($5 \le k \le 598$) directly from the mathematical definitions in the report (NOT merely checking JSON hashes!),
   - Boundary cases ($k=2, 3, 4$, including independent brute-force or exact SAT/clique verification of $(k,n)=(3,8)$ and $(4,10)$),
   - Explicit gap-two counterexamples at $(4,10)$, $(5,12)$, and $(7,16)$, and verification that they fail at gap 2 and satisfy the bound at gap 3,
   - The analytic cutoff at $k=599$ and monotonicity/validity of every inequality in the infinite tail ($k \ge 599$),
   - Adversarial edge-case probes (e.g., tie-breaking in vertex degrees, $d_1 = \dots = d_{k+2}$ equality, empty or small traces, degenerate denominators, exact boundary $k=598 \to 599$).
3. Line-by-line mathematical audit of EVERY section of `HR3519_ALL_RANKS_REPORT.md`:
   - **Section 1 (Preliminaries, Lovász shadow proof, $n$-descent, normalization at $n=2k+3$, eq. (1)):** Check every derivative, concavity claim, induction base/step, shift preservation, and edge case ($x = w-1$, $m = x$, empty traces).
   - **Section 2 (Ranks $k=2, 3, 4$ by hand & audit of triple-cover argument):** Check EVERY step of the 2-cover argument ($A, B, \mathcal J, \mathcal K$, EKR cap, $r$-bound, shadow lower bound), the no-trace-$\le 2$ degree-sum bound ($60 + 10\cdot 5\cdot 3 = 210 < 6\cdot 37$), and whether any case is missed.
   - **Section 3 (Complementary traces and three-step shadows):** Check the pairing of complementary traces on $[l]$ ($l = k+2, k+3$), multiplicity/overcounting, exact binomial identities, and sign/direction of every inequality.
   - **Section 4 (Kneser spectrum, EKR proof, sum of squared degrees):** Check eigenvalues, orthogonality, Rayleigh quotient / Cauchy–Schwarz steps, and exact normalization factors.
   - **Section 5–6 (Exception-count upper bound and shadow contradiction):** Check how the degree-sum loss, outside-degree bound, and spectral bound combine to cap exceptional edges, and check the Lovász shadow contradiction for EVERY regime of exception count (especially $0$ or very small exception counts, and large exception counts!).
   - **Section 7 (Finite certificate $5 \le k \le 598$):** Check that the exact inequalities checked by `verify_hr3519.py` / `independent_recheck.py` actually logically imply the impossibility of a counterexample in Sections 1–6, with ZERO gap between prose and code!
   - **Section 8 (Infinite tail $k \ge 599$):** Check every elementary bound, Stirling/entropy/binomial estimate, and monotonicity step from $k=599$ to $\infty$. Try hard to break ANY inequality at $k=599$ or as $k \to \infty$!
   - **Section 9 (Strict-majority non-counterexample at gap 2 & explicit constructions):** Check the monotonicity proof, the $k \ge 13$ probabilistic/hypergeometric inequality ($1 - 2Q > 3/(2k+1)$), and the exact degrees of every explicit construction.
   - **Section 10 & `PRIOR_ART_HR3519.md`:** Check R4 parity, mutation testing, AST float/assert hygiene, and honest novelty framing (`N1_provisional` vs prior work).
4. Keep helper CPU usage modest (at most 2 worker processes if any; clean up all subprocesses before exiting).
5. **Verdict Requirement:** Write `BLINDED_AUDIT_VERDICT.md` with:
   - Explicit top-line verdict: **`PASS`**, **`PASS_WITH_FIXES`**, or **`FAIL`**
   - Section-by-section audit table (`S1`–`S10` + independent code recheck) with PASS/CONCERN/BUG status
   - Exact list of any mathematical gaps, subtle edge cases, prose-vs-code mismatches, or missing hypotheses (categorized as **Blocking** vs **Non-blocking**)
   - Exact command receipts and outputs from your independent zero-float audit script(s) (including `3x R4` parity of your own audit script)
   - Concrete, minimal repair instructions if `PASS_WITH_FIXES` or `FAIL`, and honest novelty/readiness assessment for publication and external issue contribution.
