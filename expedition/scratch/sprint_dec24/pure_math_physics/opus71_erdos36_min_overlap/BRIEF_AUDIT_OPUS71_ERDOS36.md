# Independent Blinded Cross-Family Audit — Erdős Problem #36 Minimum Overlap Constant μ

## Role & Rules
You are an independent adversarial pure-mathematics and formal-verification code auditor reviewing a clean-room exact-rational study of Erdős Problem #36 (minimum overlap constant $\mu$).
- Read-only snapshot directory (DO NOT modify any file inside):
  `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/erdos36_min_overlap_audit`
- Write your complete verdict ONLY to:
  `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/erdos36_min_overlap_audit_verdict.md`
- Any scratch replay or adversarial mutation scripts MUST be placed in `/tmp` and deleted before finishing.
- Pure CPU only (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`).

## Mandatory Audit Checklist
1. **Snapshot Integrity & Independent R4 Replay:**
   - Verify `sha256sum -c SHA256SUMS.txt` (7/7 OK) BEFORE and AFTER your tests.
   - Replay `CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C python3 -I -B run_r4.py --check --jobs 2` inside the read-only snapshot (confirm exit 0, `57/57` checks, `100/100` killed mutants, `0` survivors, `0` misattributed, `0` exception-only, 3 interpreter modes byte-identical, `0` `__pycache__`).
2. **Independent Mathematical & Proof Scrutiny (Theorems 1–7 of `MANUSCRIPT.md`):**
   - **Theorem 1 ($\mu > 0.3806$ via 45 certificates / 203 leaves / 5 moments):** Independently audit the mathematical soundness of the continuous relaxation, moment inequalities, leaf-partition completeness (do the 203 leaves genuinely cover the ENTIRE feasible domain without gaps or boundary leaks?), exact rational arithmetic in `verify_erdos36.py`, and zero hidden regularity/symmetry assumptions on measurable $f : [-1,1] \to [0,1]$ with $\int_{-1}^1 f = 1$.
   - **Theorem 2 ($\int f \cos(\pi x) = 0 \implies \max M_f > 0.41$):** Independently derive and verify the proof and its inclusion of antisymmetric functions $f(x) + f(-x) = 1$.
   - **Theorem 3 (Localisation box at threshold `0.38089`):** Verify symmetry reductions (`f(x) -> f(-x)`, `f -> 1-f`), boundary tightness, and whether `E in [0, 0.006]`, `a_2 in [0.375, 0.403]`, `b_2 in [-0.0075, 0.015]` follow rigorously with zero gap.
   - **Theorem 4 (Upper witness $\mu < 0.380882362$, 1200 steps + even witness `0.380907440`):** Independently check in a `/tmp` exact `Fraction` script (deleted after) that the stored step function satisfies $0 \le f \le 1$, $\int f = 1$, and that its exact maximum over ALL real shifts $t \in [-2,2]$ (not just grid shifts — check piecewise-linearity of $M_f(t)$ so grid maxima suffice!) is strictly `< 0.380882362`.
   - **Theorem 5 (Exact finite-$n$ mixture relaxations $V_n$, $n = 2..8$, with dual proofs):** Independently check in a `/tmp` exact `Fraction` script that every primal witness and dual optimality certificate for ALL $n = 2, 3, 4, 5, 6, 7, 8$ genuinely proves $V_n = 3/4, 1, 47/36, 27/17, 411/218, 991/452, 2333/936$ (and verify the exact scaling to continuous $V_n/n$!).
   - **Theorem 6 (2-point PSD vs 3-point vs exact mixture gaps at $n=5, 6$):** Independently check the PSD pair witness (`111089/70000 < 27/17` at $n=5$) — verify positive semidefiniteness of the covariance matrix by exact Sylvester/Cholesky minors in `/tmp` — and the $n=6$ triple-facet witness (`111/59 < 411/218`).
   - **Theorem 7 (3-moment convexity wall `< 0.38072` on box of half-width $10^{-6}$):** Audit the exact construction and quantifiers — does it rigorously prove that NO convex-condition proof using only those three moments on that box can reach `0.38072`?
3. **Adversarial Mutation Audit (Beyond the Included 100 Mutants):**
   - Inspect `verify_erdos36.py` and `mutate_erdos36.py` for blind spots and invent **at least 8 NEW adversarial mutations** on a `/tmp` copy of `verify_erdos36.py` (do NOT modify snapshot!) — report any surviving mutant as P1!
4. **Honest Novelty, Citations, & Clean-Room Hygiene:**
   - Check `MANUSCRIPT.md` and `STUDY_REPORT.md` for honest `N0`/`N1_prov` tagging, exact quotation consistency, zero `/home/<user>` paths, zero internal tracking IDs, zero model/vendor/CLI names, zero floats/bare `assert`s, and strict clean-room discipline.

## Verdict Format
First two lines of `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/erdos36_min_overlap_audit_verdict.md` MUST be:
```
VERDICT: PASS | PASS_WITH_FIXES | FAIL
P0: <int> | P1: <int> | P2: <int>
```
Followed by itemized P0/P1/P2 findings (exact file:line), independent theorem-by-theorem mathematical verification, `/tmp` exact checks + `>= 8` fresh adversarial mutation results, and custody/SHA confirmation.
