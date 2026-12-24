You are executing an exact-Z/Q cross-portal discovery probe (`P671` `2610.06887` Tropical Total-Nonnegativity Breakpoints `B(A)` × `E6` Tropicalization) in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p671_tropical_tn_breakpoints/`.

CONTEXT FILES TO READ FIRST (keep reads focused):
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pulse10_interpose/2610.06887.json` (and the `P671` entry at the end of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md`).
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math_to_math_convergence_weave/E6_TROPICAL_CROSSING_PEEL.md` (first ~150 lines: our `E6` tropical hypersurface $\Sigma_{\mathrm{trop}}$, valuation tie locus, and Newton-polygon breakpoint framework).
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/u_e6_phys_karp_lean/FINDINGS.md` (our Karp min-cycle-mean / tropical eigenvalue duality & min-plus vs signed cancellation separation).

PACING DIRECTIVE: Keep context reads under 80 lines each and begin writing `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p671_tropical_tn_breakpoints/verify_p671_tropical_tn.py` within your first 4 tool turns so the full `3× -I` run, `FINDINGS.md`, `audit-check`, and receipt finish well inside budget.

SCIENTIFIC OBJECTIVE (EXACT ARITHMETIC ONLY — `int` and `fractions.Fraction`, ZERO floats, ZERO bare `assert`s):
1. **Exact-Q Tropical vs Classical Characteristic-Polynomial Newton Polygon (`B(A)`):**
   - For parametrized totally nonnegative (TN) / totally positive (TP) matrices $A(t)$ with polynomial/Puiseux entries $A_{ij}(t) = c_{ij} t^{w_{ij}}$ ($c_{ij} > 0$, e.g. $3 \times 3$, $4 \times 4$, and $5 \times 5$ bidiagonal Loewner–Whitney factorizations, Jacobi tridiagonal matrices, and Cauchy/Vandermonde families):
     - Compute BOTH:
       (a) the exact classical characteristic polynomial $\det(\lambda I - A(t)) = \sum_{k=0}^n (-1)^k e_k(t) \lambda^{n-k}$ in exact $\mathbb{Q}[t][\lambda]$;
       (b) the exact **tropical characteristic polynomial** (min-plus / max-plus permanent / cycle-cover weights) and its exact **Newton-polygon lower/upper convex hull & breakpoint set $B(A)$** (slopes where $\ge 2$ terms of $e_k(t)$ or the tropical spectrum collide!).
   - **Test 1 (No-Cancellation Positivity vs Signed Cancellation):**
     - For strictly positive TN Loewner–Whitney parameters $c_{ij} > 0$, verify that every principal minor $e_k(t) > 0$ has **ZERO leading-term cancellation** (tropical permanent = exact dominant degree of $e_k(t)$ everywhere, even AT a valuation tie $t$-exponent!).
     - Contrast with a **signed matrix** $A_{\mathrm{signed}}(t)$ having the EXACT SAME valuation matrix $W = (w_{ij})$ and Newton-polygon breakpoints $B(A)$: exhibit an explicit exact-$\mathbb{Q}$ witness where a tie at a breakpoint $b \in B(A)$ produces **exact leading cancellation** ($c_1 + c_2 = 0$), collapsing the classical Newton polygon strictly ABOVE/BELOW the tropical polygon (matching our `E6` Bedrock Wall `W-V` phase-erasure separation!).
   - **Test 2 (5-Lens Neighbor Excavation `U-1..U-5` on `B(A)`):**
     - Check whether **eigenvalue tropicalization breaks** at non-generic breakpoints $b \in B(A)$ when multiple disjoint cycle covers tie for the same max-plus weight (tropical spectral multiplicity $\ge 2$), AND test whether the **Karp cycle-mean / assignment LP dual** (`u_i - u_j <= w_{ij} - lambda`) gives an exact certificate of EVERY non-breakpoint tropical eigenvalue slope, plus compute the exact **Puiseux correction exponent** at a 2-way tie breakpoint!
   - **Test 3 (Strict `Law 5` Audit):**
     - Honestly classify the relationship between `P671` (`B(A)` TN tropical spectral equality), our `E6` $p$-adic Faulhaber Newton-polygon bend (`11 vs 12`), and our `KarpBellmanFordDual` (`u_i - u_j <= w_{ij} - lambda`) as `EXACT_ISOMORPHISM`, `STRUCTURAL_ANALOGUE_WITH_OBSTRUCTION`, or `REJECTED_VOCAB_SMUGGLING`, naming the exact algebraic obstruction (positivity cone $\mathbb{R}_{>0}$ blocking cancellation vs ultrametric $p$-adic residue cancellation in $\mathbb{F}_p$!).

DELIVERABLES in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p671_tropical_tn_breakpoints/`:
1. `verify_p671_tropical_tn.py` (exact `int`/`Fraction`, 0 floats, 0 bare `assert`s, <= 20s), writing `P671_TN_CERT.json`.
2. Run `3× -I` (`PYTHONDONTWRITEBYTECODE=1 python3 -I -B`, `-I -O -B`, `-I -B -W error`), confirming identical `P671_TN_CERT.json` SHA-256 across all 3 runs and `all_checks_passed: true`.
3. Write compact `FINDINGS.md` (`<=30` lines) with exact witnessed matrices, breakpoints $B(A)$, positive vs signed cancellation witnesses, Karp LP dual match, strict `Law 5` classification, and SHA-256 hashes.
4. Run `"$HOME/.local/bin/aletheia" audit-check --safety-scan` on all 3 output files (`PASS` on all 3).
5. Write a `<=10`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/p671_tropical_tn_receipt.txt`.
