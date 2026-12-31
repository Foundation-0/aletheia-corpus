# Frontier Pure-Mathematics Record-Breaking Challenge (Exact Arithmetic ONLY): Beating the Folded-Seam 3-AP-Free Constant $C_{4c} \le 2.5049$ (Erdős #142 / Behrend-Elkin-Green-Wolf)

You are running on Codex Cloud with Python available. Use 100% exact stdlib integer/rational arithmetic (`int`, `fractions.Fraction`) for all certificate checks — ZERO float-dependent proofs!

## Exact Problem Definition (Behrend-Type 3-AP-Free Lower Bound Constant $C_{4c}$)
Let $r_3(N)$ be the maximum cardinality of a subset of $\{1, \dots, N\}$ containing no non-trivial 3-term arithmetic progression ($x + z = 2y$, $x \ne z$).
Classical Behrend (1946) / Elkin (2011) / Green–Wolf (2010) / O'Bryant (2011) constructions give lower bounds of the form
$$r_3(N) \ge N \cdot \exp\bigl(-C \sqrt{\log_2 N}\bigr) \quad \text{(equivalently } N \cdot 2^{-c \sqrt{\log_2 N}}\text{)}.$$
In the standard `teorth/optimizationproblems` 4c normalization (where Behrend's classical sphere gives $C_{\text{Behrend}} = 2\sqrt{2 \ln 2} \approx 2.3548\dots$ in base $e$ or $\sqrt{8} \approx 2.8284$ in $\log_2$, specifically here the constant is $C_{4c} = \sqrt{8 \log_2(1/\rho)}$ where $\rho \in (0,1)$ is the effective packing / folded-seam carry-free density rate!):
- A brand-new Dec 31, 2026 folded-seam construction achieved exact rational rate **$\rho = 3629/6250 = 0.58064$**, giving
  $$C_{4c} = \sqrt{8 \log_2(6250/3629)} = 2.50488\dots < 2.5049$$
  (improving the Dec 21 value $2.50533188473\dots$).
- Notice the denominator $6250 = 2 \cdot 5^5$ (and recall how Behrend/Elkin/Green–Wolf/folded-seam constructions work: you choose a finite base $B$ or coordinate lattice, a convex sphere/ellipsoid/thin-annulus shell in $\mathbb{Z}^d$, AND a **carry-free / folded-seam radix-digit packing** or **weighted norm / skewed lattice / multi-shell / finite-group 3-AP-free core** that increases the ratio of digit-mass to base-span!).

## Your Frontier Mission (BEAT `3629/6250` -> `C_{4c} < 2.5048` OR PROVE SHARP BARRIER!)
1. **RECONSTRUCT & GENERALIZE THE FOLDED-SEAM MECHANISM EXACTLY:**
   - Formally derive the exact asymptotic Behrend-Elkin-folded-seam constant $C_{4c} = \sqrt{8 \log_2(1/\rho)}$ (or exact $\sqrt{8 \ln 2 \cdot \dots}$ — carefully verify BOTH the $\log_2$ normalization $\sqrt{8 \log_2(6250/3629)} = 2.504880\dots$ AND how a finite carry-free / folded-seam digit set or $k$-dimensional sphere/norm-ball packing yields exact rational rate $\rho$!).
   - Specifically inspect why $6250 = 2 \cdot 5^5$ arises (e.g., 2-fold seam across a 5-digit/5-coord base-5 block, or a quadratic-residue / symmetric-radix folding where adjacent digit carries cancel or fold modulo a base without creating 3-APs!).
2. **ATTACK & IMPROVE THE RECORD ($\rho > 3629/6250$, i.e. $C_{4c} < 2.50488$!):**
   - Systematically explore (using exact integer dynamic programming / exact ILP / exact lattice-point enumeration in Python inside your cloud container!):
     (a) **Higher-dimension / larger-modulus folded seams** (e.g. bases $b \in \{3, 4, 5, 6, 7, 8, 9, 10, 11, 12\}$, dimensions $k = 2..8$, asymmetric/skewed folded intervals, multi-layer carry-absorbing seams!),
     (b) **Non-spherical / positive-definite quadratic forms $Q(x) = x^\top A x$** (e.g. $A_2, D_4, E_8$-type or diagonally weighted lattices where the average shell occupancy is strictly denser than $\mathbb{Z}^d$!),
     (c) **Exact 3-AP-free finite cores inside $\mathbb{Z}/m\mathbb{Z}$ or $[0, M-1]^k$** coupled with folded-seam radix expansion!
   - **RIGOROUS SELF-CHECK (ZERO FALSE RECORDS!):** For ANY candidate construction beating $\rho = 3629/6250$:
     - PROVE rigorously with ZERO gaps that EVERY step preserves 3-AP-freeness (especially carry propagation across block boundaries and seam folds — explicitly test EVERY possible triple $(x, y, z)$ with $x + z = 2y$ on finite instances up to $N \ge 10^5$ AND prove the general inductive carry-free lemma!).
     - Certify the inequality $\sqrt{8 \log_2(1/\rho)} < C_{\text{new}}$ using 100% exact integer inequalities ($2^{p} < (1/\rho)^q$)!
3. **IF YOU HIT A SHARP STRUCTURAL BARRIER:**
   - If folded seams in a given class have an exact information-theoretic / Brunn-Minkowski / Fourier ceiling, PROVE that exact ceiling theorem and compare it against `3629/6250`!

## Strict Output Requirements
- Execute all searches, exact DP/enumerations, and exhaustive finite 3-AP-free stress tests in Python inside your cloud container (100% exact `int`/`Fraction` arithmetic for all proofs & certificates!).
- Return in your final response:
  1. **Executive Verdict Table** (`RECORD BROKEN` with exact new rational $\rho$ and certified $C_{4c}$, OR `EXACT BARRIER PROVED` with sharp ceiling).
  2. **Complete, airtight, self-contained mathematical proof** of 3-AP-freeness and the exact asymptotic exponent formula.
  3. **A complete, self-contained, zero-dependency Python 3 verification script** (`verify_cloud6_folded_seam.py`) in a single fenced python code block runnable locally in `< 60s` that independently checks 3-AP-freeness, exact rational rate $\rho$, and exact integer log-bound enclosure!
