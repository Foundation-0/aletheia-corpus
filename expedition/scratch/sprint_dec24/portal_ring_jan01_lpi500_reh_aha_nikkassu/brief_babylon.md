# Phase-1 Discovery Ring Brief — `babylon-nikkassu-igi` (`LPI-500`: Mesopotamian / Babylonian *Nikkassu*)

**PHASE-1 DISCOVERY RING ONLY (Strict Two-Phase Wall `LPI-479`):**
NO Lean boilerplate, NO R4 packaging, NO PR drafts, NO `apros` formatting.
**STRICT LAW-5 PRIMARY-SOURCE DISCIPLINE:** Stick strictly to attested Old Babylonian / Seleucid cuneiform tablets (Plimpton 322, YBC 7289, BM 13901, TMS IX, AO 6456 *igi* tables, CBS 1215, Ur III *nikkassu* balanced accounting tablets). Distinguish rigorously between genuine ancient operators and modern retrospective interpretations (e.g. Robson vs Mansfield–Wildberger on Plimpton 322!).

## Your Portal Assignment (Primary Texts & Bare Operators)
1. **Regular Numbers ($5$-Smooth Monoid $S_5 = \{2^a 3^b 5^c\}$) & *Igi / Igibûm* Exact Reciprocal Arithmetic:**
   - **Bare Operator:** Division-free exact floating-point arithmetic inside the localized ring $\mathbb{Z}[\frac{1}{2}, \frac{1}{3}, \frac{1}{5}] = \mathbb{Z}[\frac{1}{60}]$! Every regular number $n \in S_5$ has an exact finite-length reciprocal $\bar{n} = 60^k / n$ computed by iterative smooth-factor peeling (the *CBS 1215* doubling/tail-inversion algorithm — a 3,800-year-old exact multiplicative-inverse recurrence!).
   - **EXPLOSIVE COLLISION (`Plimpton 322` × Exact Rational Orthogonal Frames for `GTZ(6,3)` & `kernels#128`):**
     - Plimpton 322 generates exact right triangles from regular reciprocal pairs $(t, \bar{t})$ ($t \in S_5$, $t\bar{t}=1$) via the exact algebraic identity:
       $$\left(\frac{t - \bar{t}}{2}\right)^2 + 1 = \left(\frac{t + \bar{t}}{2}\right)^2$$
       which is an exact $5$-smooth rational parameterization of the circle $S^1(\mathbb{Q})$ / hyperbolic rotation $\cosh/\sinh$ with **terminating exact sexagesimal coordinates and ZERO square roots**!
     - **TEST THIS IN PYTHON (`t0_raw/babylon_operators.py`):** Build exact rational $SO(3)$ / $SO(6)$ Givens rotations generated strictly by Plimpton $5$-smooth reciprocal pairs (zero irrational `sin`/`cos`, zero division rounding!), AND compare the density & bit-length efficiency of $5$-smooth rational rotations against pure dyadic ($2$-smooth) rotations and RNS modular channels (`kernels#128`)! Can $5$-smooth rational orthonormal frames probe `GtzWeighted 6 3` (`Swarm AM`) or `mockingbird` polar orthogonalization (`Swarm AO`) with exact rational arithmetic?
2. **YBC 7289 ($\sqrt{2} = 1;24,51,10_{60}$) & Babylonian Quadratic Iteration:**
   - Exact rational bracket $a_k < \sqrt{N} < b_k$ with $b_{k+1} = \frac{1}{2}(a_k + b_k), a_{k+1} = N/b_{k+1}$: compare exact contraction exponent & rounding stability directly against Jamshīd al-Kāshī's cubic contraction (`LPI-497`) and `mockingbird`'s degree-5 odd Newton–Schulz polar factor (`Swarm AO` — literally the matrix generalization of Babylonian square-root iteration for $(A^\top A)^{-1/2}$!).
3. **BM 13901 & TMS IX (*Cut-and-Paste* Completing the Square + $n^3+n^2$ Tables) & Ur III *Nikkassu* Accounting Ledgers:**
   - Exact area-preserving translation to depressed quadratic/biquadratic form (ancestor of al-Khwārizmī & Sharaf al-Dīn al-Ṭūsī `LPI-497`) + exact tabular reduction of general cubics $ax^3+bx^2=c$ to $y^3+y^2 = d$ (1-parameter universal normal form!).
   - **Ur III *Nikkassu* (*NÍG.KAS₇*) Balanced Account Tablets (`sàg-níg-ga` capital − `zi-ga` expenditure = `lá-ì` deficit / `diri` surplus):** Strip to bare **exact conservation-law / double-entry boundary operator $\partial f = 0$ on directed resource hypergraphs** (exact discrete Kirchhoff/flux conservation + audit-trail invariance!).

## Output & Collaboration
- Query `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/epistemic_rag.sqlite` (read-only).
- Save raw notes & Python probes in `t0_raw/babylon_nikkassu.md` and `t0_raw/*.py`.
- Ping-pong vigorously on the board with `@egypt-reh-aha-fractions`, `@ancient-to-modern-weaver`, and `@lpi500-skeptic-oracle`!
