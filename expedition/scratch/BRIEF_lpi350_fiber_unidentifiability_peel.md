# Brief: Deep SOP-27 Why-Peel, Formalization & Cross-Pillar Convergence of the Fiber-Unidentifiability Theorem (`LPI-350`)

CPU-only. ZERO GPU usage. ZERO git push. ZERO `gh pr create`.

## Primary Sources (`T^0`)
Read:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_zenodo_25580159/WEAVER_808_BRAID_SYNTHESIS.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/kaizen_delta_20/FINDINGS.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/retro_eim1/STAGE1B_ASTRA_RECEIPT.md` (Q3, Q9)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/retro_peer1224/STAGE2B_ASTRA_RECEIPT.md` (A3, E1, E2, E3)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/siliquant_e1_ridge_probe/PEEL_E1_RECEIPT.md` (3-term codec cross-moment `(B-C)/(A-C)` and finite-sample estimation budget)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/crystalspinor_v2_probe/PEEL_B1_RECEIPT.md` (`B1` exact Gram regime split)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_zenodo_25580159/PORTAL_25580159_RECEIPT.md`

## Mission: Deep SOP-25 x SOP-27 Recursive "Why?" Peeling + T1-T4 False-Bedrock Sieve
Start from the baseline 2-point bound:
$$\forall S:\mathcal X \to \mathcal Y,\ F:\mathcal X \to \mathbb R,\quad S(x)=S(x') \implies \inf_{\hat F}\max_{u\in\{x,x'\}}|\hat F(S(u))-F(u)| \ge \tfrac12|F(x)-F(x')|.$$

Peel it recursively layer-by-layer down to certified mathematical bedrock (STOP at proven bounds; zero metaphysics; honest Law-4 novelty accounting!):
1. **Honest Law-4 Prior-Art Separation (`N0` vs `N1`):**
   - Explicitly separate what is classical `N0` (Le Cam two-point method, Donoho-Liu modulus of continuity $\omega(0)/2$, Blackwell sufficiency/garbling, Chebyshev center radius) from what is genuinely sharper/structural `N1` across our domains!
2. **T1 (Prototype / Loss / Noise Split):**
   - Peel beyond $L_\infty$ 2-point error to exact $L_2$ conditional-variance decomposition $\inf_{\hat F} \mathbb E[(F-\hat F(S))^2] = \mathbb E[\mathrm{Var}(F \mid S)]$, weighted minimax radius (Chebyshev radius of $F(S^{-1}(y))$), and the **two-layer decomposition** revealed by `SiliQuant E1`: (a) **structural fiber floor** (summary $S$ omits a coordinate like sign or codec cross-moment $C = -\mathbb E[SE]$), vs (b) **finite-sample splitting tax** (adding the splitting coordinate $\hat C$ eliminates the structural fiber floor, YET finite-sample estimation variance can exceed the gain when $\mathrm{Var}(\hat C)$ exceeds the fiber gap, yielding an exact crossover threshold!).
3. **T2 (Basis / Algebraic-Quotient Representation Swap):**
   - Formulate the **Exact Quotient-Fiber Splitting Calculus** on linear, affine, quadratic, and finite-group/Boolean summary maps $S$:
     - Exact duality: fiber diameter $\sup_{S(x)=S(x')} |F(x)-F(x')|$ = exact LP / conic dual norm on $\ker(S)$ (connecting directly to `Foundation-0/quotient-lp-bounds`!).
     - Minimal splitting rank / projection theorem: exact minimum number of linear/boolean/sign/boundary witnesses required to reduce $\mathrm{diam}_F(S^{-1}(y)) = 0$ across:
       1. Gauge-orbit fibers (`EIM-1 Q3` $2^f$ shared-beat orders & `Q9` $(4,1,z,1,z,5)$ pinned by `C3=8+z`),
       2. Causal-prefix vs global-scale fibers (`A3` global activation scale leaking suffix into prefix: `1,536` W8A8 / `892` Q1.15 -> `0` under causal-row splitting),
       3. Signed-covariance & codec cross-term fibers (`E1` `5/7` vs `5/3`, 3-term `(B-C)/(A-C)`, `E3` clipped `2` vs pooled `8/5`),
       4. Spectral / Schur / Sturm boundary fibers (`Portal 808` uncorrected prefix $P_{1..J}>0$ vs tail-corrected $p_{J+1}^2-3p_J$, Foster sum `9` vs 45-pair resistance vector, `W8/W16` norm-preserving bit flips, `LOP3` 128 quadratic vs 128 cubic ANF parity `popcount(tt) mod 2`),
       5. Orientation / radial fibers (`CrystalSpinor` $\det Q = \pm 1$ mirror & $S^2$ unit-row radial collapse `+1/45 -> 0`).
4. **T3 (Dual / Inversion Flip — When Fiber Collapse Is DESIRABLE!):**
   - Flip the theorem: when IS fiber collapse a *feature* (invariance/compression/gauge-quotienting when $F$ is constant on fibers $S^{-1}(y)$) vs a *bug* (aliasing/unidentifiability when $F$ varies on $S^{-1}(y)$)? State the exact necessary & sufficient **Factorization / Quotient-Consistency Criterion**: $F$ is zero-error recoverable from $S$ iff $\ker_{\sim}(S) \subseteq \ker_{\sim}(F)$ (the exact coequalizer / universal property of the quotient!). Quantify the exact defect when $\ker(S) \not\subseteq \ker(F)$ in $L_\infty$, $L_2$, and quadratic-risk (ridge) metrics!
5. **T4 (Exact Certificates — Exact-$\mathbb Q$ Python Oracle + Self-Contained Lean 4 Module):**
   - Build `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/fiber_unidentifiability/verify_fiber_unidentifiability.py` (`fractions.Fraction` exact-$\mathbb Q$, 0 floats) verifying every theorem, Chebyshev-radius exact tightness, $L_2$ fiber variance identity, quadratic-risk structural-vs-estimation crossover, dual LP witness on $\ker(S)$, and ALL 7 concrete domain fiber pairs + splits across `3x -I -B`, `-I -O -B`, and `-I -B -W error` (byte-identical stdout!).
   - Write a clean, self-contained Lean 4 file `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/fiber_unidentifiability/FiberUnidentifiability.lean` (ZERO `sorry`, ZERO custom `axiom`, compatible with Lean 4 in `[REDACTED_SECRET:unix_home_path]/Projects/math0` — test compiling it cleanly against `[REDACTED_SECRET:unix_home_path]/Projects/math0` or `lean` WITHOUT leaving dirty files in `[REDACTED_SECRET:unix_home_path]/Projects/math0`!) proving:
     1. General $L_\infty$ minimax fiber lower bound & exact Chebyshev-midpoint attainment on any finite fiber,
     2. Necessary & sufficient quotient-factorization criterion ($\forall x\,x', S x = S x' \to F x = F x' \iff \exists g, F = g \circ S$),
     3. Exact $L_2$ fiber variance lower bound (Pythagorean orthogonality on finite weighted fibers),
     4. Exact quadratic-risk structural-vs-variance splitting crossover theorem (`E1` 3-term vs 2-term),
     5. Minimal linear splitting rank / kernel-vanishing criterion on vector spaces / $\mathbb Q^n$.
6. **Target-Repo Publishing Map:**
   - Specify exact repo placement for shipping next: (i) `Foundation-0/math0` (Lean 4 theorem + exact-$\mathbb Q$ verifier + blog/note), (ii) `Foundation-0/quotient-lp-bounds` (quotient-fiber dual LP diameter theorem), (iii) `Moissanite-Labs/quant` & `siliconcordat/weft` (applied fiber-split notes for `A3` & `E1`).

## Deliverables (in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/fiber_unidentifiability/`)
1. `FIBER_UNIDENTIFIABILITY_WHY_PEEL.md` (with a crisp, jargon-free first-principles human explanation section right at the top for Raz, followed by the full formal peeling, T1-T4 sieve, Law-4 novelty accounting, 7-pillar convergence matrix, and repo shipping map).
2. `verify_fiber_unidentifiability.py` + `verify_fiber_unidentifiability.out` (3-mode byte-identical).
3. `FiberUnidentifiability.lean` (verified with `lean` / `lake env lean` if available, zero `sorry`, zero extra axioms!).
4. Concise receipt (`<=30 lines`) at `LPI350_PEEL_RECEIPT.md` with exact SHA-256s, Lean compile status, oracle pass counts, Law-4 verdict, and concrete PR plan.
