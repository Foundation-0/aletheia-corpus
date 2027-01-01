# Cross-Family Adversarial Guillotine: Universal Regular Bochner-Forman Theorem & Higher-Dim Delta_k Margin

Read:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/phase0_genesis/wave2_faraday_pde_alg/nonabelian_forman/NEON_NONABELIAN_FORMAN_CLASSIFICATION.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/phase0_genesis/wave2_faraday_pde_alg/nonabelian_forman/universal_regular/NEON_UNIVERSAL_FORMAN_BOCHNER.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/phase0_genesis/wave2_faraday_pde_alg/nonabelian_forman/universal_regular/verify_universal_bochner.py`

Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/phase0_genesis/wave2_faraday_pde_alg/nonabelian_forman/universal_regular/astra_guillotine/`

## Mission (Zero-Shared-Code Cross-Family Referee!)
Be RUTHLESS! Independently build exact rational/integer Hodge Laplacians $\Delta_1 = d_0 d_0^* + d_1^* d_1$ and $\Delta_2 = d_1 d_1^* + d_2^* d_2$ on flag simplicial complexes (ZERO shared code, ZERO floats!) and test EVERY theorem in `NEON_UNIVERSAL_FORMAN_BOCHNER.md`:

1. **Theorem 1 (Universal $F_1 \ge 0$ Regular Rigidity — ZERO group/symmetry assumption!):**
   - Claim: For EVERY finite connected $d$-regular simple graph $G$ with augmented Forman curvature $F_1(e) = 4 - 2d + 3t(e) \ge 0$ on all edges, $\beta_1(G; \mathbb{Q}) > 0 \iff G \cong C_\ell[K_t]$ ($\ell \ge 4, t \ge 1, d = 3t - 1, \min F_1 = 0, \beta_1 = 1$).
   - **CHECK THE BOCHNER-GERSHGORIN PROOF LINE BY LINE!** Wait: on $\Delta_1 = d_0 d_0^* + d_1^* d_1$:
     - What is the diagonal entry $(\Delta_1)_{e,e}$? (`2 + t(e)`!)
     - What is the sum of absolute values of off-diagonal entries $\sum_{e' \ne e} |(\Delta_1)_{e, e'}|$? Check carefully! Two edges sharing a vertex $v$ contribute $\pm 1$ in $d_0 d_0^*$, AND if they lie in a common triangle $T$ they contribute $\mp 1$ in $d_1^* d_1$ — DOES THAT CANCEL TO ZERO?! Check signs carefully!!
     - Let's check: for an edge $e = uv$, there are $(d-1)$ other edges at $u$ and $(d-1)$ other edges at $v$; of those $2(d-1)$ incident edges, $2 t(e)$ belong to the $t(e)$ triangles containing $e$ (cancellation in $d_0 d_0^* + d_1^* d_1$!), leaving $2(d-1) - 2t(e)$ non-triangle incident edges with off-diagonal entry $\pm 1$!
     - THEN diagonal minus off-diagonal sum is:
       $$(2 + t(e)) - \big(2(d-1) - 2t(e)\big) = 4 - 2d + 3t(e) = F_1(e)!!$$
     - **WHOA!! CHECK WHETHER THERE ARE ANY OTHER OFF-DIAGONAL ENTRIES OR SIGN OBSTRUCTIONS!!** And check the EQUALITY case $F_1(e) = 0$ on the support of a harmonic 1-cochain $\alpha$: can a disconnected / non-cycle blowup / twisted Möbius-strip blowup (e.g. half-twist / non-orientable or weird $d$-regular graph!) satisfy the equality case WITHOUT being $C_\ell[K_t]$?! TRY RUTHLESSLY TO BUILD A COUNTEREXAMPLE!
2. **Mod-3 Universal Regular Law ($F_1 \ge -1, d \not\equiv 1 \pmod 3$):** Verify $F_1 \equiv 1 + d \pmod 3$ and every step of the $d \equiv 0, 2 \pmod 3$ consequence!
3. **4th Non-VT Regular Family $C_{3k}[(K_t, K_{t+1}, K_{t+1})^k]$ at $d = 3t+1, F_1 \ge -1$:** Verify exact $F_1 \in [-1, 3t+2]$ and $\beta_1(\mathbb{Q}) = 1$ independently! Also test whether the vertex-transitive 3-family classification $\{C_\ell[K_t], C_\ell^2, L(H_{\text{tf}})\}$ has ANY counterexample among larger vertex-transitive graphs!
4. **Higher-Dimensional $\Delta_k$ Bochner-Forman Margin ($k \ge 2$):**
   - Independently compute the EXACT diagonal entry and off-diagonal absolute sum of $\Delta_k = d_{k-1} d_{k-1}^* + d_k^* d_k$ on a flag complex! Does the margin REALLY equal $F_k(\sigma) = 2(k+1) - \sum_i t(\tau_i) + (k+2) q(\sigma)$ identically (or check for missing terms from codimension-2 intersections / signs!)?
   - Verify the 21-vertex Flag $\mathbb{RP}^2$ ($F_2 \equiv 0$, $\beta_2(\mathbb{Q}) = 0$, $\beta_2(\mathbb{F}_2) = 1$) AND $K_{2^r}$ / Flat Flag Torus $T_{4,4}[K_2]$!
5. **Honest Prior-Art Check (`N0`/`N1`/`N2`):** Check Forman (2003, *Bochner's Method for Cell Complexes and Combinatorial Ricci Curvature*, Discrete Comput. Geom. 29:323–374), Eckmann (1944), Horak–Jost (2013), Garland (1973), Ballmann–Świątkowski! What part is classical Forman 2003 vs genuinely new (`N2` exact equality rigidity classification $C_\ell[K_t]$ for all $d$-regular graphs, exact mod-3 law, $L(H)$ cubic-coset ladder, 4th non-VT family, $\mathbb{RP}^2$ torsion separation)?! DO NOT OVERCLAIM CLASSICAL FORMAN 2003 AS NEW — BE 100% HONEST!

## Deliverables
1. `verify_bochner_forman_guillotine.py` (Pure Python stdlib, ZERO floats, ZERO bare `assert`s, R4 3-mode parity).
2. `ASTRA_GUILLOTINE_UNIVERSAL_BOCHNER_FORMAN.md` (<=120 lines): Per-theorem verdict (`SURVIVED_SHIP_MATH0`, `SURVIVED_REFINED`, or `FALSIFIED_COUNTEREXAMPLE`), exact prior-art separation (Forman 2003 vs new `N2` theorems!), any counterexamples found, and R4 SHA-256 receipt!
