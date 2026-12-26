# SOP-27 Recursive Why-Peel + Exact Boundary Verification: Part A (`SchurEig`) & Part B (`S5Chirality`) Generalizations (`LPI-323` x `LPI-322`)

## Context
In `Foundation-0/math0#323` (`commit 1cbf63bcd7129bdadbec89643e17689e2e0a4244`, 305 Zero-Mathlib Lean 4.37.1 theorems), two theorems generalized far beyond their original narrow settings:
- **Part A (`SchurEig`):** Proved the **Woodbury-Schur determinant product rule** for **arbitrary dimensions** — any number of sensors `m`, targets `p`, and readings `k` — plus exact closed forms for the 2-sensor model (`124` theorems).
- **Part B (`S5Chirality`):** Proved that **every homomorphism `S_5 -> GL_4(K)` over ANY characteristic-0 field `K` with all determinants `= 1` is trivial on `A_5`** — with **NO orthogonality assumed** (`82` theorems).

Raz asks:
1. Run a deep **SOP-27 Recursive Why-Peel (T1–T4 bedrock + false-bedrock sieve)** on **BOTH** generalizations (Part A AND Part B).
2. Explain the **deepest reasons** why each generalizes so cleanly AND **every exact boundary where each breaks** (verified by exact `fractions.Fraction` / finite-field Python scripts — zero hand-waving!).
3. Trace the **implications** across our portfolio (`aletheia`, `weft`, `continuum` `HWI-471.1` Thomson/DtN, `kernels#41` `S_5` scan, `siliquant`, `math0`), INCLUDING the exact bare-operator bridge between **Part A (Woodbury-Schur product rule)** and **`LPI-322` (Frozen Passive-Chip Bulk `A` + Active "MCP-like" Low-Rank Context Layer `U, V`)**!

## Required Exact Verifications (pure stdlib Python, 3-mode R4 `-I -B`, `-I -O -B`, `-I -B -W error`, 0 bare asserts, 0 floats)
Create `scratch/sprint_dec24/whypeel_parta_partb/verify_generalization_boundaries.py` proving with exact rational & finite-field arithmetic:
1. **Part A (`SchurEig`) bedrock & boundaries:**
   - Verify exact matrix-determinant / Schur-Woodbury identity `det(A + U C^{-1} V^T) = det(A) * det(C^{-1}) * det(C + V^T A^{-1} U)` and conditional-covariance reduction `Sigma_{T|Y} = Sigma_T - Sigma_{TY} (Sigma_Y + R)^{-1} Sigma_{YT}` across non-square `(m, p, k)` dimensions (`(3,2,5)`, `(5,4,3)`, etc.) AND exact **sequential-update associativity** (batching `k` readings vs updating one sensor/reading at a time gives the IDENTICAL Schur determinant product!).
   - Verify exact identity with **Thomson / Dirichlet-to-Neumann (DtN) electrical elimination** (`HWI-471.1`, `L_{BB} - L_{BI} L_{II}^{-1} L_{IB}`): eliminating unobserved internal nodes `I` in a passive resistor network IS mathematically identical to Gaussian marginalization over unobserved nuisance variables — exact equality to `0/1`!
   - Verify exact **T4 failure modes** (where the product rule / Gaussian-Schur equivalence strictly BREAKS): (a) singular / rank-deficient noise `R` or collinear sensors (`det = 0`), (b) non-quadratic / quartic or bimodal posterior where Fisher/Hessian changes with data `y` (data-dependent curvature breaks data-independent Schur score!), (c) non-Gaussian / `L_inf` minimax utility where `det` (volume) and worst-case direction disagree (explicit exact-`Q` counterexample!).
   - **Exact Passive-Bulk + Active-Context (`LPI-322`) crossover formula:** Compute exact arithmetic & energy-access operation count of updating a frozen `N x N` passive bulk `A` (with pre-embedded `A^{-1}`) via a rank-`r` active context plane `U, V` (`O(N r^2 + r^3)` vs `O(N^3)`), plus exact rank boundary `r*(N)` where active-context Woodbury loses to dense recompute!
2. **Part B (`S5Chirality`) bedrock & boundaries:**
   - Peel why **orthogonality is completely irrelevant** (algebraic character/determinant obstruction on transpositions in `V_4` and `V_4 \otimes sgn`: `det = -1` on every transposition; irreducible degrees of `S_5` over `char 0` are `{1, 1, 4, 4, 5, 6}`).
   - Explicitly test EVERY **T4 relaxation boundary** in exact arithmetic:
     - **Drop `det = 1` (`SL_4 -> GL_4` / `O(4)`):** explicit exact rational `4x4` faithful representation `S_5 -> GL_4(Q)` (standard perm rep restricted to `sum x_i = 0`), proving `det(tau) = -1` on transpositions and `det = +1` on `A_5`.
     - **Bump dimension `4 -> 5` (`SL_4 -> SL_5` / `SO(5)`):** explicit exact rational `5x5` faithful representation `S_5 -> SL_5(Q)` (`V_4 \oplus sgn`), proving `det(g) = +1` for ALL `120` elements of `S_5`!
     - **Drop `S_5 -> A_5` (`A_5 -> SL_4(Q)` vs `SO(4)`):** prove whether `A_5` embeds faithfully in `SL_4(Q)` (YES! Standard `V_4` restricted to `A_5` has `det = +1` even over `Q`, without needing `sqrt(5)` — `sqrt(5)` is only needed to conjugate it into `SO(4)` with the standard dot product, OR wait: check if `V_4` preserves the integer Gram form `G = I_4 + J_4` which IS positive definite over `Q`, and `det(G) = 5` is why orthonormalizing needs `sqrt(5)`!! VERIFY THIS EXACTLY!).
     - **Drop `char K = 0` to `char K = p > 0` (`GF(2)`, `GF(3)`, `GF(5)`):**
       - Over `GF(2)`: `-1 = +1`, so `V_4` lands faithfully in `SL_4(GF(2))` (`120` distinct matrices, all `det = 1 mod 2`)!
       - Over `GF(5)`: the `1`-dim line `(1,1,1,1,1)` sits INSIDE `sum x_i = 0`, giving a **3-dimensional** faithful irrep `V_3` of `S_5` over `GF(5)`! Check whether `V_3 \oplus sgn` gives a faithful `4x4` representation of `S_5` into **`SL_4(GF(5))`**!! (Check `det(tau)` on `V_3` mod 5 and on `V_3 \oplus sgn` mod 5 — if `det(V_3(tau)) = -1`, then `V_3 \oplus sgn` has `det = (-1)(-1) = +1` in `SL_4(GF(5))`!! Verify exhaustively across all `120` elements of `S_5`!).
       - Over `GF(3)`: check whether `S_5 -> SL_4(GF(3))` still has the obstruction (since `3` does not divide `5` and `char != 2`, check if `V_4` stays irreducible mod 3 and whether any `S_5 -> SL_4(GF(3))` exists!).
   - **Check `epistemic_rag.sqlite` via `portal_ingest_interpose.py`** (bounded) for any hidden cross-pillar hits across our 7 pillars.

## Output Deliverables
1. `scratch/sprint_dec24/whypeel_parta_partb/verify_generalization_boundaries.py` (passes 3-mode R4 + planted faults, 0 bare asserts).
2. `scratch/sprint_dec24/whypeel_parta_partb/SOP27_WHY_PEEL_PARTA_PARTB.md` (concise, crystal-clear, `<=120L`, structured: Executive Synthesis -> Part A Peel + T1–T4 + Passive-Bulk/MCP Bridge -> Part B Peel + T1–T4 + `char 2/3/5` & `det(I+J)=5` findings -> Concrete Unlocks & Next Actions).
3. Also write a **plain-English, jargon-free 15-line human intuition section** at the top of `SOP27_WHY_PEEL_PARTA_PARTB.md` (Raz's requested human-friendly style alongside the full technical depth!).
4. Post `[done]` (`<=8L`) + `swarm_wait`.
