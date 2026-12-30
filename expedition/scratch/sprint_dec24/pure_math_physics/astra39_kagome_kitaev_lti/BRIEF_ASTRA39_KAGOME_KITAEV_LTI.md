# ASTRA-39: Exact-Rational Thermodynamic-Limit Energy Enclosures for the 2D Kagome J1-J2 and 2D Honeycomb Kitaev-Heisenberg Spin-1/2 Models

## Scientific Mission (CPU-Only, Exact Rational Certificates)
Build the companion exact-rational Local Translation-Invariant (LTI) + Variational Periodic-Tile energy enclosure portfolio completing our 5-lattice 2D Frustrated Quantum Magnetism suite (following `physics0#40` Square J1-J2 and `ASTRA-33` Shastry-Sutherland + Triangular J1-J2).

Working directory (write ALL files here):
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra39_kagome_kitaev_lti/`
Required report:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra39_kagome_kitaev_lti/ASTRA39_KAGOME_KITAEV_REPORT.md`

## Reference Architecture (Read-Only Reuse of Lessons Learned — Build Clean Self-Contained Code!)
- Study `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/astra33_quantum_spin_liquids_lti/` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/spin_liquids_blinded_audit_r1/candidate_hardening.patch` so every single audit lesson (`F1–F4`: catch `RecursionError` as `ValueError` in JSON loads, explicit rounding tie rule, honest fragility disclosures, Python `>= 3.10` statement, AST `floats=0 true_div=0 assert=0 imports=stdlib`, `6x6`/`8x8` torus check, periodic-tile upper bounds) is baked in from day 1!
- Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (with `CUDA_VISIBLE_DEVICES=""`) for SDP solving (`scipy`/`cvxpy`/`clarabel`/`scs`/`numpy`) during certificate generation ONLY.
- The **verifier** (`verify_kagome_kitaev_lti.py`), **mutation tester** (`mutate_kagome_kitaev_lti.py`), and **tile checker** (`check_periodic_tiles.py`) MUST be **100% pure stdlib, zero floats, zero `/` true-division, zero bare `assert`s**, running cleanly under system `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` with byte-identical stdout and `0` stderr!

## Target Hamiltonians & Exact Conventions ($\mathbf{S}_i = \boldsymbol{\sigma}_i / 2$, each undirected bond counted once, energy per spin)

### Pillar 1: 2D Kagome $J_1$-$J_2$ Spin-1/2 Antiferromagnetic Heisenberg Model
- Unit cell: 3 sites (`A, B, C`), 6 nearest-neighbor ($J_1 = 1$) bonds per cell (two corner-sharing triangles), 6 next-nearest-neighbor ($J_2 = q$) bonds per cell, $D_6$ / hexagonal point group ($|G/T| = 12$).
- $H_{\text{Kagome}}(q) = \sum_{\langle i,j \rangle_1} \mathbf{S}_i \cdot \mathbf{S}_j + q \sum_{\langle i,j \rangle_2} \mathbf{S}_i \cdot \mathbf{S}_j$ (per spin: divide cell operator by 3).
- **Exact Control + Frustrated Spin-Liquid Frontier:**
  - $q = 0$ (Pure Kagome AFHM — compare rigorously against Anderson triangle bound `-1/2`? Wait: exact single-triangle bound is `-1/2` per spin since 2 triangles per 3 spins gives `2 * (-3/4) / 3 = -1/2`! Plus compare against larger published exact cluster/SDP bounds such as 12-site star / 13-site / 18-site / Kull-Schuch / Wang-Lin / Ralko / Baumgratz-Plenio — search web/arXiv thoroughly via `PRIOR_ART_KAGOME_KITAEV.md` and NEVER overclaim `N2` if a published $q=0$ bound beats yours!).
  - $q \in \{1/20, 1/10, 3/20, 1/5, 1/4\}$ (and/or negative $q = -1/10$ ferromagnetic $J_2$ if interesting): target the frustrated $q > 0$ Kagome $J_1$-$J_2$ regime (where DMRG/VMC locates the chiral / $\mathbb{Z}_2$ / $U(1)$ spin-liquid transitions around $q \approx 0.05 - 0.25$!) using multi-site overlapping LTI patches (e.g., 6-site hexagon + 8/9/10/12-site bow-tie/star/david-star patches in $SU(2)$-invariant swap/Pauli bases or $S^z$/$C_2$ symmetry blocks!) + exact rational variational periodic-tile upper bounds $U(q)$ + continuous coupling-interval enclosures via convexity/concavity!

### Pillar 2: 2D Honeycomb Kitaev-Heisenberg Spin-1/2 Model
- Unit cell: 2 sites (`A, B`), 3 nearest-neighbor bonds per cell with directional bond types $\gamma \in \{x, y, z\}$ (one $x$-bond, one $y$-bond, one $z$-bond per cell), point group with combined lattice + spin permutation symmetry ($S_3$ permuting $(x,y,z)$ bonds simultaneously with $(S^x, S^y, S^z)$, plus inversion/reflection!).
- Parameterization (pick rational $(J, K)$ pairs cleanly so every Hamiltonian coefficient is an exact small rational!):
  $H_{\text{KH}}(J, K) = J \sum_{\langle i,j \rangle} \mathbf{S}_i \cdot \mathbf{S}_j + K \sum_{\langle i,j \rangle_\gamma} S_i^\gamma S_j^\gamma$ (note: verify the standard convention in Chaloupka-Jackeli-Khaliullin 2010/2013 vs Kitaev 2006 where $H_K = -\sum K S_i^\gamma S_j^\gamma$ or $+\sum K S_i^\gamma S_j^\gamma$ with $\sigma_i^\gamma \sigma_j^\gamma = 4 S_i^\gamma S_j^\gamma$; state the exact conversion explicitly so there is zero factor-of-4 ambiguity!).
- **Exact Control + Frustrated Kitaev-Heisenberg Frontier:**
  - **Pure Kitaev point ($J = 0, K = \pm 1$):** Kitaev (2006) proved the exact thermodynamic-limit ground-state energy per spin in closed integral form (`e_0 = -0.19682...` in $\mathbf{S}_i = \boldsymbol{\sigma}_i/2$ units, i.e., `-(1/4) * 0.78729...` — derive and verify the exact integral to 12+ digits!). Notice the Kitaev model breaks $SU(2)$ to discrete spin-flip symmetries ($\mathbb{Z}_2^3$ parity on $S^x, S^y, S^z$ + $S_3$ axis permutations + plaquette flux operators $W_p$!), so exact-rational LTI in Pauli/computational basis (NOT just $SU(2)$ swap operators!) is REQUIRED and naturally captures the anisotropic $S_i^\gamma S_j^\gamma$ terms!
  - **Pure Honeycomb AFHM ($J = 1, K = 0$):** exact control vs known Honeycomb AFHM bounds (Anderson dimer `-3/8`? Wait: 3 bonds per 2 spins -> dimer bound is `3/2 * (-3/4) / 2`? No, 1.5 bonds/spin -> `3 * (-3/4) / 2 = -9/8` naive dimer, `(-1/4 - 1/2)` star bound = `-3/4` -> check exact star/hexagon bounds and literature!).
  - **Frustrated Kitaev-Heisenberg spin-liquid & stripy/zigzag transition regime** (both AFM Kitaev $K > 0, J > 0$ and FM Kitaev $K < 0, J > 0$, e.g., $(J, K) \in \{(1, 0), (0, 1), (0, -1), (1, -2), (1, -4), (1, 2), (1, 4)\}$ — note that at $(J, K) = (1, -2)$ the Klein duality maps the Kitaev-Heisenberg model to a **pure ferromagnet** with an **EXACT analytical ground-state energy** — check the exact Klein-dual point as a SECOND exact $L = U$ control!!).

## Rigorous Verification, Prior-Art, and Honest Law-4 Requirements
1. **Exact-Rational Certificates (`certificates/*.json`):**
   - Every certificate MUST prove an exact thermodynamic-limit lower bound $L \in \mathbb{Q}$ via an explicit finite-patch LTI decomposition with exact integer/rational PSD proof (exact rational $LDL^T$ or Bareiss elimination, `0` floats) AND an exact rational variational periodic-tile upper bound $U \in \mathbb{Q}$ ($L \le e_0 \le U$), plus exact $L = U$ at the Klein-dual ferromagnetic point (and exact Kitaev integral comparison at $J=0, K=\pm 1$).
   - Verify exact operator plane identity on the infinite lattice AND replay on finite periodic tori (`6x6` and `8x8` unit cells via `--torus-check`) AND verify every periodic tile via `check_periodic_tiles.py`.
2. **Ruthless Prior-Art Audit (`PRIOR_ART_KAGOME_KITAEV.md`):**
   - Search and compare rigorously against ALL known exact thermodynamic-limit lower bounds for Kagome $J_1$-$J_2$ (Anderson triangle, 6-site/12-site star, Kull-Schuch 2024 arXiv:2212.03014 / PRX Quantum, Wang-Lin, Baumgratz-Plenio, etc.) and Honeycomb Kitaev-Heisenberg (Kitaev 2006 exact integral, Anderson star/hexagon, Klein-dual exact point, Kull-Schuch 2024 if applicable, SDP/LTI papers).
   - Tag every single point strictly and honestly (`N2` / `N1` / `N0`), explicitly marking search-relative caveats and fragile margins (`F3` lesson!), and NEVER overclaiming!
3. **Full Audit Suite:**
   - `verify_kagome_kitaev_lti.py` (pure stdlib, AST-verified `floats=0 true_div=0 assert=0 imports=stdlib`, `RecursionError -> ValueError` guard, Python `>= 3.10` stated, `3x R4` byte-identical, `0` stderr).
   - `mutate_kagome_kitaev_lti.py` (`100%` kill rate, `0` survivors, `3x R4` byte-identical, `0` stderr).
   - `check_periodic_tiles.py` (PASS, `0` stderr).
   - `SHA256SUMS` sealing every deliverable.
   - `ASTRA39_KAGOME_KITAEV_REPORT.md` with complete tables, continuous interval bounds, exact Klein-dual & Kitaev controls, honest scope caveats, and exact `3x R4` SHA-256 digests.
