Build a clean, self-contained, 100% deterministic exact-Z/Q mathematical verification suite in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/c2_thomson_schur_nedo/` unifying **Thomson-Dirichlet Resistor-Network Duality, Kron/Schur Reduction, Foster's Theorem, Exact Sherman-Morrison Rayleigh Updates, Resistance-Distance NeDO Gram Embeddability, and Faddeev-LeVerrier Resolvent Identities**.

### Strict Requirements
1. Pure Python stdlib ONLY (`int`, `fractions.Fraction`, `math`, `json`, `hashlib`, `pathlib`). ZERO third-party imports (`numpy`/`scipy` banned!), ZERO floating-point arithmetic anywhere, ZERO bare `assert`s (use explicit `check(cond, label)` counting `total` and `failures` so `-I -B`, `-I -O -B`, and `-I -B -W error` execute identically!).
2. Write deterministic `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/c2_thomson_schur_nedo/C2_THOMSON_SCHUR_NEDO_CERT.json` (sorted keys, exact rational strings/integers, zero timestamps).
3. ZERO AI/vendor/CLI mentions or internal IDs in any file.

### Verify All 4 Pillars with Exact Zero-Shared-Code Cross-Checks

#### Pillar 1 — Exact-Q Thomson-Dirichlet Duality & Kron/Schur Reduction (`Lambda_B = L_BB - L_BI L_II^(-1) L_IB`)
- Build an exact `Fraction` Gaussian-elimination solver (zero floats) and test across at least **5 distinct weighted connected resistor networks** with exact rational positive conductances `c_e > 0`:
  1. Unbalanced weighted Wheatstone bridge (`n=4, 5` edges with distinct rational conductances `c = [2, 3, 5, 7, 11]`),
  2. Weighted complete graph `K_4` (`n=4, 6` edges),
  3. Weighted wheel graph `W_5` (`n=5, 8` edges),
  4. Weighted triangular prism (`n=6, 9` edges),
  5. Weighted Petersen-like / 2-shell ladder network (`n=6, 8` edges) with interior nodes `I` and boundary nodes `B`.
- For EVERY network and terminal pair `(s, t)`:
  1. Compute exact harmonic potential `v*` solving `L v* = e_s - e_t` (fixing `v*(t) = 0`), effective resistance `R_eff(s,t) = v*(s) - v*(t)`, and exact harmonic current `i*_e = c_e (v*_u - v*_w)`.
  2. Verify exact **Thomson-Dirichlet equality**: `R_eff(s,t) = v*^T L v* = sum_e (i*_e)^2 / c_e`.
  3. Construct explicit non-zero divergence-free cycle circulations `delta` (`B delta = 0`, `delta != 0`) and verify the exact **Pythagorean Thomson excess**:
     `sum_e (i*_e + delta_e)^2 / c_e = R_eff(s,t) + sum_e delta_e^2 / c_e > R_eff(s,t)`.
  4. Perform exact **Kron/Schur reduction** eliminating interior nodes `I = V \ {s, t}`:
     `Lambda_2 = L_BB - L_BI L_II^(-1) L_IB` (exact `2x2` matrix!).
     Verify `Lambda_2 = (1 / R_eff(s,t)) * [[1, -1], [-1, 1]]` IDENTICALLY for every network and terminal pair!
  5. Verify multi-terminal Kron/Schur energy preservation (`|B| = 3`): for arbitrary boundary potential `v_B`, exact interior harmonic extension `v_I = -L_II^(-1) L_IB v_B` satisfies `v^T L v = v_B^T Lambda_B v_B` identically!

#### Pillar 2 — Foster's First Theorem & Exact Sherman-Morrison Rayleigh Conductance-Update Law
- Across ALL 5 weighted networks:
  1. Verify exact **Foster's First Theorem**: `sum_{e in E} c_e * R_eff(e) = |V| - 1` EXACTLY over `Fraction`!
  2. Verify exact **Sherman-Morrison Rayleigh Monotonicity Update**: for any edge `e = (u, w)` whose conductance increases by exact `dc > 0` (`c_e -> c_e + dc`), compute `R_eff_new(s,t)` directly from the modified Laplacian AND compare against the closed-form rank-1 Schur formula:
     `R_eff_new(s,t) = R_eff(s,t) - dc * (v*_u - v*_w)^2 / (1 + dc * R_eff(u,w))`!
     Confirm **0 error** (`Fraction` equality) AND strict monotonicity `R_eff_new(s,t) <= R_eff(s,t)` (strict `<` whenever `v*_u != v*_w`)!

#### Pillar 3 — Exact Resistance-Distance NeDO Gram Embeddability, Faddeev-LeVerrier Resolvent, & Exact `exp((d-1) S_d)` Law
- Compute the exact Moore-Penrose pseudoinverse `L^+` over `Fraction` via `(L + (1/n) J)^(-1) - (1/n) J` (`J` = all-ones matrix):
  1. Verify `L L^+ L = L`, `L^+ L L^+ = L^+`, `L^+ 1 = 0`, and `R_eff(i, j) = L^+_ii + L^+_jj - 2 L^+_ij` for ALL pairs `(i, j)`!
  2. **Resistance-to-NeDO Gram Bridge**: For EVERY unordered triple `(i, j, k)` in each network, verify:
     - Strict resistance triangle inequality `R_ik <= R_ij + R_jk`,
     - Exact `3x3` principal Gram minor `det(G_{ijk}) >= 0` (where `G = L^+` is the Euclidean embedding Gram matrix of the resistance metric, and verify the centered Cayley-Menger / Schoenberg Gram minor `det([[R_ij, (R_ij+R_ik-R_jk)/2], [(R_ij+R_ik-R_jk)/2, R_ik]]) >= 0`!).
  3. **Faddeev-LeVerrier Tikhonov-Schur Resolvent Identity**: On weighted Laplacians `S = L` (`n = 4, 5, 6`), compute exact Faddeev-LeVerrier adjugate matrices `B_0(S), ..., B_{n-1}(S)` and characteristic polynomial `p(lam) = det(I + lam * S)` over `Fraction`. Verify for multiple exact rational `lam > 0` and probe vectors `u` that:
     `det(I + lam * S) * (u^T (I + lam * S)^(-1) u) = sum_{m=0}^{n-1} lam^m * (u^T B_m(S) u)` IDENTICALLY!
  4. **Exact Rational Capacity Kernel `K_d = exp((d-1) S_d) = d^d / (4 * (d-1)^(d-1))`**:
     Verify exact rational values for `d = 2..12` (`K_2 = 1`, `K_3 = 27/16`, `K_4 = 64/27`, `K_5 = 3125/1024`, ...), strict monotonicity `K_{d+1} > K_d`, and exact algebraic lower/upper sandwich `d / 2 < K_d < (3/4) * d` for `d >= 3` (check exact sharp rational inequalities!).

#### Pillar 4 — Adversarial Negative Controls (Signed Conductance, Disconnected Rank Drop, Non-Euclidean Metric)
- Confirm ALL negative controls FAIL their respective positivity/metric/exactness predicates:
  1. Signed negative conductance edge (`c_e < 0` on Wheatstone bridge): triggers negative/indefinite Schur complement or negative effective resistance (breaks Thomson positivity & Rayleigh monotonicity).
  2. Disconnected graph (`K_2 + K_2`): `L` has nullity 2 (`rank = n - 2`), breaking connected pseudoinverse resistance uniqueness.
  3. Non-Euclidean distance triple violating Cayley-Menger / `NeDO` Gram positivity (`det < 0`) despite satisfying the triangle inequality? Wait — check 4-point non-Euclidean metric (star `K_{1,3}` with unit graph shortest-path distances vs resistance distances: shortest-path metric on `K_{1,3}` is NOT Euclidean-embeddable — verify its `4x4` Cayley-Menger determinant has the WRONG sign, whereas the `K_{1,3}` effective-resistance metric IS strictly Euclidean-embeddable with exact `L^+` Gram PSD!!).

### Deliverables
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/c2_thomson_schur_nedo/verify_c2_thomson_schur_nedo.py`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/c2_thomson_schur_nedo/C2_THOMSON_SCHUR_NEDO_CERT.json`
3. Run 3x parity check: `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` — confirm `failures=0` and bit-identical SHA-256 of the JSON across all 3 runs!
4. Write a concise receipt (`<=20` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/c2_thomson_schur_nedo_receipt.txt` with `CHECKS_3X`, `CERT_SHA256`, `NETWORKS_VERIFIED`, `FOSTER_EXACT`, `SHERMAN_MORRISON_EXACT`, `K13_SHORTEST_PATH_VS_RESISTANCE_CONTRAST`, and `NEG_CONTROLS`.
