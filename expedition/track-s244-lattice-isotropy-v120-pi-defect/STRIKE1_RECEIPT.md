# LatticeIsotropy Verification Receipt: $V_{120}$ / $V_{720}$ $\pi$-Defect, All-$n$ 4-Design Elastic Zener Isotropy & $H_4$ Covering

*(Here "$\pi$-defect" denotes a spherical packing or covering half-angle $\theta$ satisfying $\theta/\pi \notin \mathbb{Q}$.)*

## 1. Executive Verdict

- **Library:** `LatticeIsotropy` (`lakefile.toml` / `lake-manifest.json`: `"packages": []`, pure `Init` only, zero Mathlib).
- **Lean Toolchain:** `leanprover/lean4:v4.36.0`.
- **Lean Build Status:** `lake build` **PASS** (`RC=0`, `14` jobs, **0** errors, **0** warnings).
- **Live Axiom Audit (`lake env lean VerifyAxioms.lean`):** **237 / 237** exported public declarations audited 1-to-1 strictly within `{propext, Quot.sound}`:
  - `69` theorems depend on **no axioms (`[]`)**
  - `29` theorems depend only on **`[propext]`**
  - `1` theorem depends only on **`[Quot.sound]`**
  - `138` theorems depend only on **`[propext, Quot.sound]`**
  - **0** `Classical.choice`, **0** `sorryAx`, **0** `Lean.ofReduceBool`, **0** `Lean.trustCompiler`, **0** custom axioms.
- **Forbidden Token & Declaration Coverage Audit:** Checked by comment-aware Lean scanner in [`verify_strike1.py`](verify_strike1.py) — **0** `sorry`, **0** `admit`, **0** `axiom`, **0** `native_decide`, **0** `set_option`, **0** `implemented_by`, **0** `unsafe`, **0** `ofReduceBool`, **0** `trustCompiler`, **0** `Lean.ofReduceBool`, **0** `Lean.trustCompiler`, **0** Mathlib/external imports, and every non-`private` `theorem`/`lemma` (including `protected`) is checked 1-to-1 against `VerifyAxioms.lean`.
- **Independent Exact Verifier & Boundary Test Suite:**
  - `verify_strike1.py`: **PASS** (exit `0` on live Lean + Parts A/B/C + 10/10 negative controls; deterministic byte-identical output across `python3 -I -B --static-lean`, `python3 -I -O -B --static-lean`, and `python3 -I -B -W error --static-lean`), with AST self-audit (**0** float literals or float modules, **0** true-division `/` (`ast.Div`) operators, **0** bare `assert`s).
  - `test_strike1_r5.py`: **PASS** across all three `-I` parity invocations (`-I -B`, `-I -O -B`, `-I -B -W error`), exercising boundary inputs and over 50 error-code refusal guards (including dynamic `CERT_M3_NEGATIVE` and `Lean.ofReduceBool`) in `verify_strike1.py`.

---

## 2. Core Mathematical Results (Within Stated Scope Bridges)

### First-Principles Distinction: Packing Half-Angle ($\theta_{\mathrm{pack}} = \pi/10$) vs. Separation ($\alpha_{\mathrm{nn}} = \pi/5$)
For the 120-vertex 600-cell $V_{120} \subset S^3$ (cleared as $2V_{120} \subset \mathbb{Z}[\phi]^4$ with uniform squared norm $4$):
- Nearest-neighbor inner product is $\max_{u \neq v}\langle u, v\rangle = 2\phi$, giving nearest-neighbor angular separation $\alpha_{\mathrm{nn}} = \arccos(\phi/2) = \pi/5 = 36^\circ$, where $T_5(\phi/2) = -1$ ($C_5(\phi) = -2$) and $T_{10}(\phi/2) = +1$ ($C_{10}(\phi) = +2$).
- Sphere-packing half-angle is $\theta_{\mathrm{pack}} = \alpha_{\mathrm{nn}}/2 = \pi/10 = 18^\circ$, with $\cos^2\theta_{\mathrm{pack}} = \frac{1+\phi/2}{2} = \frac{2+\phi}{4}$. Setting $u = 2\cos(\pi/10)$ gives $u^2 = 2+\phi$ and the monic quartic $u^4 - 5u^2 + 5 = 0$, under which $T_5(\cos\frac{\pi}{10}) = 0$ and $T_{10}(\cos\frac{\pi}{10}) = -1$. Both sets of algebraic identities are proved side-by-side in `v120_packing_chebyshev_exact`.

### Part A — $V_{120}$ Packing vs. Covering Algebraic $\pi$-Defect Obstruction & $V_{600}$ Duality (`LatticeIsotropy/V120Geometry.lean`, `LatticeIsotropy/ChebyshevObstruction.lean`)
1. **Exact 600-Cell Construction & $2I$ Orthogonal Transitivity:** Duplicate-free construction of all 120 vertices of $2V_{120}$ (`v120_card_120`, `v120_nodup`, `v120_unit_norm_cleared`), quaternion dot-product isometry (`qMul_dot_isometry`), full binary icosahedral group $2I$ transitivity (`v120_2I_transitive`), universal nearest-neighbor bound $\langle u, v\rangle \le 2\phi$ (`v120_nearest_neighbor_bound`), and uniform kissing degree $12$ (`v120_kissing_degree_12`).
2. **Tetrahedral Cell & Covering Angle (Lower Bound in Code + Classical 600-Cell Tiling):** For the regular tetrahedral cell `(tetV1, tetV2, tetV3, tetV4)` (`tet_vertices_in_v120`, `tet_pairwise_nearest_neighbors`), $\cos^2\theta = \frac{2+3\phi}{8}$ (`v120_tetrahedron_covering_cosSq_exact`) is globally Voronoi-optimal over all 120 vertices with exact 4-way tie (`v120_circumcenter_global_optimality`), certifying a lower bound on $\theta_{\mathrm{cov}}(V_{120})$ strictly separated from packing (`v120_covering_gap_and_minpoly_exact`). In `verify_strike1.py`, all **600 tetrahedral $K_4$-cliques** of $V_{120}$ and all **120 dodecahedral cells** (5-cycle pentagonal face count $= 120$) of $V_{600}$ are constructed and checked; concluding that those 600 tetrahedral cones exhaustively tile $S^3$ (and hence $\cos^2\theta_{\mathrm{cov}}(V_{120}) = \frac{2+3\phi}{8}$) rests on classical 600-cell polytope geometry (Coxeter).
3. **Double-Angle Non-Integrality Obstruction:** $y_{\mathrm{cov}} = 2\cos(2\theta_{\mathrm{cov}}(V_{120})) = \frac{3\phi - 2}{2}$ satisfies the annihilating quadratic $4y^2 + 2y - 11 = 0$. Proved in pure `Init` via both $\mathbb{Z}[\phi]/(2) \cong \mathbb{F}_4$ non-integrality (`zphi_half_non_even_no_monic_root`, `v120_covering_chebyshev_obstruction`) and Gauss-Lemma content for primitive non-monic quadratics (`gauss_prime_content`, `non_monic_primitive_quad_no_monic_multiple`, `v120_quad_4_2_neg11_non_integral`), which implies $\theta_{\mathrm{cov}}(V_{120})/\pi \notin \mathbb{Q}$ via Niven's criterion.
4. **Algebraic $\pi/6$ Duality with $V_{600}$:** The nearest-neighbor half-angle of $V_{600}$ satisfies $y_{600} = 2\cos(2\theta_{\mathrm{pack}}(V_{600})) = \frac{3\phi - 1}{2}$, annihilating quadratic $4y^2 - 2y - 11 = 0$ (`v600_quad_4_neg2_neg11_non_integral`, `v600_packing_chebyshev_obstruction`), and exact algebraic cosine identities matching $\theta_{\mathrm{cov}}(V_{120}) + \theta_{\mathrm{pack}}(V_{600}) = \pi/6$ (`v120_v600_complementary_pi_over_6_duality`).

### Part B — All-$n$ Fourth-Moment Balance & Zener Isotropy (`LatticeIsotropy/FourDesignIsotropy.lean`)
1. **Universal All-$n$ Moment Balance & Quartic Decomposition:** For any tuple satisfying the scalar fourth-moment balance relation `HyperoctahedralShell4 n S_card R2 alpha beta` ($n \ge 1$ and $n\alpha + n(n-1)\beta = |S| R^4$), $\alpha = 3\beta \iff$ the 4th-moment design proportions (`zener_isotropy_iff_four_design`) and the cleared-denominator Zener balance $2\beta = \alpha - \beta \iff \alpha = 3\beta$ (`cauchy_born_zener_eq_one_iff`, matching $A = \frac{2\beta}{\alpha - \beta} = 1$ whenever $\beta > 0$). For all $n$ and $u \in \mathbb{Z}^n$, $Q_{\alpha,\beta}(u) = 3\beta\|u\|^4 + (\alpha - 3\beta)\sum_i u_i^4$ (`elastic_quartic_decomposition`, `elastic_quartic_isotropic_of_four_design`, `elastic_quartic_anisotropic_witness`), verified also on explicit finite shell lists (`shell_quartic_sum_eq_elasticQuartic`, `d4_quartic_isotropic`, `d3_quartic_anisotropic`). Lower-degree spherical design moments (degrees 1–3) rest on signed hyperoctahedral symmetry of the finite shells.
2. **All-$n$ $D_n$ Family ($n \ge 3$):** Closed-form pair-sum formulas `dnRootCount`, `dnAlpha`, `dnBeta` (`dn_root_count_exact`, `dn_odd_moment_zero`, `dn_alpha_exact`, `dn_beta_exact`) give $A(D_n) = \frac{2}{n-2} = 1 \iff n = 4$ (`dn_all_n_zener_and_uniqueness_d4`), verified against explicit coordinate lists in Lean for $n=3,4$ (`d3_shell_moments`, `d4_shell_moments`) and in Python for $n=3..10$.
3. **Explicit Shell Instantiations:**
   - **$2V_{120}$ ($n = 4$, 120 vertices, $R^2 = 4$):** $\alpha = 240, \beta = 80$, $\alpha = 3\beta$ (`v120_four_design_zener_isotropic`).
   - **$2E_8$ ($n = 8$, 240 vertices $= 112 + 128$, $R^2 = 8$):** $\alpha = 576, \beta = 192$, $\alpha = 3\beta$ (`e8_240_four_design_zener_isotropic`, plus `e8_spinor_odd_moment_zero` on the spinor orbit and full-shell Python verification).
   - **Extended Binary Golay Code $G_{24} \to$ Conway–Sloane Shell $\sqrt{8}\Lambda_{24}(4)$ ($n = 24$, 196,560 minimal vectors, $R^2 = 32$):** Lean proves Paley $[I_{12} \mid B]$ self-duality (`golay_self_dual`), weight enumerator $(1, 759, 2576, 759, 1, 0)$ (`golay_full_spectrum_and_design_reps`), shift-11 symmetry (`golayRow_shift11`, `golayTreeSum_shift11`), 1-design regularity $\lambda_1(i) = 253$ (`golay_octads_1_design_all_24`), and 2-design regularity $\lambda_2(i,j) = 77$ (`golay_octads_2_design_all_pairs`), evaluating the classical Conway–Sloane 3-shape formulas to $196{,}560$ and $\alpha = 967{,}680 = 3 \cdot 322{,}560 = 3\beta$ (`leech24_four_design_zener_isotropic_from_golay`, `partB_all_n_four_design_zener_isotropy`). Independently, `verify_strike1.py` constructs all 196,560 minimal vectors from those classical shapes and verifies norm $32$, $\sum v_i \equiv 4m \pmod 8$, $\alpha/\beta$, and vanishing of all odd 4th-moment monomials (`1059` unsigned coordinate classes, `17250` distinct odd monomials computed directly).

### Part C — Exact $V_{720}$ $H_4$ Chamber Covering Certificate & Algebraic $\pi$-Defect (`LatticeIsotropy/V720Covering.lean`)
1. **$H_4$ System, $V_{120}/V_{600}$ Invariance, and Chamber Voronoi Optimality:** Exact $H_4$ simple roots and Cartan inner products (`h4_simple_roots_coxeter_cartan_exact`), dual fundamental chamber rays (`h4_rays_dual_to_simple_roots`), reflection invariance and involutivity on $V_{120}$ (`h4_reflections_involution_on_v120`, `h4_reflections_preserve_v120`, `h4_reflections_involutive_on_v120`), duplicate-free 600-vertex $V_{600}$ (`v600_orbit_sizes_and_card_600`, `v600_unit_norm_cleared`, `v600_nodup`), and Voronoi optimality of $h4Ray0 \in 2V_{120}$ and $h4Ray3 \in V_{600}$ (`v120_voronoi_optimal_on_h4_chamber`, `v600_voronoi_optimal_on_h4_chamber`, `h4Ray3_in_v600`).
2. **Bilinear Covering Certificate & Tightness at $W_1$:** Lifting into `Vec4S2` (`rays_link_h4Rays`, `v720_lifted_centers_and_norms`, `v720_voronoi_optimal_on_rays`, `v720_voronoi_optimal_on_chamber`, `lift_le_scaled`), entrywise-nonnegative $4\times 4$ matrix $M^{(0)}$ on $\Delta_0$ and $6\times 6$ matrix $M^{(3)}$ on $\Delta_3$ (`certMatrix_D0_nonneg_and_tight`, `certMatrix_D3_nonneg_and_tight`) establish the $\mathbb{Z}[\phi, \sqrt{2}]_{\ge 0}$ chamber covering bound (`v720_global_covering_bound_exact`, extending to $\mathbb{R}_{\ge 0}$ by entrywise nonnegativity and to $S^3$ via classical $H_4$ Coxeter tiling and Python $V_{600}$ invariance):
   $$\cos^2\theta_{\mathrm{cov}}(V_{720}) = \frac{96 + 121\phi + (57 + 86\phi)\sqrt{2}}{604}, \qquad \theta_{\mathrm{cov}}(V_{720}) \in (13.8922784356^\circ, 13.8922784357^\circ),$$
   strictly attained at $W_1$ with no closer vertex across $V_{120} \cup V_{600}$ (`bisW1_v720_nearest_and_tight`).
3. **Mod-151 Algebraic $\pi$-Defect Obstruction:** Double-angle $y_{720} = 2\cos(2\theta_{\mathrm{cov}}(V_{720}))$ satisfies the annihilating quartic $151t^4 + 582t^3 + 89t^2 - 1822t - 1759 = 0$ (`v720_cov_double_minpoly_exact`). Under $\psi_{151} : \mathbb{Z}[\phi, \sqrt{2}] \to \mathbb{Z}/151\mathbb{Z}$ ($\phi \mapsto 28, \sqrt{2} \mapsto 105$), the numerator maps to $22$ (`v720_psi151_witness`), a unit mod $151$ ($22 \cdot 103 \equiv 1 \pmod{151}$), obstructing every monic integer polynomial (`v720_covering_no_monic_root`, `v720_covering_chebyshev_obstruction`, `partC_v720_global_covering_tight_and_pi_defect`; $\theta_{\mathrm{cov}}(V_{720})/\pi \notin \mathbb{Q}$ follows via Niven's criterion).

---

## 3. Honest Scope Boundaries

1. **Algebraic-to-Transcendental Bridge ($\theta/\pi \notin \mathbb{Q}$):** Without $\mathbb{R}$ or real `cos`/`arccos` in pure `Init`, Lean proves the exact algebraic Chebyshev obstruction $C_q(2\cos(2\theta)) \neq s$ for all $q \ge 1, s \in \mathbb{Z}$; bridging to $\theta/\pi \notin \mathbb{Q}$ uses Niven's criterion ($\theta/\pi \in \mathbb{Q} \implies 2\cos(\theta)$ is an algebraic integer). Similarly, `v120_v600_complementary_pi_over_6_duality` proves the exact squared/product algebraic cosine identities matching $\theta_{\mathrm{cov}}(V_{120}) + \theta_{\mathrm{pack}}(V_{600}) = \pi/6$, and theorems named `..._minpoly_exact` verify annihilating polynomials without formalizing $\mathbb{Q}$-irreducibility.
2. **$V_{120}$ Covering Upper Bound & Tiling:** `v120_circumcenter_global_optimality` certifies a single regular tetrahedral circumcenter over all 120 vertices in Lean (establishing a certified lower bound on $\theta_{\mathrm{cov}}(V_{120})$); `verify_strike1.py` constructs and checks all 600 regular tetrahedral $K_4$-cliques of $V_{120}$ and all 120 dodecahedral cells of $V_{600}$, while exhaustive spherical/polytope tiling of $S^3$ by those 600 cells relies on classical 600-cell geometry (Coxeter 1948).
3. **4-Design & Cauchy–Born Zener Predicate Scope:** `HyperoctahedralShell4` records only the scalar fourth-moment balance equation ($n \ge 1$), and `cauchy_born_zener_eq_one_iff` proves the cleared-denominator condition $2\beta = \alpha - \beta \iff \alpha = 3\beta$ (matching $A = 2\beta/(\alpha-\beta) = 1$ for nonzero shells $\beta > 0$, excluding $0/0$). Finite-shell quartic directional isotropy (`shell_quartic_sum`) and odd 4th-moment vanishing are verified on the constructed finite shells, while 1st/2nd/3rd-degree isotropic design moments rely on signed hyperoctahedral symmetry.
4. **$V_{720}$ Global Covering on $S^3$:** Lean proves the covering bound over all $\mathbb{Z}[\phi,\sqrt{2}]_{\ge 0}$-cone combinations in the fundamental $H_4$ chamber $\Delta$ and proves $W_1$ nearestness in `Vec4S2` (`bisW1_v720_nearest_and_tight`). Extending from $\mathbb{Z}[\phi,\sqrt{2}]_{\ge 0}$ to $\mathbb{R}_{\ge 0}$ follows from entrywise nonnegativity of $M^{(0)}, M^{(3)}$, while fundamental-chamber coverage of $S^3$ relies on classical $H_4$ Coxeter fundamental-domain theory and $H_4$ reflection invariance of both $V_{120}$ and $V_{600}$ (proved for $V_{120}$ in Lean and checked for both $V_{120}$ and $V_{600}$ in `verify_strike1.py`).
5. **Leech Minimal Shell & Analytic Interval Scope:** Lean evaluates the Conway–Sloane 3-shape formulas using proved $G_{24}$ invariants (no 196,560-vector list or odd-moment statement inside Lean); `verify_strike1.py` constructs all 196,560 vectors of those Conway–Sloane shapes (relying on classical *SPLAG* completeness wrt $\Lambda_{24}(4)$). No float literals or float modules appear anywhere in `verify_strike1.py`: its AST self-audit guards the static script source, Lean and Python constants are independently encoded, and `verify_angle_enclosure` combines rational `Fraction` interval evaluations with classical Machin/Taylor series convergence justifications.

---

## 4. Prior-Art Attribution

All formalizations and exact-arithmetic verifiers in this repository are clean-room pure-`Init` Lean `4.36.0` proofs and stdlib Python checks built upon classical mathematical results (`Coxeter 1948`, `Zener 1948`, `Lehmer 1933`, `Niven 1956`, `Conway–Jones 1976`, `Delsarte–Goethals–Seidel 1977`, `Venkov 1984/2001`, `Bannai–Bannai 2009`, `Conway–Sloane *SPLAG*`), as detailed in [`ATTRIBUTION.md`](ATTRIBUTION.md).

---

## 5. Verification Matrix & Artifact Integrity

### 5.1 Modules (`LatticeIsotropy`)

| File | Lines | Scope |
|---|---:|---|
| `LatticeIsotropy.lean` | 6 | Root module re-export |
| `LatticeIsotropy/ZPhi.lean` | 1,626 | Ordered rings `ZPhi`, `ZPhiSqrt2`, 4D vectors `Vec4ZPhi`, `Vec4S2` |
| `LatticeIsotropy/ChebyshevObstruction.lean` | 1,043 | Monic Chebyshev `chebC`, Gauss-Lemma content, $\mathbb{F}_4$ & mod-151 obstructions |
| `LatticeIsotropy/V120Geometry.lean` | 797 | $2V_{120}$, $2I$ transitivity, $\theta_{\mathrm{pack}}=\pi/10$ vs $\pi/5$, $\theta_{\mathrm{cov}}(V_{120})$, $\pi/6$ duality |
| `LatticeIsotropy/FourDesignIsotropy.lean` | 1,894 | Fourth-moment balance & Zener isotropy, all-$n$ $D_n$, $2V_{120}$, $2E_8$, $G_{24} \to \Lambda_{24}$ |
| `LatticeIsotropy/V720Covering.lean` | 843 | $H_4$ roots/rays, $V_{120}/V_{600}$, $M^{(0)}/M^{(3)}$ chamber certificates, $W_1$, mod-151 defect |
| `VerifyAxioms.lean` | 246 | Live `#print axioms` audit over all 237 exported public declarations |

### 5.2 Python Verifier & Test Suite (`3x -I` Parity + Negative Controls)

| Command | Result |
|---|---|
| `python3 -I -B verify_strike1.py` | **PASS** (live Lean audit + Parts A/B/C + 10/10 negative controls) |
| `python3 -I -B verify_strike1.py --static-lean`, `-I -O -B --static-lean`, `-I -B -W error --static-lean` | **PASS** (byte-identical deterministic output across all 3 isolation/optimization modes) |
| `python3 -I -B test_strike1_r5.py`, `-I -O -B`, `-I -B -W error` | **PASS** (byte-identical deterministic output across all 3 modes) |

**10 Production-Routed Negative Controls in `verify_strike1.py`:** `D8 anisotropic` (`ZENER_ANISOTROPIC`), `D3 anisotropic` (`ZENER_ANISOTROPIC`), `monic packing polynomial` (`QUAD_MONIC_NO_OBSTRUCTION`), `exterior chamber point` (`CONE_POINT_OUTSIDE_CHAMBER`), `over-tight V720 threshold` (`CERT_M0_NEGATIVE`), `corrupted Golay row` (`GOLAY_NOT_SELF_ORTHOGONAL`), `non-Golay Leech shell` (`LEECH_PREDICTED_TOTAL` at shape-total check; vector-level `LEECH_SUM_PARITY`/`LEECH_ALPHA_NONUNIFORM`/`LEECH_BETA_NONUNIFORM` are covered in `test_strike1_r5.py`), `non-unit mod 151` (`MOD151_NOT_UNIT`), `shifted angle enclosure` (`ANGLE_ENCLOSURE_LOWER`), `float literal in verifier` (`SELF_FLOAT_LITERAL`).

### 5.3 SHA-256 Checksums (All 15 Source & Documentation Files Excluding This Receipt)

| File | SHA-256 |
|---|---|
| `lean-toolchain` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `lakefile.toml` | `79b7b647d1bc4d5d82526ccec1d3b2d628b9ff903580cc26b48d982411f6ccd2` |
| `lake-manifest.json` | `4dca31459f9bff4a9f16412d0a1c68624306595668a6ff27ab810e71bfa36983` |
| `LatticeIsotropy.lean` | `586bf39cbf2ba4f21e41d58205bfd887f73b3340362ee6f9066befcf5cc2715f` |
| `LatticeIsotropy/ChebyshevObstruction.lean` | `6a61016f0226d46778ead479beb87e8867dc32f80283d3eb522a117ff4f29ab9` |
| `LatticeIsotropy/FourDesignIsotropy.lean` | `4e48e274869afb8b6e235b9f1b4648b19d749dc7591334e38700c149a664f792` |
| `LatticeIsotropy/V120Geometry.lean` | `28d81f8e6cfd7d79129da050390447ff7cd3460ed3688a839c2a719cf8ee6642` |
| `LatticeIsotropy/V720Covering.lean` | `05207b2a430b68f655d20cb9791c63d7480e4b50e6c422771bf25a16cb4d13b1` |
| `LatticeIsotropy/ZPhi.lean` | `b04f790d79111897d3dcf466cb4ddbfbba5997dc16f3befcb4da5a41d0a85c7b` |
| `VerifyAxioms.lean` | `52b77e54ab1b346ccb6b753e99e1a1195abf7bcfde2db2faea13e79ef84ca333` |
| `verify_strike1.py` | `8798c11b838124b99fd4d36bb9ec2954545977fb8962ec4fd2d7d5d0d7a7d5b9` |
| `test_strike1_r5.py` | `ee0f0bee40f99d56913980f6a43b22db5292cd4796162e7d3fb36f2719185700` |
| `LICENSE` | `b92d58f45d310566a03fb0d3a8fcd020725e23de8bd5d7604d3f4606007c2f0b` |
| `README.md` | `033ddf019927a229522877809ebc4d7f528fe9dfe4895a2c4ad22e4e936411a` |
| `ATTRIBUTION.md` | `94d86b8f1b7b4e80e130a03ec242abb23b50d8bb55bd94383a2b6f0b7d450ebe` |
