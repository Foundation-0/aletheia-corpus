# LatticeIsotropy: $V_{120}$ / $V_{720}$ $\pi$-Defect, $H_4$ Covering & 4-Design Elastic Zener Isotropy

Pure-`Init` Lean `4.36.0` formalization (zero Mathlib, zero external Lean packages, `"packages": []` in `lake-manifest.json`) paired with a zero-float exact-arithmetic Python verifier and dedicated boundary/negative-control test suite.

## Overview of Modules

| Module | Scope |
| :--- | :--- |
| [`LatticeIsotropy/ZPhi.lean`](LatticeIsotropy/ZPhi.lean) | Constructive ordered integral domains $\mathbb{Z}[\phi]$ (`ZPhi`) and $\mathbb{Z}[\phi, \sqrt{2}]$ (`ZPhiSqrt2`) plus 4D vector spaces `Vec4ZPhi` and `Vec4S2`. |
| [`LatticeIsotropy/ChebyshevObstruction.lean`](LatticeIsotropy/ChebyshevObstruction.lean) | Monic Chebyshev polynomials $C_n$, Gauss-Lemma content obstruction for primitive non-monic quadratics, $\mathbb{Z}[\phi]/(2) \cong \mathbb{F}_4$ unit obstruction, and the $\mathbb{Z}/151\mathbb{Z}$ ring homomorphism $\psi_{151}$ obstructing $V_{720}$ covering rationality. |
| [`LatticeIsotropy/V120Geometry.lean`](LatticeIsotropy/V120Geometry.lean) | Exact 120-vertex $2V_{120} \subset \mathbb{Z}[\phi]^4$ construction (`Nodup`), binary icosahedral group $2I$ orthogonal transitivity, kissing degree $12$, separation of $\alpha_{\mathrm{nn}} = \pi/5$ ($T_5(\phi/2) = -1$) from $\theta_{\mathrm{pack}} = \pi/10$ ($T_5(\cos \frac{\pi}{10}) = 0$), tetrahedral cell covering cosine $\cos^2\theta_{\mathrm{cov}} = (2 + 3\phi)/8$, Voronoi optimality at one circumcenter over all 120 vertices, and algebraic $\pi/6$ duality with $V_{600}$. |
| [`LatticeIsotropy/FourDesignIsotropy.lean`](LatticeIsotropy/FourDesignIsotropy.lean) | All-$n$ fourth-moment balance and cleared-denominator Zener isotropy (`2*beta = alpha - beta <-> alpha = 3*beta`), explicit finite-shell quartic sum identity, all-$n$ $D_n$ ($n \ge 3$) classification ($A(D_n) = 2/(n-2) = 1 \iff n = 4$), $2V_{120}$ ($A=1$), $2E_8$ ($A=1$), and the 4,096-word Golay code $G_{24}$ ($\lambda_1 = 253, \lambda_2 = 77$) $\to$ Conway–Sloane $\sqrt{8}\Lambda_{24}$ shell parameters. |
| [`LatticeIsotropy/V720Covering.lean`](LatticeIsotropy/V720Covering.lean) | Exact $H_4$ simple roots, reflection preservation & involutivity on $V_{120}$, duplicate-free 600-vertex $V_{600}$, Voronoi optimality on the fundamental chamber $\Delta$, algebraic lifting to `Vec4S2`, positive-entry certificate matrices $M^{(0)}$ ($4\times 4$) and $M^{(3)}$ ($6\times 6$), tight bisector witness $W_1$, and mod-151 $\pi$-defect of $\theta_{\mathrm{cov}}(V_{720})$. |
| [`VerifyAxioms.lean`](VerifyAxioms.lean) | Live `#print axioms` audit across all 237 exported public theorems (strictly `<= [propext, Quot.sound]`). |

## Honest Scope Boundaries

- **Algebraic-to-Transcendental Bridge ($\theta/\pi \notin \mathbb{Q}$, "`pi`-defect"):** Pure-`Init` Lean proves $C_q(2\cos(2\theta)) \neq s$ for all $q \ge 1$ and $s \in \mathbb{Z}$; bridging to $\theta/\pi \notin \mathbb{Q}$ rests on Niven's criterion ($\theta/\pi \in \mathbb{Q} \implies 2\cos(\theta)$ is an algebraic integer). Similarly, `v120_v600_complementary_pi_over_6_duality` formalizes the exact algebraic cosine identities matching $\theta_{\mathrm{cov}}(V_{120}) + \theta_{\mathrm{pack}}(V_{600}) = \pi/6$, while real `cos`/`arccos` reasoning lies outside pure `Init`.
- **$V_{120}$ Covering Upper Bound & Tiling:** Lean evaluates a single regular tetrahedral circumcenter over all 120 vertices (providing a certified lower bound on $\theta_{\mathrm{cov}}(V_{120})$ and Voronoi optimality of that circumcenter). [`verify_strike1.py`](verify_strike1.py) verifies all 600 regular tetrahedral $K_4$-cliques of $V_{120}$ and all 120 dodecahedral cells of $V_{600}$ directly; concluding that those 600 tetrahedral cones exhaustively tile $S^3$ (and hence establish the matching upper bound $\cos^2\theta_{\mathrm{cov}}(V_{120}) = (2+3\phi)/8$) rests on classical 600-cell polytope geometry (Coxeter).
- **4-Design & Cauchy–Born Zener Predicate Scope:** `HyperoctahedralShell4` records the scalar fourth-moment balance relation ($n \ge 1$), and `cauchy_born_zener_eq_one_iff` proves the cleared-denominator condition $2\beta = \alpha - \beta \iff \alpha = 3\beta$ (matching $A = 2\beta/(\alpha-\beta) = 1$ for nonzero shells $\beta > 0$, excluding the degenerate $0/0$ case). Finite-shell quartic directional isotropy (`shell_quartic_sum`), $\alpha = 3\beta$, and vanishing odd 4th moments are verified on the constructed shells (with `dnMoment4` checked against explicit vector lists for $D_3, D_4$ in Lean and $D_3..D_{10}$ in Python; degree-1/2/3 isotropic moments rest on signed hyperoctahedral symmetry).
- **$V_{720}$ Global Covering on $S^3$:** Lean proves the covering bound across all $\mathbb{Z}[\phi, \sqrt{2}]_{\ge 0}$-cone combinations in the fundamental chamber $\Delta$ and proves that $W_1$ has no nearer vertex of $V_{120} \cup V_{600}$ across the lifted coordinates (`bisW1_v720_nearest_and_tight`). Extending from $\mathbb{Z}[\phi, \sqrt{2}]_{\ge 0}$ to $\mathbb{R}_{\ge 0}$ follows from entrywise nonnegativity of $M^{(0)}, M^{(3)}$, while $H_4$-chamber tiling of $S^3$ rests on classical Coxeter fundamental-domain geometry and $H_4$ reflection invariance of both $V_{120}$ and $V_{600}$ (checked for $V_{120}$ in Lean and for both $V_{120}$ and $V_{600}$ in Python).
- **Leech Minimal Shell $\Lambda_{24}(4)$:** Lean proves the 1-design ($\lambda_1 = 253$) and 2-design ($\lambda_2 = 77$) regularities of $G_{24}$ and evaluates the Conway–Sloane 3-shape formulas to $\alpha = 967{,}680 = 3\beta$ (relying on the classical *SPLAG* shape characterization rather than proving completeness from an abstract unimodular lattice definition); [`verify_strike1.py`](verify_strike1.py) explicitly builds all 196,560 constructed minimal vectors and checks $\|\cdot\|^2 = 32$, $\sum v_i \equiv 4m \pmod 8$, Golay residues, $\alpha/\beta$, and sign-flip odd-moment vanishing. Analytic Machin/Taylor convergence bounds for the rational enclosure of $\theta_{\mathrm{cov}}(V_{720})$ rest on classical series analysis paired with float-free `Fraction` interval bounds.

## Reproduction

```bash
# 1. Build all pure-Init Lean 4.36.0 modules (0 errors, 0 warnings)
lake build

# 2. Run live axiom audit across all 237 exported public theorems
#    Permitted axioms ONLY: [], [propext], [Quot.sound], [propext, Quot.sound]
lake env lean VerifyAxioms.lean

# 3. Run exact-arithmetic verifier in 3x isolated mode
python3 -I -B verify_strike1.py
python3 -I -O -B verify_strike1.py
python3 -I -B -W error verify_strike1.py

# 4. Run full boundary & negative-control test suite
python3 -I -B test_strike1_r5.py
python3 -I -O -B test_strike1_r5.py
python3 -I -B -W error test_strike1_r5.py
```

## License and Attribution

- Licensed under the [MIT License](LICENSE).
- Classical mathematical sources are recorded in [ATTRIBUTION.md](ATTRIBUTION.md).
- Complete verification results and SHA-256 digests are recorded in [STRIKE1_RECEIPT.md](STRIKE1_RECEIPT.md).
