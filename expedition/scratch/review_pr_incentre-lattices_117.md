Every serialized tensor, acoustic positivity table, and equal-area root bracket in `results/bulk-shear/` checks out against independent exact calculation, and the full theorem at `results/bulk-shear/PROOF.md:178–195` is intact; the summary at `results/bulk-shear/README.md:27` is what breaks, because it drops the bulk-equality hypothesis from the optimality claim.

### What verifies cleanly

- **Checksums and static hygiene:** all 20 entries in `results/bulk-shear/SHA256SUMS` match, and the six Python files (`primal.py`, `dual.py`, `bulk_shear_check.py`, `equal_area.py`, `acoustic.py`, `replay_sources.py`) contain zero bare `assert` statements.
- **Exact tensors (144/144 entries):** independent rational elimination reproduces all 36 entries of the normalized engineering stiffness matrix $C_{\mathrm{eng}}/(E\rho)$—together with material budget and internal corrector stationarity—for all four cells in `results/bulk-shear/cells.json` (the nine-bar FCC split, `BCCxyz`, the FCC cell with two tetrahedral stars, and the octet reference).
- **Acoustic positivity and equal-area signs:** sparse-polynomial reduction in $\mathbb{Z}[\sqrt{D}]$ matches the positive coefficient counts `(24, 115, 321)` at $D=2$ and `(24, 206, 1706)` at $D=3$ with zero negative coefficients (`ACOUSTIC.md`, `acoustic.py`), and exact reciprocal-square-root intervals verify both endpoint signs of the equal-area root (`PROOF.md` §6, `equal_area.py`).

### Missing bulk-equality hypothesis at `README.md:27`

`results/bulk-shear/README.md:27` states that among one-split cells with this fixed FCC support, hydrostatic decoupling, and at most a 2-to-1 arm spring ratio, the displayed cell maximises the relaxed tensor in quadratic-form order. That statement is false as written because `results/bulk-shear/PROOF.md:178` also requires **bulk equality**, and dropping bulk equality lets shear stiffness rise at the expense of the bulk modulus.

Keeping the exact same nine-bar support with edge `23` omitted, set

$$\lambda = \frac{(1,1,3,3)}{8}, \qquad P = \left(\frac{3}{4},\frac{1}{2},\frac{1}{2}\right), \qquad k_{\mathrm{arms}} = (1,1,2,2), \qquad k'_{01} = \frac{88}{115}, \qquad k'_{\mathrm{mixed}} = \frac{66}{115},$$

all rescalable to the same nominal material budget $W=3$. Exact elimination gives

$$\frac{C_{\mathrm{eng}}}{E\rho}(1,1,1,0,0,0)^T = \frac{352}{1073}(1,1,1,0,0,0)^T, \qquad \frac{9K}{E\rho} = \frac{1056}{1073} < 1,$$

so hydrostatic decoupling holds while bulk equality fails, and two shear components strictly exceed the displayed cell:

$$\frac{C_{55}}{E\rho} = \frac{C_{66}}{E\rho} = \frac{176}{3219} > \frac{1}{24}, \qquad \frac{C_{44}}{E\rho} = \frac{160}{3219} > \frac{1}{26}.$$

**Required fix:** insert `attaining the affine bulk bound` into `results/bulk-shear/README.md:27`, retaining the fixed material budget and hydrostatic decoupling. The full theorem in `results/bulk-shear/PROOF.md:178–195` already includes that condition and needs no change.

### CI coverage boundary

The green `verify` checks (`make verify` across Python 3.11, 3.12, and 3.13) cover the existing registered targets in `Makefile:19–30`, whereas `results/bulk-shear/` sits outside that registry (`results/bulk-shear/README.md:32`), so CI does not yet run `bulk_shear_check.py`, `dual.py`, `equal_area.py`, or `acoustic.py`. Adding a standalone optional CI target for `results/bulk-shear/` would guard the dossier against regressions without altering the commitment registry.

### Cross-repository mathematical links

- **Missing-edge $K_5 - e$ completion:** the four outer vertices $\{b_0, b_1, b_2, b_3\}$ together with interior pin $P$ and omitted bar $b_2 b_3$ form a $K_5 - e$ graph pinned on triangle $(b_0, b_1, P)$. Its pinned-face Gram matrix $G = \begin{pmatrix} 2 & 1 \\ 1 & 17/18 \end{pmatrix}$ ($\det G = 8/9$) gives orthogonal heights $h_2^2 = h_3^2 = 1/2$ and $\mu = 1$, so orthogonal decomposition yields $(D_{23}-\mu)^2 = 4 h_2^2 h_3^2 \implies (D_{23}-1)^2 = 1$, forcing $D_{23} \in \{0, 2\}$ (periodic independence selects $2$). That is the exact same pinned-face $K_5 - e$ Gram equation that produces $(D_{UP} - 29)^2 = 144 \implies D_{UP} \in \{17, 41\}$ across the two support signs in `Foundation-0/rigid-realizations#23`.
- **Weighted-variance elimination:** the exact energy drop $\mathcal{Q}_{\mathrm{old}} - \min_{u_P}\mathcal{Q}_{\mathrm{new}} = \sum_{i<j} h_{ij}|d_{ij} - \bar d|^2$ (`PROOF.md:97–105`) in the two-interval case with spacings $a, b$ and difference $L = bY_1 - (a+b)Y_2 + aY_3$ simplifies to $L^2/[ab(a+b)]$, matching the discrete shell-concavity defect in `Foundation-0/gravity#33` (where a balanced quadratic interval probe satisfies $\Delta_{13} = 4(a+b)L$).
