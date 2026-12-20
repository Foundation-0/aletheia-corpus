# C_22c: Certified Trefoil Knot Ropelength Upper Bound (<= 32.7429351186)

## Result

We establish a rigorously certified upper bound on the minimum ropelength of a nontrivial knot (unit tube-radius convention):

$$C_{22c} \le L(3_1) \le 32.7429351186.$$

Comparison against prior certified bounds:

- Live record in `constants/22c.md` ([V2026e], K = 116 cubic Bezier): `32.7429351547` (improvement: `3.61e-8`).
- Open PR #1087 (d3lefts): `32.7429351262` (improvement: `7.6e-9`).
- Uncertified 200,640-vertex numerical estimate ([PP2014]): `32.7429345` (within `6.19e-7` using 144x fewer geometric elements).

## Construction

The witness curve `trefoil_k232.txt` (SHA-256 `eb0b26325055066ad4a3249b9c86c98c133965d684ad582d4a2eb4b5ec4090fa`) is an explicit $D_3$-symmetric globally $C^{1,1}$ piecewise-cubic trefoil curve with $K = 232$ cubic Bezier segments per $1/6$ fundamental domain ($6K = 1392$ segments total, 1856 decimal parameters). Starting from exact de Casteljau midpoint subdivision of the $K = 116$ $D_3$-symmetric cubic trefoil, the control points, unit tangents, and positive handle lengths were optimized via scale-invariant smooth LogSumExp minimax L-BFGS over arclength, pointwise curvature, and dense doubly-critical contact ridge pairs.

## Zero-Float Verification

The standalone pure-stdlib Python 3 verifier `verify_c22c.py` (SHA-256 `eea1e561623f2c1fdd84c6f00699b11aaf306bc547d41e480214d55327957904`) uses pure arbitrary-precision integer arithmetic at fixed-point scale $2^{64}$ with exact outward floor/ceil rounding, zero floating-point literals, zero `float()` calls, zero true-division operators, and only `os`, `sys`, `time` imports.

Run:

```bash
python3 -W error verify_c22c.py
```

All four certificates pass in ~3.25 seconds (~4.41 seconds including 6/6 negative controls):

1. **Arclength**: Certified $L(\gamma) \in [32.742935075934, 32.742935075974]$ via exact dyadic midpoint rule with certified $f''$ remainder.
2. **Curvature**: Certified $\kappa(t) \le 1 / r_{\mathrm{cert}}$ everywhere at $r_{\mathrm{cert}} = 0.9999999987$ (`576` boxes, $\max \kappa \le 1.000000001105$) using exact scale-invariant $(2^8 v, 2^{16} a)$ mean-value enclosures.
3. **Global Doubly-Critical Self-Distance**: Certified $\|\gamma(s) - \gamma(t)\| \ge 2 r_{\mathrm{cert}}$ for all doubly-critical pairs (`115,696` boxes) using certified $D_3$ orthogonality and pair symmetry ($g \in \{0, 1, 2, 3, 5\}$, $m_j \ge m_i$ for $g \ne 2$), 3D AABB pre-filtering, short-arc exclusion ($\Delta s < \pi r_{\mathrm{cert}}$), orthogonality mean-value exclusion, and the 2nd-order backward-Taylor doubly-critical lower bound $D(u, v) \ge D(u_c, v_c) - (A_+ r_u^2 + 2 |C|_{\max} r_u r_v + B_+ r_v^2)$.
4. **Trefoil Topology**: Certified regular planar immersion ($\|\gamma'_{2D}\|^2 > 0$, bounded $\kappa_{2D}$), unique transverse over-crossing in $[0.040, 0.080]^2$ on $(0, 117) \times (3, 117)$ via preconditioned Poincare-Miranda, nonzero Jacobian determinant, and $\Delta z \ge 2.040080 > 0$, global XY crossing exclusion (`48` boxes after 2D AABB pre-filter), and Fox 3-coloring nontriviality of the resulting $D_3$ alternating 3-crossing diagram.

## Independent Cross-Check

The same witness file `trefoil_k232.txt` is also independently certified by the zero-float `__int128` C++17 verifier (`verify_int128`, scale $2^{52}$) at $r_{\mathrm{cert}} = 0.9999999986$, yielding $C_{22c} \le 32.7429351220$ in 1.23 seconds (also beating both `32.7429351547` and `32.7429351262`).

## Negative Controls (6/6)

- **NC1**: Inflating `r_cert` to `1.0000000020` is rejected.
- **NC2**: Perturbing `Pk[0].x` by `0.0001` is rejected by the doubly-critical distance certificate.
- **NC3**: Perturbing a handle length on the $\kappa \approx 1$ arc (segment 190) by `0.001` is rejected by the curvature certificate.
- **NC4**: Claiming arclength `32.7429340000` below the certified interval is rejected.
- **NC5**: Shifting the crossing box to `[0.200, 0.240]^2` is rejected by Poincare-Miranda.
- **NC6**: Flattening $z \to 0$ is rejected by the $\Delta z > 0$ check in the topology certificate.
