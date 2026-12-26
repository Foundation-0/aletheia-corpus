# Lower Bound on the Univalent Bloch Constant C_57c >= 123/200 = 0.6150 (v3)

## Result

We prove the rigorous lower bound

$$C_{57c} = B_u \ge \frac{123}{200} = \frac{615}{1000} = 0.6150.$$

This improves the prior record in `teorth/optimizationproblems` (`constants/57c.md`, $613/1000 = 0.6130^*$) by $+1/500 = +0.0020$ (3.3x the gain of v2, 20x the gain of `[Du2026-57c]`, and 34x the gain of `[P2026]`), while cutting the gzipped certificate size more than in half (`2.15 MB` vs `5.07 MB`) and verifying in `8.43 s` wall time and `24.8 MiB` peak RSS using a standalone pure-Python 3 standard-library streaming verifier with zero floating-point operations and zero `assert` statements.

## Methodological Improvements over v2 (`613/1000`)

1. **Autonne-Takagi 1-Vector Symmetric Duals**: Since $G_{1/w}$, $G_0$, and $E$ are complex symmetric contractions ($G = G^T$, $\|G\|_{\mathrm{op}} \le 1$), any vector $q$ satisfies $|q^T G q| = |\langle \bar{q}, G q \rangle| \le \|q\|_2^2$, hence $\|q\|_2^2 + \operatorname{Re}(q^T G q) \ge 0$. Rank-1 symmetric cuts $p = \bar{q}$ preserve full SDP dual strength while halving stored witness vectors and verifier multiplications.
2. **Tight 2D Disk Bound on $\tilde{\beta}_4 = \beta_4 - s a$**: From $G_0(2,2) = \frac{5}{2}(\beta_4 - sa)$, we have $|\tilde{\beta}_4| \le 2/5$, replacing the loose $\ell_1$ square bound with the exact $\ell_2$ disk bound $\frac{2}{5}\sqrt{L_{4,r}^2 + L_{4,i}^2}$ (2.2x tighter) and cancelling the $sa$ term in $G_{1/w}$ and $G_0$ identically.
3. **Centered-Form Taylor Enclosure over $(s, a_r, a_i)$**: Expanding the quadratic polynomial $P(s, a_r, a_i)$ around box midpoints eliminates first-order dependency inflation.
4. **Exact 2D Caratheodory 1/2/3-Cut Dual Optimizer**: In `builder.c`, exact $3 \times 3$ Hermitian Jacobi SVD + 2D ellipsoid cutting planes + exact 1/2/3-cut barycentric optimization directly minimizes the rigorous box bound with at most 3 cuts per arc.
5. **Streaming Zero-Float Verifier**: `verify_c57c_lb_v3.py` streams `c57c_lb_v3_cert.json.gz` leaf-by-leaf in $O(\text{depth})$ memory (`24.8 MiB` RSS) using pure arbitrary-precision integer arithmetic at fixed-point scale $S = 2^{50}$ and pure-integer Newton `isqrt` (`0` AST zero-float violations).

## Verification

```bash
python3 -W error verify_c57c_lb_v3.py
```

### Verification Receipt

- Target bound: $C_{57c} = B_u \ge 615/1000 = 123/200 = 0.6150$
- Certificate file: `c57c_lb_v3_cert.json.gz` (`2,152,498` bytes)
- `c57c_lb_v3_cert.json.gz` SHA-256: `5231f81ebf5ec24111dbcb8189baad15055fb8f9d38dbcd96c668185c58f96ae`
- `verify_c57c_lb_v3.py` SHA-256: `149862efba8264dd84681c667493340ed60fd140b634f1ff527230f007225f18`
- `builder.c` SHA-256: `a17c027c5535d37dd8ea1adaaec9e3c705b7443879370cc16a5f4c38b327052e`
- AST zero-float check: PASS (0 violations)
- Leaves: `T1=1657`, `T2=2939`, `T3=1976` (`6,572` total leaves)
- Arcs: `A1=73427`, `A3=72769` (`146,196` total arcs)
- Negative controls: `8/8` planted-error mutations rejected
- Runtime / RSS: `8.43 s` real, `24.84 MiB` max RSS
