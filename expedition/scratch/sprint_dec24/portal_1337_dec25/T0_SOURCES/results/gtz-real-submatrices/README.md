# Sharp GTZ bound for six equal-norm rows

**Partial result.** For every real six-by-three matrix with orthonormal columns and equal row norms, three rows form a square matrix whose squared least singular value is at least

```math
\frac{1-\sin(\pi/5)}{2}=0.2061073738\ldots .
```

The constant is best possible. The [proof and attaining construction](sharp.md) identify the equality parameters. The [three-pair argument](blocks.md) excludes equality when every pair of rows has nonzero inner product.

The [1997 conjecture of Goreinov, Tyrtyshnikov and Zamarashkin](https://doi.org/10.1016/S0024-3795(96)00301-1) asks for a squared bound of $`1/n`$ in every real $`n\times r`$ matrix with orthonormal columns. The conjecture remains open here even for six rows and three columns of unrestricted row lengths. [Evko](https://github.com/GrigoryEvko/gtz/blob/1b22e99938286eae2be3ce3a22f36fe370e5c6af/Gtz/Quantitative/EqualShareSixThreeMargin.lean#L41-L87) already established the equal-norm case and improved its lower bound to $`9/50`$.

**Lean status:** partial. The sharp bound, its attainment and the strict improvement when no two rows are orthogonal are formalized; the classification of equality cases is not. [Lean scope](FORMALIZATION.md)

The written proof has had no independent mathematical review. The [arithmetic check](check_sharp.py) verifies the rational estimates and the [polynomial check](check_identities.py) verifies the block identities.

[Sources and review](REVIEW.md) · [Research proof](https://github.com/1337isnot1337/solved-conjectures/blob/f95f4b9fc44c7d0d6b59dea8df3dafbe5062385c/research/gtz-real-submatrices/sharp.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1555)
