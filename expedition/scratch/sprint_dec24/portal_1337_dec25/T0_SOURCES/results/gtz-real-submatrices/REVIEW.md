# Scope and checks for the sharp constant

**11 December 2026.** This is a self-checked written result. There has been no independent mathematical review of the new argument. A later [Lean formalization](FORMALIZATION.md) covers the sharp bound and its attainment, not the equality classification. [The proof](sharp.md) and [paired block calculation](blocks.md) address the precise minimax question for six equal-norm rows and three orthonormal columns over the reals.

## Source comparison

- [Goreinov, Tyrtyshnikov and Zamarashkin (1997), equation (2.6)](https://doi.org/10.1016/S0024-3795(96)00301-1) ask about arbitrary dimensions and row lengths. See [RA-18](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/main/randomized-and-low-rank-approximation/RA-18) and [the six-row question](https://github.com/nazeeh111/open-mathematics/blob/main/RESEARCH_PLAN.md#m31). Even the arbitrary-length six-row case remains open in this work.
- [Sengupta and Pautov](https://arxiv.org/abs/2604.05944) and [Sun](https://arxiv.org/abs/2611.34506) treat two columns. [Holden](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/238) gives a complex obstruction and real results under additional structure.
- [Evko's equal-share margin](https://github.com/GrigoryEvko/gtz/blob/1b22e99938286eae2be3ce3a22f36fe370e5c6af/Gtz/Quantitative/EqualShareSixThreeMargin.lean#L41-L87) already closes the equal-norm GTZ inequality. Its analytic bound is $`9/25`$ for the unit-direction Gram matrix and its numerical infimum is about $`0.4122`$. Another file at that commit [records the minimum numerically](https://github.com/GrigoryEvko/gtz/blob/1b22e99938286eae2be3ce3a22f36fe370e5c6af/Gtz/Wave/TenthAverageFloor.lean#L125-L128) as $`0.20610737385376`$ in our normalization and identifies it with $`(1-\sin 36^\circ)/2`$, without a proof. We obtain $`1-\sin(\pi/5)`$ for that matrix and determine the equality parameters. The earlier result on [the residual of a triangle](https://github.com/GrigoryEvko/gtz/blob/1b22e99938286eae2be3ce3a22f36fe370e5c6af/Gtz/Quantitative/EqualShareSixThree.lean) uses a different objective. Its stated barrier for the residual does not exclude a sharper spectral shift.

I checked the [initial search](https://github.com/1337isnot1337/solved-conjectures/issues/1555), the source files of the GTZ project including its equal-share and block arguments, both catalogue branches and the related issue and PR records. Follow-up queries used the three surnames, GTZ, equal shares, hollow involutions, unit-norm tight frames, best-bounded inverses, the numerical constant and the dimension pair. I checked recent papers and author repositories, citation records, DataCite including Zenodo and Valency, formal-library and public solution trackers on the project's venue list. I found no earlier proof of the exact value in this bounded search. OpenAlex returned rate limits and MathDB's search page refused automated access in the follow-up. The search cannot exclude unindexed or unpublished work.

## Proof audit

1. For each complementary pair of triples, the shifted determinant controls the least eigenvalue because the middle eigenvalue is at least $`-1/2`$. The factor of two in passing to the original square submatrix is essential.
2. The zero-edge proof uses rank on the last four coordinates. Every product in the nonzero case uses the explicit five-cycle sign pattern. The two signs in the singular decomposition keep the determinant of the absolute block signed.
3. The shared scalar in (6) is $`\lambda=2\rho_i m_i/T`$. The upper bound $`\lambda\le\rho_1`$ follows from $`r_1\le1`$. The estimate for $z_3$ uses $`2\rho_3m_3\le\rho_1`$ separately.
4. The last box minimization is by separate strict concavity on a closed interval. Equality forces a zero edge and one nonzero imbalance. The construction checks both types of triple, including triples that contain a whole pair.

Run the following from the repository root with Python 3.12 and SymPy 1.14.0.

```sh
python3 -I -B results/gtz-real-submatrices/check_sharp.py
python3 -I -B results/gtz-real-submatrices/check_identities.py
```

The first script uses integer square roots and exact fractions to check the estimates. The second verifies the four-by-four minor, the two rotation identities and both row products, and the completed square, by polynomial reduction. Both are supplemental checks. The spectral, sign and equality arguments are written out.
