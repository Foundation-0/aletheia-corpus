# Why the coefficient cannot be sharp

BEDROCK_MARKER: YES

L0. To force $7/20$ as the infimum, a sequence with $V>0$ must make the lower estimate arbitrarily tight after subtracting the mean gain and dividing by $V$.

L1. The lower estimate increases to at least $5/14$ at orders four and higher. A near minimiser must have order three.

L2. Its derivative in $m$ is at most $-7/64$. If $m\le99/100$ the excess over the relaxed minimum is already at least $7/6400$.

L3. Otherwise the sum of row deficits $1-\|A_i\|^2$ is less than $6/100$. Row maxima exceed one half and cannot share columns. Their permutation is at entrywise absolute distance below $12/100$.

L4. Relabel that permutation to the identity. Its reflected pair matrix has perpendicular eigenvalue $-t(1-2t)/3$. Tensor telescoping increases the bound by at most $12/100$, so the total is below $1/6$. The original completion of squares now gives at least $3/8$.

L5. The limiting obstruction is simultaneous attainment of the independent inequalities. Maximising the mean forces a matrix with much stronger contraction than the general tensor bound permits. The resulting uniform $2247/6400$ is a lower estimate. Determining the infimum still requires matching positive-variance upper witnesses or a joint optimisation of the two singular values. The [argument and statement](PROOFS.md) use the largest singular value throughout. No inference to a directed Perron root is licensed.

The 36 nonconstant near-permutation checks exercise the projected operator norm separately. The proof controls the full continuous neighbourhood. No further independent result is assumed.

For the local controls the rows come from a mixture of 127 copies of one permutation with a single different permutation. The positive-variance cases are exactly the three transposition choices for each of six reference permutations at both reflection parameters. A relative three-cycle makes every pair of distinct rows have the same inner product and contributes no positive variance. This explains the count without appealing to a numerical tolerance.
