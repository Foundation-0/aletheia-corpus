For any integer $n\geq 1$ and integers $0\leq q_i<p_i$ ($0\leq i<n$), there exists a palindromic polynomial $W(x)=\sum_{i=0}^{2n}w_ix^i$ with positive integer coefficients strictly increasing up to $w_n$, such that

$$
(1+x+\cdots+x^{m-1})^2W(x^m)\text{ is log-concave}
\quad\Longleftrightarrow\quad mq_i\leq p_i\quad(0\leq i<n).
$$

The sharp largest integer dilation is $\min_{i:q_i>0}\lfloor p_i/q_i\rfloor$, with no finite upper bound when all $q_i=0$.

Between knots the coefficient determinants are squares. At a knot the determinant is affine in $m$. Given consecutive weights $x<y$, put $d=y-x$ and $k=py-qd$. Rescaling the preceding weights by $k$ and appending $ky+pyd$ produces the new determinant $kyd^2(p-mq)$ while rescaling earlier determinants by $k^2$. Reflecting the increasing weights gives the required polynomial.

## Verification

- The seven theorems compile under Lean 4.36.0 with only `Init` and warnings treated as errors, pass ordinary and fresh kernel replay, and depend only on `propext`, `Classical.choice` and `Quot.sound`. The written coefficient identity identifies the formal grid with the polynomial product.
- An independent exact oracle constructs the weights using rational gap ratios and multiplies the polynomials directly. It checks 1,652 vectors and 23,224 dilation cases, including 1,564 sharp finite boundaries, 88 vectors with no finite threshold, 19,198 rejected dilations and four negative controls. All three execution modes return byte-identical output.

The proof and oracle are in `triangular_dilation_log_concavity/`. Publication priority remains unconfirmed.
