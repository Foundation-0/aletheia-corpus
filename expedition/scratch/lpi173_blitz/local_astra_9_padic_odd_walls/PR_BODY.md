At four points the exact valuation law holds for some polynomial precisely at the prime $3$. At five points it holds only at $2$, with step divisible by four if the iteration counts are unrestricted.

For order $d\ge3$ on $d+1$ distinct integer nodes and step $p^s$, $s\ge1$, this study proves

$$
\exists f\ \forall T,\quad v_p(M_T)=W_T+v_p(V)
\quad\Longleftrightarrow\quad
p\mid d\ \land\ (p>2\ \lor\ s\ge2).
$$

Here $M_T$ is the Vandermonde determinant with the last column replaced by the tree displacement, and the weight adds $s+v_p(n)$ for each leaf count $n$. The polynomial $X+X^d$ witnesses every admissible case. If $p\nmid d$, the leaf and its first fork already contradict one another.

The finer result allows independent leaf polynomials. A finite Taylor test at each residue characterises the entire tree law. The extra coefficients in degrees $d+1$ through $d+p-1$ must vanish wherever any allowed leaf is nonzero. At a common zero the right factor of each fork supplies the missing vanishing. This explains how two polynomials which pass separately can fail together.

The same criterion can be checked with two nested families of forks per ordered pair of labels. At step two it gives the exact odd-count condition and proves an extra factor of two on every tuple as soon as one count is even.

[Study and proof guide](studies/higher-order-padic-odd-walls-and-kpoint-trees/README.md) · [Formal proof](studies/higher-order-padic-odd-walls-and-kpoint-trees/lean/Rigidity.lean) · [Integer checks](studies/higher-order-padic-odd-walls-and-kpoint-trees/scripts/check.py)

## Verification

All 166 public theorems compile under Lean 4.36.0 with only `Init` and warnings treated as errors. Both kernel replays pass. The dependency audit finds only subsets of `propext`, `Classical.choice` and `Quot.sound`.

The companion checks 180,960 identities and comparisons, including the full binary order-four residue space, the last fork in the finite family and displacement determinants through 18 points. Three execution modes produce identical bytes. Run `bash scripts/verify.sh` from the study directory.
