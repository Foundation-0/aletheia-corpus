Let $D_q(G)$ denote the least sequence length that guarantees a nonempty weighted zero sum in $G$, with allowed weights $\{\pm1,\ldots,\pm(q-1)\}$. For integers $R,m\geq2$, put $q=(m-1)m^{R-1}$. Then

$$
D_q(C_n^R)=
\begin{cases}
R+1& q\leq n<mq,\\
R+2& n=mq,\quad m^R<q^2.
\end{cases}
$$

In particular, for every $R\geq3$ set $q=2^{R-1}$. The three consecutive moduli have exact values

$$
\bigl(D_q(C_{2q-1}^R),D_q(C_{2q}^R),D_q(C_{2q+1}^R)\bigr)
=(R+1,R+2,R+1).
$$

Extending one digit to a full residue interval gives the packing bound $q^{k-1}\leq\lfloor n/q\rfloor n^{R-1}$ for any free sequence of length $k$. It excludes length $R+1$ below the peak and length $R+2$ at the peak under the stated condition. The standard basis and its augmentation by $(m-1)(1,m,\ldots,m^{R-1})$ attain the respective bounds.

At $2q+1$, a nonzero kernel relation would require some coordinate of every nonzero multiple to take one of the two middle residues. Each coordinate can obstruct at most one multiplier among $1,\ldots,q$. This yields the drop after the peak whenever $R+1<q$, with the divisor obstruction covering the remaining rank-three case.

## Verification

`IntervalWeightedDavenportPeak.lean` formalises digit injectivity in Lean 4.36.0 with `Init` alone. The theorem `orbit` gives the cyclic packing bound, and `below`, `peak` and `dip` prove the respective sharp bounds and witnesses. All 14 theorems compile with warnings treated as errors and pass ordinary and fresh kernel replay. Their axiom dependencies are subsets of `propext`, `Classical.choice` and `Quot.sound`.

`verify.py` independently checks six rank-and-base families, including the candidate witnesses, upper bounds at neighbouring moduli by exhaustive kernel-vector enumeration up to coordinate signs and permutations, and negative controls on damaged witnesses and sharpness hypotheses. All three isolated execution modes produce byte-identical output.
