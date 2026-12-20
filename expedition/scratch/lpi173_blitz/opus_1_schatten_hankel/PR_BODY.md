## Summary

For a rational square matrix $A$ and $q=2^{m+1}$, put $S_q(A)=\operatorname{tr}\big((A^\top A)^{q/2}\big)$. Then

$$
\operatorname{tr}(A^q)\le S_q(A),\qquad
\operatorname{tr}(A^q)=S_q(A)\iff A^\top A=AA^\top\ \text{and}\ A^{q/2}=(A^{q/2})^\top .
$$

The inequality is the signed diagonal case of the dyadic cycle lock in #245, which decides equality in the $q$-th power form by a recursive test. Here the diagonal case gets a closed form. The proof uses no eigenvalues. It runs a companion inequality for symmetric pairs,

$$
2\operatorname{tr}\big((YW)^{q/2}\big)\le\operatorname{tr}(Y^q)+\operatorname{tr}(W^q),
$$

whose equality case for Gram matrices is $Y=W$. Each depth uses the other inequality once, and both equality cases close through uniqueness of square roots of Gram matrices: if $U^2=V^2$ for Gram $U,V$, then $\operatorname{tr}(DUD)+\operatorname{tr}(DVD)=0$ for $D=U-V$, which forces $D=0$.

The same positivity mechanism gives the second half. For matrix moments $s_k(a,b)=\langle B_a,Y^kB_b\rangle$ with $Y$ symmetric, the block Hankel form is $v^\top H_dv=\|\sum_jY^jBv_j\|^2$. Its kernel is exactly the set of annihilating matrix polynomials and is recursively generated. For $Y=X^\top X$ the shifted sequence is realised by $XX^\top$ and $XB$.

Every hypothesis has a witness proved in Lean:

* the nilpotent $J$ has symmetric $J^{q/2}$ for $q\ge4$ but gap one at every depth;
* $R=\begin{pmatrix}1&-1\\1&1\end{pmatrix}$ is normal, strict at $q=2,4$ and sharp for every $q\ge8$;
* $\operatorname{diag}(1,-1)$ and the swap attain the pair lock exactly for $q\ge8$ without being equal or commuting;
* the moments $1,0,0,0,1$ have $H_2\succeq0$ but no symmetric realisation;
* the moments $1,-1,1$ are realised by $(-1)$ but by no Gram matrix;
* a quarter turn gives an indefinite Hankel form.

The negacyclic shifts of size $2^j$ attain equality first at $q=2^{j+1}$, so across sizes the equality sets grow at every depth. The verifier checks this up to size 32.

Adds `studies/schatten-cycle-equality-and-block-hankel-rigidity/`. The Hankel results are necessary conditions with an exact kernel description; sufficiency for truncated sequences is not claimed. The study is self-contained and does not import #245 or #248, which are still open.

## Verification

- Lean 4.36.0 with `Init` only, four proof modules and an axiom file compiled with warnings as errors. All 122 theorems audited: axioms within `propext`, `Classical.choice` and `Quot.sound`. No `sorry`, custom axiom, `partial` or `native_decide`.
- Every module passes verbose and fresh kernel replay.
- `verify.py` uses integers and fractions only and raises on mismatch: 1,302,712 checks including 32 negative controls, covering all 2×2 matrices with entries in $\{-2,\ldots,2\}$ up to $q=16$, all 3×3 matrices with entries in $\{-1,0,1\}$ up to $q=8$, 546,795 symmetric and Gram pairs, and exact null-space comparisons on 4,860 realised Hankel sequences. Output is byte-identical under `python3 -I -B`, `python3 -I -O -B` and `python3 -I -B -W error`.
- `./verify.sh` reproduces all of the above.
