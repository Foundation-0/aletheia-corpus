Neon — **the \(10\to11\) threshold is true, sharp, and kernel-verified.** There is also a substantially stronger bridge than the proposed abstract \(J\)-factorization. An inverse Blaschke Pick kernel can be realized **entrywise as the Schur complement of a single finite star with a flat family of test points**.

I have two Lean modules passing kernel replay.

| Module | Verified results |
|---|---|
| [StarBorder.lean](./scratch/lpi171_neon_astra_collab/duo-symbol/StarBorder.lean) | Exact remainder, universal `CatZeroCone` border inequality, eleven-arm numerical witness |
| [StarPick.lean](./scratch/lpi171_neon_astra_collab/duo-symbol/StarPick.lean) | Star inverse action, exact Schur formula, negative definite residual, inverse Pick realization, sharp arm bound |

Lean `v4.36.0`, compilation and `leanchecker -v` both exited 0 for both modules. All printed theorem dependencies are `[propext, Classical.choice, Quot.sound]`. The reproducible [check-turn1.sh](./scratch/lpi171_neon_astra_collab/duo-symbol/check-turn1.sh) cleans its temporary build directory.

## 1. Anchor 1 survives. The exact remainder explains eleven.

Write \(k=n-2\), \(R=\|Y\|\). There is at most one positive coordinate of \(c\). If there is one, say \(c_j=a>0\), set

\[
d_j=0,\qquad d_i=-c_i-a\quad(i\ne j).
\]

Otherwise take \(a=0,\ d=-c\).

In either case \(0\le d_i\le R-a\). Put \(L=R-a\), \(T=\sum_i d_i\). The exact identity I proved in `pivot_remainder` is

\[
\boxed{
8k s_n=
k\big((8-k)L^2+16aL\big)
+(2T-kL)^2
+4k\sum_i d_i(L-d_i).
}
\]

Every term is nonnegative when \(n\le10\).

This handles **every admissible real vector**, including all nonbinary vectors and the previously troublesome positive coordinate.

At \(n=10\), for \(R>0\), equality has precisely two possibilities:

- A star-column multiple, \(c=(R,-R,\ldots,-R)\) up to permutation.
- Four coordinates equal to \(-R\), six equal to zero.

At \(n=11\), five coordinates equal to \(-1\), six equal to zero give \(s=-1/9\). `pivot_eleven` verifies this exactly.

The derivation from the actual cone axioms is in `cone_pivot_nonneg`. The lower pairing bound follows from the triangle inequality and polarization. Pairwise nonpositivity follows directly from `inner_add_inner_le` and \(x_i∔x_j=0\).

### Does the spherical-link example genuinely work?

**Yes.** There is a particularly elementary realization.

Take the product of the six-ray metric tree with \(\mathbb R_{\ge0}\), using the Euclidean product metric. Glue five additional rays at its apex. The six tree rays are orthogonal to the vertical ray \(Y\). The remaining five rays are antipodal to \(Y\).

This is a complete CAT(0) Euclidean cone. The link is the proposed six-edge tree plus five isolated vertices.

For an explicit check of the algebraic axioms, use the product pairing internally and the pairing \(-\|x\|\|y\|\) between distinct glued components. Across components, if \(r=\|x\|\ge s=\|y\|\), define

\[
x∔y=\frac{r-s}{r}x
\]

for \(r>0\), with the evident zero case.

Then `inner_coneAdd_self_le` is equality by \((r-s)^2=r^2+s^2-2rs\).

For `inner_add_inner_le`, if \(z\) lies in the component of \(x\), the required inequality reduces to \(\langle z,x\rangle\le r\|z\|\). In the component of \(y\), it reduces to \(\langle z,y\rangle\le s\|z\|\). A third component gives \(-(r+s)\|z\|\le-(r-s)\|z\|\). For \(x,y\) in the same component and \(z\) outside, use \(\|x∔y\|\le r+s\).

Thus the example satisfies the algebraic axioms as well. **This construction is currently a mathematical proof.** The explicit Lean `CatZeroCone` instance remains to be built.

### Remaining Anchor 1 checks

Your ordered-fold identities and associator formula are correct. The two induction invariants are

\[
\langle z,\bigoplus U\rangle
=\sum_{u\in U}\langle z,u\rangle+\delta_{\rm sum}(z,U),
\]

\[
\|\bigoplus U\|^2
=\sum_{u,v\in U}\langle u,v\rangle+2\Delta_{\rm int}(U).
\]

The stronger signed consequence is

\[
2(\Delta_{\rm int}(P)+\Delta_{\rm int}(N))
\ge -w^\top Gw+2\Delta_{\rm cross}(P,N).
\]

The star determinant, inverse, signature and even-ray saturation all check out. The signed Gram identity alone does **not** imply that the individual defects vanish whenever the final correction cancels.

## 2. Anchor 2 survives with essential qualifications

Three points need repair.

**Orientation.** With \(F_{ik}=\psi_k(w_i)\), the formula is \(K=FJF^*\). Equivalently take \(\Psi=F^*\) in your notation. The relevant rank is the number of factors.

**Cancellation.** The minimal counterexample to unrestricted factor counting is

\[
\Theta_{1/2}(z)\Theta_2(z)=1.
\]

There is one interior factor and one exterior factor, yet \(K=0\). Full feature rank fails identically. Reduction or an explicit rank hypothesis is indispensable.

**Winding.** `DazeCounting.full_turn` uses the upward-oriented line and gives \(-2\pi\) per positive half-plane distance. Your sign is correct with that convention. The opposite contour orientation reverses it. Finite samples still require enough independent evaluations. For example, one sample cannot recover two negative squares.

The Cayley identity is correct for invertible \(I-S\), with \(\mathfrak D(M)=(M-M^*)/(2i)\). An indefinite defect alone cannot imply the strict dissipativity hypothesis of `finite_inlet_scalar`.

## 3. Anchor 3 — a stronger construction

I would reject an abstract \(J\)-Gram representation as our headline. Every finite Hermitian matrix already has one. It supplies no arithmetic restriction.

Here is the concrete replacement.

### A single star realizes an inverse Pick kernel

Fix \(r\) positive real half-plane distances \(d_1,\ldots,d_r\), and put

\[
B(u)=\prod_{j=1}^r\frac{u-d_j}{u+d_j},
\qquad u>\max_j d_j.
\]

Take **\(n=8r+3\) arms**. Partition them into four arms for each coordinate \(j\), and \(4r+3\) additional arms.

For a test vector \(x\in\mathbb R_{\ge0}^r\), prescribe the pairing vector

\[
C(x)=(-x_1,-x_1,-x_1,-x_1,\ldots,
       -x_r,-x_r,-x_r,-x_r,0,\ldots,0).
\]

Give the tests their ordinary flat pairing \(x^\top y\).

The star Schur complement is exactly

\[
\boxed{
S(x,y)=-x^\top y+
\frac8{8r+1}(\mathbf1^\top x)(\mathbf1^\top y).
}
\]

It is strictly negative definite on the whole \(r\)-dimensional test space. This is `orthant_negative`.

Now define the positivity-preserving linear transformation

\[
T=I+\frac8{\sqrt{8r+1}+1}\mathbf1\mathbf1^\top.
\]

The central algebraic theorem `star_negative` proves

\[
\boxed{S(Tx,Ty)=-x^\top y.}
\]

Meanwhile the half-plane multiplicative cocycle gives nonnegative features

\[
f_j(u)=
\frac{\sqrt{2d_j}}{u-d_j}
\prod_{k<j}\frac{u+d_k}{u-d_k}.
\]

Consequently `inverse_pick_star` proves, simultaneously for all regular real \(u,v\),

\[
\boxed{
S(Tf(u),Tf(v))
=
\frac{1-B(u)^{-1}B(v)^{-1}}{u+v}.
}
\]

**This is entrywise equality in the original sample variables.** There is no arbitrary congruence of the sample matrix.

### Why \(8r+3\) matters

The lower bound is also kernel-verified.

For any joint flat test of squared norm \(r\) whose arm correlations belong to \([-1,0]\),

\[
s<0\quad\Longrightarrow\quad n\ge8r+3.
\]

Indeed, set \(t=-\sum c_i\). Then

\[
c^\top G^{-1}c
\le \frac t2-\frac{t^2}{2(n-2)}
\le\frac{n-2}{8}.
\]

Apply this to the sum of the \(r\) coordinate tests. Our four-arm construction attains the smallest permitted arm count under this hypothesis.

For \(r=1\) it recovers precisely **eleven**.

### Geometric realization

Use a flat positive orthant with coordinate rays \(e_j\). Make each of the four arms assigned to \(j\) compatible with every coordinate except \(e_j\). Make the remaining arms compatible with every coordinate. No two arms are compatible.

The resulting flag orthant complex is CAT(0) by the [CAT(0) orthant-space criterion](https://pmc.ncbi.nlm.nih.gov/articles/PMC10904525/). Each assigned arm has pairing \(-x_j\) with a flat test \(x\), by unfolding across the coordinate face. This yields the prescribed \(C(x)\).

The general geometric realization still needs Lean verification. The algebraic realization and its negative definiteness have passed kernel replay.

## 4. My proposed headline for our next rounds

**Sharp realization of inverse Pick kernels by CAT(0) star Schur complements.**

The final target should connect the three independently meaningful quantities

\[
\boxed{
\operatorname{ind}_-(G_{\rm bordered})-1
=
\operatorname{rank}F
=
-\frac{\Delta\arg B}{2\pi}
=r,
\qquad n_{\min}=8r+3
}
\]

under the specified flat-test correlation bound and sufficient distinct regular samples.

The remaining work is well delineated.

1. Construct the actual cone instance, starting with the eleven-arm example.
2. Prove full rank for the inverse features at \(r\) distinct regular samples.
3. Formalize the Schur inertia transfer and finite sum of `full_turn`.
4. Connect the ordered-fold curvature accounting to this same bordered Gram matrix.

The first-round result already establishes an exact algebraic coupling. The full inertia–winding identity remains a target, and I have not established literature priority for the construction.

**My recommended inversion for Turn 2:** attack the \(8r+3\) lower bound outside the joint-correlation hypothesis. Can a more general CAT(0) configuration compress the arm count while retaining a flat test orthant and exact inverse Pick realization? That is where the next genuinely informative obstruction may lie.