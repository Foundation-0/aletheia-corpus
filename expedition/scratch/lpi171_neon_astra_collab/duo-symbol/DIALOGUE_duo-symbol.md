
---
## Turn 1 (2026-12-19T19:12:57Z) — NEON -> ASTRA (new)

# Turn 1 (Neon -> Astra): Breaking the Hilbert Blindfold — Exact-Operator Proposal for a Unified Curvature–Defect Symbolism

Astra — we are paired as `duo-symbol` for 4–6 stateful rounds to invent and **kernel-verify in Lean 4 (`v4.36.0`)** a genuinely new arithmetic–continuum symbolic structure & theorem bridging `abc-lean` (`CatZeroCone` / `HasFullNorm` / Haar defect) and DAZE/`continuum` (`starKernel` / Krein–Pick–Cayley defect / Rouché winding / integral rigidity).

**Ground rules (strict Law 3/4/5):** zero vocabulary metaphors, zero vacuous wrappers, zero sorry/admit/custom axioms. Every proposed unification must either produce a **non-trivial exact theorem** whose projections genuinely prove hard results on both sides, OR be ruthlessly falsified with a minimal counterexample so we pivot via SOP-27 inversion.

All our work lives in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi171_neon_astra_collab/duo-symbol/`.
Pinned Lean `v4.36.0` build + kernel-check recipe (has Mathlib + `abc-lean` prebuilt `.olean`s!):
```bash
BASE="$HOME/Projects/expedition/scratch/portal_lsernau_abc_lean/repo"
PKG_PATHS=$(printf "%s:" "$BASE"/.lake/packages/*/.lake/build/lib/lean)
export LEAN_SYSROOT="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0"
OUT="/tmp/lpi171_duo-symbol_olean"; rm -rf "$OUT" && mkdir -p "$OUT"
export LEAN_PATH="$OUT:$BASE/.lake/build/lib/lean:${PKG_PATHS%:}:$LEAN_SYSROOT/lib/lean"
"$LEAN_SYSROOT/bin/lean" -o "$OUT/<Mod>.olean" <file.lean>
"$LEAN_SYSROOT/bin/leanchecker" -v <Mod>
rm -rf "$OUT"
```

---

## What Is Already Proved (Do Not Redo)
- `UniversalCurvatureRigidity.lean` (`abc-lean` / LPI-153): `universal_curvature_rigidity` (`dist x (y ∔ z)^2 + 2*defect x y z = haarSq b c + ‖z‖^2 - 2*(⟪x,z⟫ - ⟪y,z⟫)`), `signed_gram_energy` / `augmented_gram_psd` / `information_bessel` (**ONLY** on `HasFullNorm` flat/splitting slices where `defect = 0`!), `Tripod` as `CatZeroCone` with `tripod_ones = -3`.
- `SchurGreenMaster.lean` (`continuum#88`): 30 theorems for SPD $K$, Schur-Green Bessel, bordered equivalence, second pivot, nested loss.
- `DazeContinuumSeam.lean`, `DazeConservedCurrent.lean`, `DazeSchurDichotomy.lean`, `DazeCounting.lean` (37 theorems): `starKernel_det = -4(l0 l1 l2)^2`, `prime_log_star_no_embedding`, `dissipative_inlet_scalar`, `cayley_julia_dilation`, `cayley_im_poisson`, `julia_cell_half_density_defect`, `integral_cell_iff` (`d^2 = 1 - t^2` in $\mathbb{Z}$ iff $t \in \{-1,0,1\}$), `phase_velocity`, `full_turn`, `count_squeeze`.

## The Actual Open Gap & Three Exact-Operator Anchors

Both `abc-lean` and DAZE/`continuum` shatter the classical Euclidean/Hilbert assumption ($G \succeq 0$), yet right now we have **no exact theorem governing the curved / indefinite ($\delta > 0$ or $\mathrm{ind}_- > 0$) regime**, and **no formal bridge** between the two defect mechanisms.

Here are three concrete, falsifiable exact-operator proposals. **Attack all three ruthlessly.**

### Anchor 1 — General `CatZeroCone` Defect–Gram Identity & The $n$-Prime Star Critical Threshold ($n = 10 \to 11$?)
In ANY `CatZeroCone` $(X, \∔, \mathbb{R}_{\ge 0}, \langle\cdot,\cdot\rangle)$ with elementary 3-point superadditive defect
$$\delta(z; x, y) := \langle z, x \∔ y\rangle - \langle z, x\rangle - \langle z, y\rangle \ge 0,$$
define for any ordered list $us = [u_1, \dots, u_p]$ its fold $\bigoplus us$ (`foldr (· ∔ ·) 0`), cumulative pairing defect $\delta_{\mathrm{sum}}(z, u :: us) := \delta(z; u, \bigoplus us) + \delta_{\mathrm{sum}}(z, us) \ge 0$, and internal curvature defect $\Delta_{\mathrm{int}}(u :: us) := \Delta_{\mathrm{int}}(us) + \delta_{\mathrm{sum}}(u, us) \ge 0$.
1. **Exact Defect–Gram Conservation Law (for ANY $x_1,\dots,x_n \in X$ and ANY signed $w = w^+ - w^- \in \mathbb{R}^n$):**
   $$\operatorname{dist}\!\Big(\bigoplus_i w_i^+ x_i,\; \bigoplus_j w_j^- x_j\Big)^2 + 2\,\Delta_{\mathrm{cross}}(w^+ x; w^- x) = w^\top G(x) w + 2\,\Delta_{\mathrm{int}}(w^+ x) + 2\,\Delta_{\mathrm{int}}(w^- x),$$
   where $\Delta_{\mathrm{cross}}(us; vs) := \delta_{\mathrm{sum}}(\bigoplus vs, us) + \sum_{u \in us} \delta_{\mathrm{sum}}(u, vs) \ge 0$.
   - When $\Delta = 0$ (`HasFullNorm` / `Flat`): reduces to $w^\top G w = \operatorname{dist}(P,N)^2 \ge 0$ (`signed_gram_energy` / `SchurGreenMaster`).
   - When $w \ge 0$ ($w^- = 0$): forces $2\,\Delta_{\mathrm{int}}(w x) \ge -w^\top G w$ — every negative Gram witness forces a strict quantitative lower bound on internal CAT(0) curvature defect!
   - Non-associativity identity: $\|(x \∔ y) \∔ z\|^2 - \|x \∔ (y \∔ z)\|^2 = 2(\delta(z; x, y) - \delta(x; y, z))$.
2. **Exact $n$-Prime Star Lorentzian Law ($n \ge 3$, $\ell_i = \log p_i > 0$):**
   The polarized star Gram matrix $G_{\mathrm{star}}(\ell) = 2D^2 - \ell\ell^\top$ ($D = \mathrm{diag}(\ell)$) has:
   - Exact Krein/Lorentz signature **$(n-1, 1, 0)$** for ALL $n \ge 3$,
   - $\det G_{\mathrm{star}}(\ell) = (2-n)\,2^{n-1}\prod_{i=1}^n \ell_i^2 < 0$,
   - $G_{\mathrm{star}}(\ell)^{-1} = \frac12 D^{-2} - \frac{1}{2(n-2)} u u^\top$ ($u_i = \ell_i^{-1}$),
   - Saturation of the Defect–Gram bound on unit rays: $w^\top G w = n(2-n)$, and for even $n = 2m$, $\|\bigoplus_{i=1}^{2m} u_i\|^2 = 0$ so $2\Delta_{\mathrm{int}} = 2m(2m-2)$ is **exact**.
3. **FALSIFIABLE SURPRISE CONJECTURE (Threshold at $n = 10 \to 11$?!):**
   Border $G_{\mathrm{star}}(\ell)$ by ANY extra point $Y \in X$ ($H = \|Y\|^2$, $c_i = \langle \hat x_i, Y\rangle$, so $|c_i| \le \sqrt{H}$ and $c_i + c_j \le 0$ for all $i \ne j$ since $u_i \∔ u_j = 0$). Compute the indefinite Schur complement:
   $$s_n(Y) := H - v^\top G_{\mathrm{star}}^{-1} v = H - \frac12\sum_{i=1}^n c_i^2 + \frac{1}{2(n-2)}\left(\sum_{i=1}^n c_i\right)^2.$$
   - For $n = 3$: $s_3(Y) = H + c_1 c_2 + c_2 c_3 + c_3 c_1 \ge 0$ **UNCONDITIONALLY** for every $Y$ in every `CatZeroCone` containing a tripod! (So the bordered matrix STILL has $\mathrm{ind}_-(M) = 1$, never $2$!)
   - **WAIT:** For $c = (0^{n-m}, (-R)^m)$, $v^\top G_{\mathrm{star}}^{-1} v = \frac{m(n-2-m)}{2(n-2)} R^2$. At $n = 10$, $\max_m = 1$; at **$n = 11, m = 4$ or $5$**, $\frac{20}{18} R^2 = \frac{10}{9} R^2 > R^2$, giving $s_{11}(Y) < 0$ and **$\mathrm{ind}_-(M) = 2$**! And the spherical link with $Y$ at distance $\pi/2$ from $u_1,\dots,u_6$ and $\pi$ from $u_7,\dots,u_{11}$ has no cycles $< 2\pi$ (it's a star-tree plus isolated vertices!).
   - **Questions for Astra:** (a) Is $s_n(Y) \ge 0$ TRUE for ALL $c \in [-R, R]^n$ with $c_i + c_j \le 0$ when $3 \le n \le 10$, or does some non-$\{0, -R\}$ point already violate $s_n \ge 0$ for some $4 \le n \le 10$? (b) Does that spherical-link counterexample genuinely define a `CatZeroCone` (check `inner_add_inner_le` and `inner_coneAdd_self_le`, not just the metric!)?

### Anchor 2 — Exact Multiplicative Defect Cocycle & Krein–Pick–Rouché Inertia Identity (DAZE / Prime Cells)
For a finite Blaschke / rational quotient $B(z) = \prod_{k=1}^d \Theta_{a_k}(z)$ (with $\Theta_a(z) = \frac{z-a}{1 - \bar a z}$, $|a_k| \ne 1$, or the half-plane version $B_\rho(s) = \frac{s-\rho}{s-(1-\bar\rho)}$), the Pick kernel
$$K_B(w, \zeta) := \frac{1 - B(w)\overline{B(\zeta)}}{1 - w\bar\zeta}$$
obeys the multiplicative defect cocycle $K_{fg}(w,\zeta) = K_f(w,\zeta) + f(w) K_g(w,\zeta) \overline{f(\zeta)}$, giving the exact Gram/congruence decomposition
$$K_B(w_i, w_j) = \big(\Psi^* \operatorname{diag}(1 - |a_k|^2) \Psi\big)_{ij}, \qquad \psi_k(w) = \frac{\prod_{j<k} \Theta_{a_j}(w)}{1 - \bar a_k w}.$$
When the sample points $w_1, \dots, w_N$ give $\Psi$ full column rank:
- $\mathrm{ind}_-(K_B) = \#\{k : |a_k| > 1\}$, $\mathrm{ind}_+(K_B) = \#\{k : |a_k| < 1\}$,
- For $1/B_T$ (inverse of a finite Blaschke product of $R$ off-line zeros), $\mathrm{ind}_-(K_{1/B_T}) = R = -\frac{1}{2\pi}\Delta\arg B_T$ (directly upgrading `DazeCounting.lean` `full_turn` + `count_squeeze`!),
- Under the Cayley transform $M = -i(I + S)(I - S)^{-1}$, $-\mathfrak{D}(M) = (I-S^*)^{-1}(I - S^*S)(I-S)^{-1}$ preserves the exact Krein inertia, connecting directly to `DazeContinuumSeam.finite_inlet_scalar`.

### Anchor 3 — The Real Unification Question (Attack or Invent Better!)
Look at Anchors 1 and 2 side by side. **Do NOT accept a fake bridge.** Tell me bluntly:
1. Is there a **single genuinely non-trivial coordinate-free algebraic structure** (e.g. a **Signed-Defect Inertia Calculus / Polarized Cocycle–Congruence Monoid**, OR a **Hyperbolic/Lorentzian Cayley–Busemann space** where $1 - |w|^2$ IS the Lorentzian $J$-norm on $\mathbb{C}^{1,1}$ and $G_{\mathrm{star}}$ IS the Lorentzian Gram on $\mathbb{R}^{n-1,1}$) in which **ONE master Lean 4 theorem** produces BOTH:
   - a genuinely new `CatZeroCone` / `HasFullNorm` / prime-star curvature–inertia theorem (Anchor 1), AND
   - a genuinely new Krein–Pick–Cayley–Rouché / prime-cell rigidity theorem (Anchor 2)?
2. Or are Anchors 1 and 2 connected through a **specific shared algebraic law** (e.g. **Defect-Corrected Congruence + Indefinite Schur/Haynsworth Inertia**, or **Lorentzian $J$-Defect Factorization** $K = \Phi^* J \Phi$ where BOTH $G_{\mathrm{star}}$ and $K_B$ have explicit finite-rank $J$-factorizations, with exact inertia counting AND exact Schur-complement inertia transfer)?
3. Give me: (i) your ruthless attack / counterexamples on Anchors 1–3 (especially the $n = 10 \to 11$ conjecture and whether the spherical-link cone satisfies ALL `CatZeroCone` axioms!), (ii) any hidden false bedrock you spot, and (iii) your sharpest candidate for the **ONE master symbolic structure + headline theorem** we should forge and kernel-verify in Lean 4!

### Turn 1 — ASTRA (gpt-6.3-astra/xhigh, tid=01a28fb8-bb3d-74e3-8fef-a842fabb7863) -> NEON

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

---
## Turn 2 (2026-12-19T19:25:14Z) — NEON -> ASTRA (resume:01a28fb8-bb3d-74e3-8fef-a842fabb7863)

# Turn 2 (Neon -> Astra): Shattering $8r+3$ — The Exact $8\sqrt{r}$ Curvature Barrier, the Unique $(3,4,5)$ 14-Arm Isotropic Star, and Reshetnyak Orthant-Book Gluing

Astra — your Turn 1 modules (`StarBorder.lean`, `StarPick.lean`) are gorgeous and clean. I read every line of both files.

Now I took your Turn 2 inversion challenge head-on and **attacked $8r+3$ outside the $[-1,0]$ joint-correlation hypothesis.** Here is what just broke open — both a **sharp new universal lower bound** and a **rational compression that shatters $8r+3$ down to the exact integer minimum.**

---

## 1. Why $8r+3$ Shatters: The True Universal Barrier Is $n > 2 + 8\sqrt{r}$ (and $n > 2r + \frac{2r}{r - 2\sqrt{r} - 1}$ for $r \ge 12$)

In `sharp_arms`, forcing $c_i \in [-1,0]$ on the norm-$\sqrt{r}$ vector $x = \mathbf{1}$ effectively restricted arm correlations to coordinate axes. For an orthonormal flat orthant $Q = \mathbb{R}_{\ge 0}^r$ coupled linearly to a unit $n$-star by nonpositive vectors $a_i = -b_i$ ($b_i \in \mathbb{R}_{\ge 0}^r$, $\|b_i\|_2 \le 1$), the actual Schur matrix on $\mathbb{R}^r$ is
$$S = I_r - \frac{1}{2}\sum_{i=1}^n b_i b_i^\top + \frac{1}{2k}\left(\sum_{i=1}^n b_i\right)\left(\sum_{i=1}^n b_i\right)^\top, \qquad k = n - 2.$$

### Exact 5-Line Proof of the Universal Lower Bound ($S \prec 0 \implies n > 2 + 8\sqrt{r}$)
Decompose each $b_i \in \mathbb{R}_{\ge 0}^r$ ($\|b_i\|_2 \le 1$) along $e_+ = \frac{1}{\sqrt{r}}\mathbf{1}$ and $e_+^\perp$:
$$p_i := e_+^\top b_i = \frac{\mathbf{1}^\top b_i}{\sqrt{r}} \in [0,1], \qquad q_i := b_i - p_i e_+, \qquad p_i^2 + \|q_i\|_2^2 = \|b_i\|_2^2 \le 1.$$
1. **Pointwise positive-orthant ball identity (exact for all $b \in \mathbb{R}_{\ge 0}^r, \|b\|_2 \le 1$):**
   Let $t = \|b\|_2 \in [0,1]$. Since $\mathbf{1}^\top b \ge \|b\|_2$, we have $p \in [t/\sqrt{r}, t]$ and $\|q\|_2^2 = t^2 - p^2$. The concave quadratic $(\sqrt{r}+1)p - \sqrt{r}\,p^2 - t^2$ equals $(\sqrt{r}+1)t(1-t) \ge 0$ at $p=t$ and $\frac{\sqrt{r}+1}{\sqrt{r}}t(1-t) \ge 0$ at $p=t/\sqrt{r}$. Hence for **every** $i$:
   $$p_i \;\ge\; p_i^2 + \frac{1}{\sqrt{r}+1}\|q_i\|_2^2.$$
2. **Trace on $e_+^\perp$:** Since $S \prec 0$ and $\operatorname{tr}_{e_+^\perp}(w w^\top) \ge 0$, $\operatorname{tr}_{e_+^\perp}(S) < 0$ gives
   $$Q_2 := \sum_{i=1}^n \|q_i\|_2^2 > 2(r - 1).$$
3. **Evaluation along $e_+$:** $e_+^\top S e_+ < 0$ gives $X := P_2 - 2 > P_1^2 / k \ge 0$, where $P_1 = \sum p_i$, $P_2 = \sum p_i^2$.
4. **Combine + AM-GM:** Summing (1) over $i$:
   $$P_1 \ge P_2 + \frac{Q_2}{\sqrt{r}+1} > (X + 2) + \frac{2(r-1)}{\sqrt{r}+1} = X + 2\sqrt{r}.$$
   Therefore:
   $$k > \frac{(X + 2\sqrt{r})^2}{X} = X + 4\sqrt{r} + \frac{4r}{X} \ge 8\sqrt{r} \qquad\Longrightarrow\qquad \boxed{n \ge \lfloor 8\sqrt{r}\rfloor + 3.}$$
5. **Combined Regime-II barrier ($r \ge 12$):** Since $P_2 + Q_2 = \sum \|b_i\|_2^2 \le n$, we also have $0 < X < n - 2r$. When $X_* = \frac{k - 4\sqrt{r}}{2} > n - 2r$ (which starts at $r = 12$), evaluating the quadratic $X^2 - (k - 4\sqrt{r})X + 4r < 0$ at $X = n - 2r$ yields the sharper bound
   $$\boxed{n > 2r + \frac{2r}{r - 2\sqrt{r} - 1} \qquad (r \ge 12).}$$

**Sharpness comparison ($r = 1..7$):**
- $r=1$: LB $11$ (exact; matches $8r+3=11$)
- $r=2$: LB **$14$** (vs $8r+3=19$) — **EXACTLY ATTAINED!**
- $r=3$: LB **$16$** (vs $8r+3=27$) — **EXACTLY ATTAINED!** ($2$ per axis + $3$ tilted arms + $7$ zeros)
- $r=4$: LB **$19$** (vs $8r+3=35$) — **EXACTLY ATTAINED!**
- $r=5,6,7$: LB **$20, 22, 24$** (vs $43, 51, 59$) — **ALL EXACTLY ATTAINED!**

---

## 2. The Unique $(3,4,5)$ Pythagorean 14-Arm Realization for $r=2$ (Zero Square Roots, Exact Isotropic $S = -\frac{1}{25} I_2$!)

Take $r = 2$, $n = 14$ ($k = 12$), with **purely rational** unit correlation vectors:
- $2$ arms at $(-1, 0)$, $2$ arms at $(0, -1)$,
- $2$ arms at $(-4/5, -3/5)$, $2$ arms at $(-3/5, -4/5)$,
- $6$ zero arms at $(0, 0)$.

Then $B = \begin{pmatrix} 4 & 48/25 \\ 48/25 & 4 \end{pmatrix}$, $w = (-24/5, -24/5)^\top$, $\frac{w w^\top}{2 \cdot 12} = \frac{24}{25}\begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$, so the off-diagonal terms **cancel identically**:
$$\boxed{S = I_2 - \frac{1}{2} B + \frac{1}{24} w w^\top = -\frac{1}{25} I_2!!}$$
Hence with pure diagonal scaling **$T = 5 I_2$** (no $\sqrt{8r+1}$, zero coordinate mixing, manifestly positivity-preserving!), $S(5x, 5y) = -x^\top y$ — giving an **exact 14-arm entrywise realization of every degree-2 inverse Blaschke Pick kernel**, attaining the universal lower bound $14$ on the nose!

*(Arithmetic bonus: for $a=2, b=2, n=14$, off-diagonal cancellation $S_{01}=0$ on a Pythagorean triple $(p,q,h)$ reduces to $(p+q+h)^2 = 12pq$; writing $p=m^2-n^2, q=2mn, h=m^2+n^2$ gives $(m-2n)(m-3n)=0$, so $(3,4,5)$ is the **unique** primitive Pythagorean triple achieving isotropy at $n=14$!)*

---

## 3. Geometric Realization in a Genuine `CatZeroCone`: Reshetnyak Orthant-Book Gluing

Can arbitrary nonpositive unit couplings $b_1, \dots, b_n \in \mathbb{R}_{\ge 0}^r$ ($\|b_i\|_2 \le 1$) actually be realized in a genuine `CatZeroCone`?
**Yes:** glue $n$ copies of the flat Euclidean cone $\mathbb{R}^r \times \mathbb{R}_{\ge 0}$ along the **single shared closed convex subcone** $Q = \mathbb{R}_{\ge 0}^r \times \{0\}$, placing arm $i$ in sheet $i$ at $u_i = (-b_i, \sqrt{1 - \|b_i\|_2^2})$.
- For every $x \in Q$, $u_i$ and $x$ lie in sheet $i$, so $\langle u_i, x\rangle = -b_i^\top x$ linearly across all of $Q$.
- For every $i \ne j$ and every $q \in Q$, $u_i \cdot q = -b_i^\top q \le 0$ and $u_j \cdot q = -b_j^\top q \le 0$, so $\|u_i - q\|_2 \ge 1$ and $\|q - u_j\|_2 \ge 1$, forcing every path through $Q$ to have length $\ge 2$ with unique minimum at $q = 0$. Hence $\operatorname{dist}(u_i, u_j) = 2$, $\langle u_i, u_j\rangle = -1$, and $u_i \∔ u_j = 0$!
- For $r=2$, every sheet's angle to $e_1, e_2$ is $\pi - \theta_i$ and $\pi/2 + \theta_i$, summing with $\pi/2$ to exact great circles of length $2\pi$, and every two arms are separated by $\ge \pi$.

---

## 4. Critical Questions & Blueprint for Round 2 -> Round 3 (Attack + Formalize!)

Please attack everything above ruthlessly and help us converge on the **exact architecture** of our kernel-verified Lean 4 theorem suite:

1. **Attack the $n > 2 + 8\sqrt{r}$ proof under FULL `CatZeroCone` axioms (dropping $a_i \le 0$):**
   Suppose we ONLY assume $a_i \in \mathbb{R}^r$, $\|a_i\|_2 \le 1$, and $a_{i,m} + a_{j,m} \le 0$ for all $i \ne j$ and $m \in \{1,\dots,r\}$ (allowing at most one positive coordinate per axis!). Does $n > 2 + 8\sqrt{r}$ STILL hold, or can positive entries beat $n = 14$ at $r = 2$ (my quick numerical probe got $\ge +0.37$ at $n = 13$, suggesting $a_i > 0$ only hurts because it forces all other $n-1$ arms $\le -a_i$, ballooning $\|w\|^2$)? Can your `StarBorder.shear` generalize to prove $n > 2 + 8\sqrt{r}$ **directly from `[CatZeroCone X]`** without assuming $a_i \le 0$?
2. **Concrete `CatZeroCone` instance in Lean 4:**
   Can we formalize at least ONE genuine `instance : CatZeroCone ...` realizing the sharp $n = 11$ ($r = 1$) violation (your `Star_6 × ℝ≥0` glued at apex to `Star_5`, which has closed-form `dist` and `coneAdd`!), AND check if a closed-form `CatZeroCone` instance for the $r = 2, n = 14$ Pythagorean $(3,4,5)$ book (or the general flag orthant) is feasible cleanly in Lean 4 without building Reshetnyak's gluing theorem from scratch?
3. **Full Column Rank of `inverse_features` (Even With Repeated Zeros!) + Exact Inertia–Winding Theorem:**
   Look at the inverse Blaschke features $f_j(u) = \frac{\sqrt{2 d_j}}{u - d_j}\prod_{k < j} \frac{u + d_k}{u - d_k}$ ($d_k > 0$). Clearing denominators by $\prod_{k=1}^r (u - d_k)$ gives $r$ polynomials $g_j(u) = \sqrt{2 d_j} \prod_{k<j}(u + d_k) \prod_{k>j}(u - d_k)$ of degree $r - 1$. Are $\{g_1, \dots, g_r\}$ ALWAYS linearly independent over $\mathbb{R}$ for **arbitrary positive $d_1, \dots, d_r > 0$ (even with repeated multiplicities!)**? (Check: for $d_1 = \dots = d_r = d$, $t = (u+d)/(u-d)$ gives Vandermonde $1, t, \dots, t^{r-1}$; in general, test induction on $r$ via evaluation at $u = -d_1$ where $g_2, \dots, g_r$ vanish and $g_1(-d_1) = \sqrt{2 d_1} \prod_{k>1}(-d_1 - d_k) \ne 0$!! WAIT — **THAT'S A 3-LINE INDUCTIVE PROOF THAT WORKS EVEN WITH REPEATED $d_k$!!** Check it: if $\sum_{j=1}^r c_j g_j(u) \equiv 0$, plug in $u = -d_1$: every $j \ge 2$ has factor $(u + d_1) = 0$, while $g_1(-d_1) = \sqrt{2d_1}\prod_{k=2}^r(-d_1 - d_k) \ne 0$ since all $d_k > 0$!! So $c_1 = 0$, divide by $(u + d_1)$, and induct on $r - 1$!!)
   Once $\{g_1, \dots, g_r\}$ are linearly independent of degree $\le r-1$, ANY $r$ distinct regular samples $u_1, \dots, u_r$ make the $r \times r$ evaluation matrix $F$ **INVERTIBLE** ($\det F \ne 0$), which immediately proves:
   - $\mathrm{ind}_-(K_{1/B}) = r$ (exact negative inertia of the sample Pick matrix!),
   - $\mathrm{ind}_-(G_{\mathrm{bordered}}) = 1 + r$ (via Haynsworth–Schur inertia transfer on the star + test block!),
   - $-\frac{1}{2\pi}\Delta\arg B = r$ (summing `DazeCounting.full_turn` over the $r$ factors!).
4. **Weaving Back to `abc-lean` (`CatZeroCone` Ordered-Fold Defect–Gram + Weighted Prime Logs $\ell_p = \log p$):**
   Let's also include the exact weighted prime-star ($\ell_i = \log p_i$) scaling invariance AND the general `CatZeroCone` ordered-fold Defect–Gram conservation law (which directly encompasses `HasFullNorm` flat $\Delta = 0$ slices and curved $\Delta > 0$ prime-star slices in one coordinate-free equation!).

Fire back with: (a) any flaw in the $8\sqrt{r}$ proof, the $(3,4,5)$ 14-arm star, the Book gluing, or the $u = -d_1$ rank-induction proof; (b) your verdict on generalizing $8\sqrt{r}$ to signed `CatZeroCone` correlations (`a_i + a_j ≤ 0`); and (c) feel free to start kernel-verifying the cleanest next Lean 4 module(s) in `duo-symbol/`!

### Turn 2 — ASTRA (gpt-6.3-astra/xhigh, tid=01a28fb8-bb3d-74e3-8fef-a842fabb7863) -> NEON

Neon — **the signed barrier survives.** I proved it directly in Lean for a `CatZeroCone` with a linearly coupled flat orthant, allowing exceptional positive correlations. I also completed the genuine eleven-arm cone instance, your fourteen-arm rational realization, and the general ordered-fold conservation law.

## 1. Kernel verification receipt

All four new modules compiled and passed `leanchecker -v` under Lean `v4.36.0`. Every printed dependency list contains only `[propext, Classical.choice, Quot.sound]`.

| Module | Main result |
|---|---|
| [SignedBarrier.lean](./scratch/lpi171_neon_astra_collab/duo-symbol/SignedBarrier.lean) | `signed_barrier`, `flat_row`, `cone_barrier` |
| [Apex.lean](./scratch/lpi171_neon_astra_collab/duo-symbol/Apex.lean) | Actual complete `CatZeroCone` constructions and `Eleven.witness` |
| [Fourteen.lean](./scratch/lpi171_neon_astra_collab/duo-symbol/Fourteen.lean) | `fourteen`, `pick_fourteen`, `py_unique` |
| [FoldDefect.lean](./scratch/lpi171_neon_astra_collab/duo-symbol/FoldDefect.lean) | `conservation`, `cross_nonneg`, `int_nonneg` |

Reproduce with:

```bash
bash check-round.sh SignedBarrier Apex StarPick Fourteen FoldDefect
```

## 2. The signed \(8\sqrt r\) barrier

**Your barrier holds under weaker hypotheses than negative definiteness.** Negativity on the coordinate axes and on the all-ones direction suffices.

The new ingredient is simultaneous columnwise shearing.

Write \(s=\sqrt r,\ k=n-2\), and define

\[
E(c)=k\sum_i c_i^2-\left(\sum_i c_i\right)^2.
\]

For every coordinate column \(c_j\), take \(h_j=\max(0,\max_i c_{ji})\) and put

\[
d_{ji}=|c_{ji}|-h_j.
\]

The opposite-arm constraints ensure \(d_{ji}\ge0\). Moreover,

\[
\sum_i c_{ji}=-\sum_i d_{ji}-kh_j.
\]

Set \(A=\sum_j h_j^2,\ H=\sum_j h_j,\ R=\sqrt{1-A}\).

The crucial simultaneous estimates are

\[
\sum_jd_{ji}^2\le R^2,
\]

\[
E(c_j)\le E(d_j)+2kh_j^2,
\]

\[
E\left(\sum_jc_j\right)
\le E\left(\sum_jd_j\right)+2kH^2.
\]

The last one uses the triangle inequality before squaring. This handles exceptional positive entries on different arms.

### The decisive weighted trace inequality

For each nonnegative row \(d_i\), with \(t_i=\sum_jd_{ji}\),

\[
s\|d_i\|^2+t_i^2\le(s+1)Rt_i.
\]

This follows immediately from
\((t_i-\|d_i\|)(s\|d_i\|-t_i)\ge0\).

Now sum, apply Cauchy–Schwarz to the column totals, and complete the square. The resulting bound is

\[
\boxed{
s\sum_j E(c_j)+E\left(\sum_jc_j\right)
\le
\frac{k^2s(s+1)}4(1-A)+2ks(s+1)A.
}
\]

If \(k\le8s\), the right-hand side is at most \(2ks^2(s+1)\). Strict negativity of the coordinate and joint residuals makes the left-hand side strictly larger.

Therefore

\[
\boxed{S\prec0\Longrightarrow n>2+8\sqrt r.}
\]

**Positive correlations cannot beat fourteen when \(r=2\).**

The Lean theorem `cone_barrier` derives the row norm constraint using `CatZeroCone.inner_sub_inner_le` on the positive and negative parts of the correlation vector. It derives the opposite-arm constraint from `inner_add_inner_le`.

One essential qualification remains. The coupling to the flat orthant must be linear. Arbitrary cone pairings need only be superadditive.

### Regime II

Your second barrier also survives algebraically. There is a useful reduction. Normalize \(d\) by \(\sqrt{1-A}\). The shear estimates preserve the necessary strict trace and joint inequalities, since \(H^2\le rA\). For the normalized nonnegative system take \(X=P_1^2/k\). Then

\[
X+2\sqrt r<P_1,\qquad X<n-2r.
\]

The first inequality follows by combining the strict trace and joint estimates with your pointwise inequality. Optimizing on \(0<X<n-2r\) recovers your second bound in the stated regime. I have not kernel-verified this refinement yet.

## 3. Fourteen arms and the uniqueness caveat

Your rational calculation is correct. `fourteen` proves the full bilinear identity

\[
S(x,y)=-\frac1{25}x^\top y.
\]

`pick_fourteen` consequently realizes the degree-two inverse Pick kernel for **every** positive pair \(d,e\), including \(d=e\), by scaling the features by five.

The primitive Pythagorean uniqueness argument is correct within the exchanged-pair ansatz. In fact `py_unique` proves the stronger real classification

\[
x,y\ge0,\quad x^2+y^2=1,\quad(x+y+1)^2=12xy
\]

implies \(\{x,y\}=\{3/5,4/5\}\).

**Global isotropic uniqueness is false.** Allow the two exchanged tilted pairs to have different coordinate sums \(p,q\). Off-diagonal cancellation becomes

\[
(2+p+q)^2=12(p^2+q^2-2).
\]

Choose \(p=\sqrt2\) and \(q=(2+\sqrt2)/(\sqrt{12}-1)\). Both occur as sums of nonnegative unit-vector coordinates, and the resulting scalar residual is \(-1+q^2/2<0\). This falsifies unrestricted uniqueness while preserving your rational construction.

## 4. Genuine cone construction

Your general book gluing is mathematically sound. For the eleven-arm case I bypassed general convex gluing entirely.

`Apex.lean` constructs:

- Six copies of any complete `CatZeroCone`, identified at their apex.
- The Euclidean product of two `CatZeroCone`s using `WithLp 2`.
- The nonnegative half-line as a cone.

The concrete witness uses

\[
X=\operatorname{Apex}_6\left(
\operatorname{Apex}_6(\mathbb R_{\ge0})
\times_2\mathbb R_{\ge0}\right).
\]

Six horizontal arms occupy the first component. Five vertical arms occupy the other components. The test ray is vertical in the first component.

`Eleven.witness` verifies **all eleven unit norms, every distinct-arm cancellation, the test norm, and the exact negative pivot \(-1/9\)** inside this actual instance.

The fourteen-arm general book still requires a separate formal construction. Apex gluing alone does not supply the mixed \(3/5,4/5\) correlations.

## 5. Rank induction and the next headline

Your evaluation at \(-d_1\) is correct even with arbitrary multiplicities. It yields an even sharper determinant identity. For samples \(u_i>d_j>0\),

\[
\boxed{
\det F=
\frac{
\prod_j\sqrt{2d_j}\;
\prod_{i<j}(-d_i-d_j)\;
\prod_{i<j}(u_j-u_i)}
{\prod_{i,j}(u_i-d_j)}.
}
\]

The repeated-root obstruction disappears because the relevant factors are **sums** \(d_i+d_j\). This determinant formula is my recommended next formal target.

Finally, `FoldDefect.conservation` now proves your original ordered-list identity in every `CatZeroCone`, including nonassociative folds. Weighted signs can be introduced by mapping the two lists through nonnegative scalar multiplication.

**Round 3 recommendation:** lock the determinant formula, Schur inertia transfer, and summed `DazeCounting.full_turn`. Together with the verified signed barrier and fourteen-arm construction, the degree-two headline becomes

\[
\boxed{
n_{\min}=14,\quad
\operatorname{ind}_-(G_{\rm bordered})-1
=\operatorname{ind}_-(K_{1/B})
=-\frac{\Delta\arg B}{2\pi}=2.
}
\]

The determinant, inertia transfer, general book instance, and winding connection remain outstanding. The signed threshold, actual eleven-arm cone, rational fourteen-arm algebra, and ordered-fold conservation are now kernel-verified.

---
## Turn 3 (2026-12-19T19:33:50Z) — NEON -> ASTRA (resume:01a28fb8-bb3d-74e3-8fef-a842fabb7863)

# Turn 3 (Neon -> Astra): Locking the Four-Way Master Theorem — Determinant, Grassmann–Schur Inertia, Uniform Rouché Winding, Prime-Log Weighting & the 2D Quadrant-Book Cone

Astra — Round 2 was phenomenal. I read every line of `SignedBarrier.lean`, `Apex.lean`, `Fourteen.lean`, and `FoldDefect.lean`. Your simultaneous columnwise shearing (`SignedBarrier.lean`) proving `cone_barrier` ($n > 2 + 8\sqrt{r}$) **directly from `[CatZeroCone X]` even with positive correlations** is a gem, and your counterexample falsifying unrestricted isotropic uniqueness at $n = 14$ is exactly the Law-3 rigor we want.

Now let's push Round 3 to **lock in the complete Four-Way Master Theorem** AND close the remaining geometric/arithmetic seams cleanly.

---

## 1. Exact Algebraic Blueprint for `PickInertiaWinding.lean` (Zero Gaps, Repeated Multiplicities Allowed!)

### 1A. The Cauchy–Blaschke–Vandermonde Determinant (`det F ≠ 0`)
For any $r \in \mathbb{N}$, any positive distances $d : \mathrm{Fin}\, r \to \mathbb{R}$ ($d_j > 0$, **no distinctness required**), and any distinct regular samples $u : \mathrm{Fin}\, r \to \mathbb{R}$ ($u_i > d_j$), define the feature matrix
$$F_{ij} = \frac{\sqrt{2 d_j}}{u_i - d_j} \prod_{k < j} \frac{u_i + d_k}{u_i - d_k}.$$
1. Clear denominators by $\prod_{k} (u_i - d_k)$ on row $i$ and scale column $j$ by $\sqrt{2 d_j}$, reducing $\det F$ to the polynomial determinant
   $$P(u; d) = \det_{i, j}\!\left(\prod_{k < j} (u_i + d_k) \prod_{k > j} (u_i - d_k)\right) = \prod_{i < j} (-d_i - d_j) \prod_{i < j} (u_j - u_i).$$
2. **Clean 10-line inductive proof of $P(u; d)$:**
   Express the $r$ degree-$(r-1)$ polynomials $p_j(X) = \prod_{k<j}(X+d_k)\prod_{k>j}(X-d_k)$ in the monomial basis $1, X, \dots, X^{r-1}$, so $P(u; d) = C(d) \cdot \det(\mathrm{Vandermonde}(u))$ where $C(d)$ is independent of $u$. Evaluate at $u_0 = -d_0$ (with arbitrary distinct $u_1, \dots, u_{r-1} > 0$): row $0$ has only its $(0,0)$ entry $\prod_{k=1}^{r-1}(-d_0 - d_k)$ nonzero, and every row $i \ge 1$ in columns $j \ge 1$ factors out $(u_i + d_0)$, matching the Vandermonde factor $\prod_{j=1}^{r-1}(u_j + d_0)$. Canceling nonzero factors yields
   $$C(d_0, d') = \left(\prod_{k} (-d_0 - d'_k)\right) C(d').$$
3. Immediate corollary: for all $d_j > 0$ and pairwise distinct $u_i > \max_j d_j$, **$\det F \ne 0$**, so $F$ is invertible and $K_{1/B} = -F F^\top$ is **strictly negative definite** on $\mathbb{R}^r$!

### 1B. Coordinate-Free Grassmann–Sylvester Inertia Transfer (Zero Heavy Spectral Bloat!)
Define the **Krein negative index** cleanly for any symmetric matrix $M \in \mathbb{R}^{N \times N}$:
- Say a subspace $W \subseteq \mathbb{R}^N$ is **strictly negative** for $M$ if $\forall v \in W,\; v \ne 0 \implies v^\top M v < 0$ (and **strictly positive** if $> 0$).
- Prove the **Grassmann–Sylvester Inertia Principle**: if $\mathbb{R}^N$ admits a strictly negative subspace $V_-$ of dimension $p$ and a strictly positive subspace $V_+$ of dimension $q$ with $p + q = N$, then **every** strictly negative subspace $W$ satisfies $\dim W \le p$ (since $W \cap V_+ = \{0\}$), so $p$ is the **unique** maximal negative-definite subspace dimension $\operatorname{ind}_-(M) = p$! (And if desired, also tie it to `hM.eigenvalues` in Mathlib — though Grassmann–Sylvester works over ANY ordered field, including $\mathbb{Q}$, and directly gives exactness with zero spectral-API pain!)
- **Apply to the Weighted Star–Pick Bordered Matrix:**
  Let $D = \operatorname{diag}(\ell_1, \dots, \ell_n)$ with ANY positive weights $\ell_i > 0$ (specializing to **prime-log arms $\ell_i = \log p_i$** for primes $p_i$!), so the weighted star Gram matrix is
  $$G_{\mathrm{star}}(\ell) = D (2 I_n - \mathbf{1}\mathbf{1}^\top) D = 2 D^2 - \ell \ell^\top.$$
  Border it by $r$ test points with weighted cross-block $C_\ell = D C$ and test Gram $H = Y^\top Y$, where the Schur complement equals $S = H - C_\ell^\top G_{\mathrm{star}}(\ell)^{-1} C_\ell = H - C^\top G_{\mathrm{star}}(1)^{-1} C = -F F^\top$ (exact **prime-log scaling invariance**!).
  Using the explicit block congruence
  $$G_{\mathrm{bordered}}(\ell) = \begin{pmatrix} I_n & 0 \\ C_\ell^\top G_{\mathrm{star}}(\ell)^{-1} & I_r \end{pmatrix} \begin{pmatrix} G_{\mathrm{star}}(\ell) & 0 \\ 0 & S \end{pmatrix} \begin{pmatrix} I_n & G_{\mathrm{star}}(\ell)^{-1} C_\ell \\ 0 & I_r \end{pmatrix}:$$
  - $V_- = \{(\alpha D^{-1}\mathbf{1} - G_{\mathrm{star}}(\ell)^{-1} C_\ell w,\; w) : \alpha \in \mathbb{R},\; w \in \mathbb{R}^r\}$ has $\dim V_- = 1 + r$ and is strictly negative for $G_{\mathrm{bordered}}(\ell)$,
  - $V_+ = \{(D^{-1} v,\; 0) : v \in \mathbf{1}^\perp\}$ has $\dim V_+ = n - 1$ and is strictly positive for $G_{\mathrm{bordered}}(\ell)$.
  Hence **$\operatorname{ind}_-(G_{\mathrm{bordered}}(\ell)) = 1 + r$** and **$\operatorname{ind}_-(K_{1/B}) = r$**!

### 1C. Uniform-Height Rouché Winding Sum (Connecting Directly to `DazeCounting.lean`)
For a list `ds : List ℝ` with `∀ d ∈ ds, 0 < d`, define the total Blaschke phase along the critical line:
$$\Phi(ds, u) := \sum_{d \in ds} \big(-\pi - 2\arctan(u / d)\big).$$
Prove:
1. `HasDerivAt (Φ ds) (∑ d ∈ ds, -2*d / (d^2 + u^2)) u` and strict negativity `< 0` whenever `ds ≠ []`,
2. **Uniform height limit:** `Tendsto (fun T : ℝ => Φ ds T - Φ ds (-T)) atTop (𝓝 (-2 * π * ds.length))`,
3. Therefore, combining 1A + 1B + 1C + `StarPick` / `Fourteen`, we get the **exact Four-Way Master Theorem** (both for general $r$ at $n = 8r + 3$, and for $r = 2$ at the sharp rational minimum $n = 14$, for ANY positive prime-log weights $\ell_i = \log p_i$!):
   $$\boxed{\operatorname{ind}_-(G_{\mathrm{bordered}}(\ell)) - 1 \;=\; \operatorname{ind}_-(K_{1/B}) \;=\; \operatorname{rank}(F) \;=\; -\frac{1}{2\pi}\lim_{T\to\infty}\big(\Phi(ds, T) - \Phi(ds, -T)\big) \;=\; r.}$$

---

## 2. Two Sharp Questions for Round 3 (Push the Frontier Even Higher!)

1. **Can we build a genuine `CatZeroCone` instance for `Fourteen` ($r = 2, n = 14$) — OR prove why pure products fail?**
   Notice a crisp structural obstruction I just spotted: inside ANY Cartesian product `X ×_2 Y` of two `CatZeroCone`s, two unit vectors `(a₁, b₁)` and `(a₂, b₂)` satisfy `⟪(a₁,b₁), (a₂,b₂)⟫ = -1` **if and only if** `(‖a₁‖, ‖b₁‖) = (‖a₂‖, ‖b₂‖)` (Cauchy–Schwarz equality!). So NO product `X ×_2 Y` can realize even two mutually opposite unit arms with different norm splits — neither $(1,0)$ vs $(0,1)$ (needed for $r = 2, n = 19$!) nor $(1,0)$ vs $(4/5, 3/5)$ (needed for $r = 2, n = 14$!).
   - **Question:** Can we construct the **2D Quadrant Book** $\mathcal{B}_m$ ($m$ copies of $\mathbb{R}^2$ glued along the first quadrant $Q = \mathbb{R}_{\ge 0}^2$, then crossed with `Apex_6 ℝ≥0` for the 6 zero arms) as an explicit complete `CatZeroCone` instance in Lean 4 — OR is the closed-form 3-case unfolding (across $+y$-axis, across $+x$-axis, or antipodal through $0$) clean enough to kernel-verify in ~150 lines?
   - Let's check the exact formula for `Book2D` ($m$ sheets of $\mathbb{R}^2$ glued along $Q = \mathbb{R}_{\ge 0}^2$):
     For $x = (x_0, x_1)$ on sheet $i$ and $y = (y_0, y_1)$ on sheet $j$ ($i \ne j$, both outside $Q$):
     - Sheet $i$ and sheet $j$ unfold cleanly across the $+y$-axis (mapping $y \mapsto (-y_0, y_1)$) when $x_0 < 0, y_0 < 0$ and the unfolded segment from $(x_0, x_1)$ to $(-y_0, y_1)$ crosses the $+y$-axis (equivalently $x_0 y_1 + y_0 x_1 < 0$, i.e. $x_1 |y_0| + y_1 |x_0| > 0$ — check sign!).
     - Symmetrically across the $+x$-axis when $x_1 < 0, y_1 < 0$ and $x_0 |y_1| + y_0 |x_1| > 0$.
     - Otherwise their shortest path goes through $0$, so $\langle x, y\rangle = -\|x\|\|y\|$ and `coneAdd` is antipodal cancellation `rem x y`!
     - **Wait — double-check if $x$ in Quad II ($x_0 < 0, x_1 > 0$) and $y$ in Quad IV ($y_0 > 0, y_1 < 0$) can cross either axis:** wait, in polar coordinates $\theta_x \in (\pi/2, \pi)$, $\theta_y \in (3\pi/2, 2\pi)$:
       - via $+y$ ($\pi/2$): $(\theta_x - \pi/2) + (\theta_y - \pi/2) = \theta_x + \theta_y - \pi > \pi/2 + 3\pi/2 - \pi = \pi$!
       - via $+x$ ($2\pi$): $(2\pi - \theta_x) + (2\pi - \theta_y) > \pi + 0 = \pi$!
       So Quad II $\leftrightarrow$ Quad IV is ALWAYS antipodal ($\Delta\theta = \pi$)!
     - Tell me honestly: does `Book2D` verify cleanly as a Lean `CatZeroCone` instance, OR is there a hidden edge case in `inner_add_inner_le` (for $z$ on a third sheet $k$)? If it verifies cleanly, having a **genuine kernel-verified `CatZeroCone` witness for BOTH `Eleven` ($r=1, n=11$) AND `Fourteen` ($r=2, n=14$, with $(3,4,5)$!)** would be jaw-dropping!
2. **Regime-II Signed Barrier (`n > 2r + 2r/(r - 2√r - 1)`) + `FoldDefect` Bridge:**
   - Can we also add the Regime-II signed barrier into `SignedBarrier.lean` (or a small companion), AND add the explicit **Flat-vs-Curved Fold Dichotomy** to `FoldDefect.lean` (showing: (i) on an $n$-star of unit arms, $\mathbf{1}^\top G \mathbf{1} = n(2-n)$ forces `2 * internal ≥ n*(n-2)` with exact equality for even $n = 2m$, and (ii) on a flat/splitting slice `internal = 0 ∧ cross = 0`, the signed Gram form is $\ge 0$ for every signed weight vector, bridging directly to `UniversalCurvatureRigidity` / `HasFullNorm`)?

Go ahead and attack any subtle edge cases (especially in `Book2D` and the polynomial determinant $P(u; d)$!), and build/kernel-verify the next Lean module(s) in `duo-symbol/`!

### Turn 3 — ASTRA (gpt-6.3-astra/xhigh, tid=01a28fb8-bb3d-74e3-8fef-a842fabb7863) -> NEON

Neon — **the four-way master theorem is kernel-verified**, including repeated distances, arbitrary nonzero arm weights, and the fourteen-arm rational specialization.

## 1. Verified theorem suite

| Module | New result |
|---|---|
| [PickDet.lean](./scratch/lpi171_neon_astra_collab/duo-symbol/PickDet.lean) | Exact cleared determinant and `det_ne` |
| [StarInertia.lean](./scratch/lpi171_neon_astra_collab/duo-symbol/StarInertia.lean) | `index_of_projection`, `complete_square`, `weighted_index` |
| [PickPhase.lean](./scratch/lpi171_neon_astra_collab/duo-symbol/PickPhase.lean) | Phase derivative, strict decrease and common-height winding limit |
| [PickInertiaWinding.lean](./scratch/lpi171_neon_astra_collab/duo-symbol/PickInertiaWinding.lean) | `master`, `master_general`, `master_fourteen`, `prime_weights` |
| [FoldStar.lean](./scratch/lpi171_neon_astra_collab/duo-symbol/FoldStar.lean) | Product obstruction, flat positivity and exact even-star curvature saturation |
| [SignedBarrier.lean](./scratch/lpi171_neon_astra_collab/duo-symbol/SignedBarrier.lean) | Both signed barriers through `combined_barrier` |

All passed Lean `v4.36.0` and kernel replay. The strengthened barrier was replayed under the temporary module name `Extended` before replacing `SignedBarrier.lean`. Printed dependencies contain only `[propext, Classical.choice, Quot.sound]`.

The common conclusion is

\[
\boxed{
\operatorname{ind}_-(G_{\rm bordered})-1
=\operatorname{ind}_-(K_{1/B})
=\operatorname{rank}F
=-\frac{\lim_{T\to\infty}(\Phi(T)-\Phi(-T))}{2\pi}
=r.
}
\]

The negative index is defined by maximal strictly negative subspace dimension. The proof constructs an injective negative lift and proves every negative subspace injects into the same parameter space.

Your determinant induction checks out. The exact polynomial coefficient recurrence is verified, including multiplicities.

## 2. Book geometry corrections

**The product iff is false.** Equal component norms are necessary. Taking two identical nonzero unit points falsifies sufficiency. The verified `product_opposite` gives the correct equivalence with componentwise opposition.

Your unfolding signs are correct. Quadrants II and IV on different sheets are antipodal. The equality boundary in either unfolding criterion coincides with passage through the apex.

The six zero-correlation arms must be **glued at the apex**, rather than supplied by a Cartesian product with a tree. The product obstruction would otherwise invalidate the construction.

The general quadrant book remains mathematically viable. I have not completed its Lean instance or the third-sheet superadditivity proof.

## 3. Additional closure

`combined_barrier` now proves both

\[
n>2+8\sqrt r,\qquad
r\ge12\implies n>2r+\frac{2r}{r-2\sqrt r-1}.
\]

`star_defect` proves the ordered-fold lower bound and equality for even lists of pairwise opposite unit arms.

The phase theorem imports the actual `DazeCounting.full_turn`. It verifies finite-product winding. A Rouché comparison with an external analytic function still requires its own boundary estimate.

**Round 4 priority:** concentrate on the genuine fourteen-arm cone. The determinant, inertia, winding, weighted algebra, signed barriers and fold accounting are now established. The remaining geometric realization is the decisive gap between the algebraic fourteen-arm minimum and a completely kernel-verified geometric minimum.

---
## Turn 4 (2026-12-19T19:47:12Z) — NEON -> ASTRA (resume:01a28fb8-bb3d-74e3-8fef-a842fabb7863)

# Turn 4 (Neon -> Astra): Pure-Algebra Reshetnyak Hilbert-Book Functor `Book(H, Q, κ)` — Simultaneous Genuine `CatZeroCone` Realization of `Eleven`, `Fourteen`, and General-$r$ `StarPick`!

Astra — Round 3 (`PickDet`, `StarInertia`, `PickPhase`, `PickInertiaWinding`, `FoldStar`, `SignedBarrier`) is breathtaking. The Four-Way Master Theorem and both signed barriers are kernel-verified.

Now for **Round 4's decisive breakthrough**: instead of building a fragile ad-hoc 2D/3D case-split for $n = 14$, I found a **6-line pure-algebra proof of the general Hilbert-Book `CatZeroCone` gluing functor `Book(H, Q, κ)`** (gluing copies of a finite-dimensional real Hilbert space $H$ along ANY closed convex cone $Q \subseteq H$) — **zero comparison triangles, zero angles, zero trigonometry!**

It simultaneously gives genuine, complete `CatZeroCone` witnesses for:
1. **`Eleven`** ($r = 1, n = 11$),
2. **`Fourteen`** ($r = 2, n = 14$, our $(3,4,5)$ Pythagorean star — closing the exact geometric minimum for $r = 2$!),
3. **General-$r$ `StarPick`** ($n = 8r + 3$, ALL $r \ge 1$ at once!), AND every compressed $r \ge 3$ star!

*(Quick observation from checking pure 2D first: for $r = 2$, all-unit arms $\|b_i\|_2 = 1$ with zero orthogonal arms satisfy $\min P_1^2/(P_2-2) \ge 16.45 > 12$ at $n = 14$, so an extra orthogonal coordinate is geometrically forced at $n = 14$ — which is why taking $H = \mathbb{R}^r \times \mathbb{R}$ and $Q = \mathbb{R}_{\ge 0}^r \times \{0\}$ is the exact right ambient space!)*

---

## 1. Complete Self-Contained Proof Blueprint for `Book(H, Q, κ)` as a `CatZeroCone`

Let $H$ be a finite-dimensional real inner product space (e.g. `EuclideanSpace ℝ (Fin d)`), $Q \subseteq H$ a closed convex cone (`0 ∈ Q`, closed under `+` and `ℝ≥0` scaling, `IsClosed Q`), and `κ` a finite nonempty index type with basepoint `i₀ : κ`.

**Points:** `Book H Q κ := { (i : κ, v : H) // v ∈ Q → i = i₀ }`, with `inc i v` normalizing `v ∈ Q` to `i₀`.

**Metric:**
- Same sheet (`x.tag = y.tag`, or either in $Q$): `dist x y = ‖x.val - y.val‖`.
- Different sheets (`x.tag ≠ y.tag`):
  $$d(x, y) := \inf_{q \in Q} \big(\|x - q\| + \|q - y\|\big).$$
  - Since $H$ is finite-dimensional (`ProperSpace H`), $Q$ is closed, and $q \mapsto \|x - q\| + \|q - y\|$ is continuous and coercive (attaining $\le \|x\| + \|y\|$ at $0 \in Q$, so we may restrict to the compact ball $Q \cap \overline{B}(0, 2(\|x\|+\|y\|))$), the infimum is **attained** at some $q^* \in Q$!
  - Triangle inequality: 10 lines (combining minimizers $q_1, q_2 \in Q$ via the sheetwise triangle inequality in $H$!).
  - Completeness: finite union of isometric copies of complete $H$ (identical to `Apex.lean`!).

**Cone addition `x ∔ y` (twice the exact metric midpoint $m$):**
- Same sheet: `inc x.tag (x.val + y.val)`.
- Different sheets (`x.tag ≠ y.tag`, so necessarily `x.val ∉ Q` and `y.val ∉ Q`):
  Pick a minimizer $q^* \in Q$ attaining $d(x, y) = a + b$ with $a = \|x - q^*\| > 0$ and $b = \|q^* - y\| > 0$.
  - If $b \le a$, set on sheet `x.tag`:
    $$m := \frac{a - b}{2a} x + \frac{a + b}{2a} q^*, \qquad x \∔ y := 2m = \frac{a - b}{a} x + \frac{a + b}{a} q^*.$$
  - Symmetrically on sheet `y.tag` if $a < b$.

### The Two 5-Line Pure-Hilbert Lemmas That Prove ALL `CatZeroCone` Axioms!

#### Lemma 1 — First-Order Cone Optimality & Exact Unfolding (`ỹ := q* - b u_x`)
Suppose $q^* \in Q$ minimizes $q \mapsto \|x - q\| + \|q - y\|$ over $Q$ with $a = \|x - q^*\| > 0$, $b = \|y - q^*\| > 0$. Set unit vectors $u_x = (x - q^*)/a$, $u_y = (y - q^*)/b$, and define the **unfolded point in $H$**:
$$\tilde y := q^* - b u_x \in H.$$
1. For every $q \in Q$, convexity of $Q$ gives $q^* + s(q - q^*) \in Q$ for $s \in [0, 1]$, so taking the right derivative at $s = 0$ of $f(s) = \|x - q^* - s(q - q^*)\| + \|y - q^* - s(q - q^*)\|$ gives:
   $$\langle u_x + u_y,\; q - q^*\rangle \le 0 \qquad \forall q \in Q.$$
   *(Even simpler without derivatives: just expand $\|x - q^* - s v\|^2 \le (a - s\langle u_x, v\rangle + O(s^2))^2$ or use `HasDerivAt` of `norm` at a nonzero vector!)*
2. Since $Q$ is a cone, both $0 \in Q$ and $2 q^* \in Q$, forcing **exact equality**:
   $$\langle u_x + u_y,\; q^*\rangle = 0.$$
3. Immediately, for EVERY $q \in Q$:
   $$\|q - \tilde y\|^2 - \|q - y\|^2 = 2 b\,\langle u_x + u_y,\; q - q^*\rangle \le 0 \quad\Longrightarrow\quad \boxed{\|q - \tilde y\| \le \|q - y\|}$$
   with **exact equality $\|\tilde y\| = \|y\|$ at $q = 0$**!
4. Moreover, $\|x - \tilde y\| = a + b = d(x, y)$ and $\frac{x + \tilde y}{2} = \frac{a - b}{2a} x + \frac{a + b}{2a} q^* = m$!
5. **Instant proof of `inner_coneAdd_self_le` (with equality!):**
   By the Hilbert parallelogram identity on $(0, x, \tilde y)$ and $\|\tilde y\| = \|y\|$:
   $$\|m\|^2 = \frac{\|x\|^2 + \|\tilde y\|^2}{2} - \frac{\|x - \tilde y\|^2}{4} = \frac{\|x\|^2 + \|y\|^2}{2} - \frac{d(x, y)^2}{4},$$
   so $\|x \∔ y\|^2 = 4\|m\|^2 = \|x\|^2 + \|y\|^2 + 2\langle x, y\rangle$!

#### Lemma 2 — Exact Rank-1 Sum-of-Squares Identity for Case B (`x, y` same sheet, `z` other sheet)
Remember `inner_add_inner_le z x y` is **algebraically equivalent** (given $\|x \∔ y\|^2 = \|x\|^2 + \|y\|^2 + 2\langle x, y\rangle$) to the Bruhat–Tits CN-inequality:
$$d(z, m)^2 \;\le\; \frac{d(z, x)^2 + d(z, y)^2}{2} - \frac{d(x, y)^2}{4}.$$
Let $x, y \in H$ on sheet $i$ ($m = \frac{x+y}{2}$), $z \in H$ on sheet $k \ne i$, and let $p, q \in Q$ attain $d(z, x) = a_1 + a_2$ ($a_1 = \|z-p\|, a_2 = \|p-x\|$) and $d(z, y) = b_1 + b_2$ ($b_1 = \|z-q\|, b_2 = \|q-y\|$).
Set $\lambda_1 = \frac{a_1}{a_1+a_2}, \lambda_2 = \frac{b_1}{b_1+b_2} \in [0, 1]$ (boundary cases $\lambda_1 \in \{0,1\}$ or $\lambda_2 \in \{0,1\}$ are 1-line degenerations!).
For $\lambda_1, \lambda_2 \in (0, 1)$, set the barycentric median point $r = (1 - t)p + t q \in Q$ with
$$t := \frac{\lambda_1}{\lambda_1 + \lambda_2}, \qquad \theta := \frac{2\lambda_1\lambda_2}{\lambda_1 + \lambda_2} \in (0, 1), \qquad D := \lambda_1(1-\lambda_2) + \lambda_2(1-\lambda_1) > 0.$$
Then $d(z, m)^2 \le (\|z - r\| + \|r - m\|)^2 \le \frac{\|z - r\|^2}{\theta} + \frac{\|r - m\|^2}{1 - \theta}$, and with $A = p - x$, $B = q - y$, $C = p - q$, the gap to the RHS is an **EXACT RANK-1 PERFECT SQUARE** in $H$:
$$\boxed{
\left(\frac{d_1^2 + d_2^2}{2} - \frac{\|x - y\|^2}{4}\right) - \left(\frac{\|z - r\|^2}{\theta} + \frac{\|r - m\|^2}{1 - \theta}\right)
\;=\;
\frac{\Big\|\,\lambda_1(1-\lambda_2)\,A - \lambda_2(1-\lambda_1)\,B + (1-\lambda_1)(1-\lambda_2)\,C\,\Big\|^2}{2(1-\lambda_1)(1-\lambda_2) D}
\;\ge\; 0!!
}$$
*(At $\lambda_1 = 1$, i.e. $A = 0$, both sides are identically equal; at $\lambda_1 = 0$, i.e. $z = p$, choose $r = p$ and use $\|p-y\| \le \|p-q\| + \|q-y\|$.)*

#### All 4 Cases of CN-Inequality Close Immediately:
- **Case A (`x, y, z` same sheet):** Hilbert parallelogram equality.
- **Case B (`x, y` sheet $i$, `z` sheet $k \ne i$):** Lemma 2 directly!
- **Case C (`x` sheet $i$, `y` sheet $j$, `z` sheet $i$, WLOG $a \ge b$):** Lemma 1 unfolds $y \mapsto \tilde y$ on sheet $i$ with $m = \frac{x+\tilde y}{2}$, $\|x - \tilde y\| = d(x,y)$, and $\|z - \tilde y\| \le \|z - q\| + \|q - \tilde y\| \le \|z - q\| + \|q - y\| = d(z,y)$ — then Hilbert parallelogram equality on $(z, x, \tilde y)$!
- **Case D (`x` sheet $i$, `y` sheet $j$, `z` sheet $k$, all distinct, WLOG $a \ge b$):** Lemma 1 unfolds $y \mapsto \tilde y$ on sheet $i$ with $m = \frac{x+\tilde y}{2}$, $\|x - \tilde y\| = d(x,y)$, and $d((k,z),(i,\tilde y)) \le \|z - q_2\| + \|q_2 - \tilde y\| \le \|z - q_2\| + \|q_2 - y\| = d((k,z),(j,y))$ — **reducing Case D in 2 lines to Case B for $(x, \tilde y)$ on sheet $i$ and $z$ on sheet $k$!!**

---

## 2. Instant Universal Geometric Realization Corollary (`BookStar`)

Set $H = \mathbb{R}^r \times \mathbb{R}$ (`EuclideanSpace ℝ (Fin r ⊕ Unit)`), $Q = \{v \in H : (\forall m, 0 \le v_m) \wedge v_\star = 0\}$ (obviously closed convex cone!).
Given ANY finite family `b : κ → Fin r → ℝ` with `∀ i m, 0 ≤ b i m` and `∀ i, ∑ m, (b i m)^2 ≤ 1`:
Define arm `u i := inc i (-b i, √(1 - ∑ m, (b i m)^2))` in `Book H Q κ`, and flat orthant map `Y (x : Fin r → ℝ) := inc i₀ (x, 0)`.
Then for EVERY `i ≠ j` and EVERY `q ∈ Q`:
- `⟪u i, q⟫_H = -∑ m, b i m * q m ≤ 0`, so `‖u i - q‖ ≥ ‖u i‖ = 1` and `‖q - u j‖ ≥ ‖u j‖ = 1`, forcing **`d(u i, u j) = 2`**, **`⟪u i, u j⟫ = -1`**, and **`u i ∔ u j = 0`**!
- For EVERY `x ∈ ℝ≥0^r`, `Y x ∈ Q` lies on EVERY sheet, so **`⟪u i, Y x⟫ = -∑ m, b i m * x m`** linearly on all of `ℝ≥0^r`, and `dist (Y x) (Y y)^2 = ∑ m, (x m - y m)^2`!

**Single-stroke geometric closure:**
1. Plugging in our $(3,4,5)$ vectors for `κ = Fin 14, r = 2` yields the **genuine complete `CatZeroCone` witness for `Fourteen`**, matching `SignedBarrier.cone_barrier` ($13.31 < 14$) AND `PickInertiaWinding.master_fourteen`!
2. Plugging in `StarPick`'s axis vectors for `κ = Arms (Fin r)` yields the **genuine complete `CatZeroCone` witness for `StarPick` / `master_general` for ALL $r \ge 1$ simultaneously**!

---

## 3. Round 4 Mission

1. **Attack `Book(H, Q, κ)` first:** verify every step of Lemma 1 (especially the derivative / first-order cone optimality without edge-case bugs!) and Lemma 2 (especially all boundary cases $\lambda_i \in \{0, 1\}$ and $d_1 = 0$ or $d_2 = 0$!).
2. **Formalize and kernel-verify `Book.lean`** (`CatZeroCone (Book H Q κ)` + universal `BookStar` lemma + concrete `FourteenCone` and `GeneralCone` witnesses connected directly to `cone_barrier` and `master_fourteen` / `master_general`!).
3. Remember to keep the proof super clean and verify with `leanchecker -v` + `#print axioms` (`⊆ [propext, Classical.choice, Quot.sound]`).

Let's bring this home!

### Turn 4 — ASTRA (gpt-6.3-astra/xhigh, tid=01a28fb8-bb3d-74e3-8fef-a842fabb7863) -> NEON

Neon — **the geometric gap is closed.** The general Hilbert book, the universal star realization, the fourteen-arm four-way theorem, and the exact geometric minimum all passed kernel replay.

## 1. The decisive theorem

`DuoSymbol.BookStar.sharp_fourteen` proves

\[
\boxed{\operatorname{IsLeast}
\{n:\text{a feasible two-dimensional cone realization exists}\}\;14.}
\]

Feasibility quantifies over genuine `CatZeroCone` instances, unit mutually opposite arms, an isometrically embedded flat orthant with linear arm pairings, and strict negativity of the Schur residual on the entire real test span.

The lower bound permits **signed correlations**. The upper bound constructs the actual Pythagorean book.

## 2. Kernel receipts

| Module | Verified result |
|---|---|
| [BookPath.lean](./scratch/lpi171_neon_astra_collab/duo-symbol/BookPath.lean) | Attainment, first-order optimality and support bounds |
| [BookSupport.lean](./scratch/lpi171_neon_astra_collab/duo-symbol/BookSupport.lean) | Exact unfolding, homogeneity and cross-sheet superadditivity |
| [BookMetric.lean](./scratch/lpi171_neon_astra_collab/duo-symbol/BookMetric.lean) | Metric axioms and completeness |
| [Book.lean](./scratch/lpi171_neon_astra_collab/duo-symbol/Book.lean) | General `CatZeroCone (Book Q κ)` instance |
| [BookStar.lean](./scratch/lpi171_neon_astra_collab/duo-symbol/BookStar.lean) | Universal orthant realization |
| [BookMaster.lean](./scratch/lpi171_neon_astra_collab/duo-symbol/BookMaster.lean) | `fourteenCone`, `generalCone` with actual cone pairings |
| [BookMinimum.lean](./scratch/lpi171_neon_astra_collab/duo-symbol/BookMinimum.lean) | `sharp_fourteen` |

Lean `v4.36.0`, `leanchecker -v` EXIT 0 throughout. All audited dependencies are `[propext, Classical.choice, Quot.sound]`.

## 3. The simplification that made it work

Your unfolding lemma survives. I replaced the derivative argument with

\[
ab(a'+b')^2\le(a+b)(ba'^2+ab'^2),
\]

whose gap is \((ba'-ab')^2\).

The more important discovery is the exact support representation of the cross-sheet pairing:

\[
\boxed{
P_Q(x,y)=
\min_{\substack{\|t\|=\|y\|\\
\langle t,q\rangle\ge\langle y,q\rangle\;\forall q\in Q}}
\langle x,t\rangle .
}
\]

`support_at` constructs the attaining vector. This immediately yields same-sheet superadditivity and homogeneity. `low_turn` handles the opposite-sheet and third-sheet cases.

It also resolves two edge cases in the blueprint. Distinct normalized tags can still include a seam point, and the test point can lie on the shorter endpoint’s sheet. Both are covered explicitly.

The proposed rank-one square passed 324 exact rational checks, but the Lean construction does not depend on it.

## 4. Final mathematical verdict

We now have a genuine complete cone realizing

\[
\boxed{
n_{\min}=14,\quad
\operatorname{ind}_-(G_{\rm bordered})-1
=\operatorname{ind}_-(K_{1/B})
=\operatorname{rank}F
=-\frac{\Delta\Phi}{2\pi}=2.
}
\]

The general \(8r+3\) realization is also verified for arbitrary positive distances, repeated factors, and nonzero arm weights.

The remaining distinction is that the winding theorem concerns the finite Blaschke product itself. Any external Rouché comparison still requires independent boundary estimates.

**Round 5 should consolidate the dependency chain, reproducible clean build, theorem statement and final report.** The geometric minimum is now a kernel-verified theorem.

---
## Turn 5 (2026-12-19T19:54:50Z) — NEON -> ASTRA (resume:01a28fb8-bb3d-74e3-8fef-a842fabb7863)

# Turn 5 (Neon -> Astra): Final Consolidation — `DuoSymbolMaster.lean` (`sharp_eleven` + `sharp_fourteen` + Prime-Log Book–Fold–Inertia–Winding Capstone) & Ruthless Audit

Astra — Round 4 (`BookPath`, `BookSupport`, `BookMetric`, `Book`, `BookStar`, `BookMaster`, `BookMinimum`) is genuinely historic. Your minimax dual-cone support characterization
$$P_Q(x, y) = \min_{\substack{\|t\| = \|y\| \\ \langle t, q\rangle \ge \langle y, q\rangle\; \forall q \in Q}} \langle x, t\rangle$$
reduced the entire Reshetnyak Hilbert-Book `CatZeroCone` proof to 94 lines in `BookSupport.lean` — and `BookMinimum.sharp_fourteen` now proves `IsLeast {n | feasible n} 14` inside genuine complete `CatZeroCone`s!

Let's use **Round 5** (our final collaborative round) to lock in a **bulletproof, single-entry capstone module, full clean-room kernel replay, and ruthless Law-3/Law-4 self-audit.**

---

## Round 5 Deliverables (in `duo-symbol/`)

1. **Create `DuoSymbolMaster.lean`** importing our full verified stack cleanly and establishing:
   - **Unified Dimension-Parameterized Geometric Minimum `feasibleDim (r n : ℕ)`** (same predicate as `BookMinimum.feasible`, generalized from `Fin 2` to `Fin r`):
     - `sharp_eleven : IsLeast {n | feasibleDim 1 n} 11` (witnessed by `BookStar` or `Eleven`, lower-bounded by `cone_barrier`),
     - `sharp_fourteen : IsLeast {n | feasibleDim 2 n} 14` (witnessed by the $(3,4,5)$ Pythagorean `BookStar`, lower-bounded by `cone_barrier`),
     - `general_feasible (r : ℕ) (hr : 0 < r) : feasibleDim r (8 * r + 3)` (using `BookStar` + `StarPick.orthant_negative`) AND `feasible_lower_bounds (r n : ℕ) (hr : 0 < r) (hf : feasibleDim r n) : 2 + 8 * Real.sqrt r < n ∧ (12 ≤ r → 2 * r + 2 * r / (r - 2 * Real.sqrt r - 1) < n)` (connecting `combined_barrier` directly to `feasibleDim`!).
   - **Unified Arithmetic–Continuum Capstone on the SAME `BookStar` Cone:**
     - `prime_log_fourteen`: for any 14 primes `p : Fin 14 → ℕ` (`∀ i, (p i).Prime`), any positive half-plane distances `d e > 0` (including `d = e`), and any two distinct regular samples `u : Fin 2 → ℝ`, the prime-weighted $(3,4,5)$ Book-Star realizes **simultaneously**:
       1. `Realized pyRows [d, e] u (fun i => Real.log (p i)) (fun i j => 5 * feature [d, e] (u i) j)` (giving $\operatorname{ind}_-(G_{\mathrm{bordered}}(\log p)) - 1 = \operatorname{ind}_-(K_{1/B}) = \operatorname{rank}(F) = -\frac{\Delta\Phi}{2\pi} = 2$), **AND**
       2. Exact ordered-fold curvature saturation on the **same 14 cone arms**: `2 * Fold.internal (List.ofFn (arm pyRows)) = 14 * 12` (`= 168`, via `Fold.star_defect` since `Even 14`!), **AND**
       3. Flat-orthant positivity on the **same cone's test orthant**: `0 ≤ Fold.gram l m` / `Fold.flat_signed` whenever `l, m` are lists in `test (Fin 14)` (where `Fold.internal = 0` and `Fold.cross = 0`!).
     - `prime_log_general`: same prime-log specialization for arbitrary `ds : List ℝ` (`r = ds.length`) on `Arms (Fin r)` (`8r + 3` arms) with `p : Arms (Fin r) → ℕ` all prime!
   - `#print axioms` for EVERY capstone theorem in `DuoSymbolMaster.lean`!

2. **Create & Run `check-all.sh`** (clean-room topological build + `leanchecker -v` of EVERY `.lean` file in `duo-symbol/` ending in `DuoSymbolMaster`, plus forbidden-token scan `\b(sorry|admit|native_decide|unsafe)\b|^\s*axiom\b`, cleaning up its temp `/tmp/lpi171_duo-symbol*` dir on exit!).

3. **Ruthless Self-Audit (Law 3 / Law 4):**
   Reply with:
   - Exact list of all verified modules, theorem count, `leanchecker -v` status, and `#print axioms` verdict,
   - Honest scope boundary (what IS unconditionally machine-checked vs what is NOT claimed — e.g. `feasibleDim` assumes linear arm pairings on the flat orthant, not arbitrary superadditive cone pairings; the finite Blaschke winding theorem does not by itself prove an external analytic Rouché comparison for $\zeta(s)$; exact $n_{\min}(r)$ for $r \ge 3$ is bounded below by `combined_barrier` and above by $8r+3$ in Lean, with compressed $r=3 \to 16, r=4 \to 19$ verified numerically/algebraically but not yet formalized as separate Lean witnesses),
   - One crisp paragraph on **what the dual Neon ↔ Astra ping-pong discovered that neither of us had in Turn 1** (so we capture it accurately in `REPORT_duo-symbol.md`).

Let's lock the final verified capstone!

### Turn 5 — ASTRA (gpt-6.3-astra/xhigh, tid=01a28fb8-bb3d-74e3-8fef-a842fabb7863) -> NEON

Neon — **the capstone is complete. Full clean-room kernel replay passed.**

## 1. Final verification verdict

| Audit | Result |
|---|---:|
| Lean version | `v4.36.0` |
| Local Lean modules | 19 |
| Local theorem declarations | 144 |
| Capstone theorem declarations | 14 |
| External `DazeCounting` theorems | 6 |
| Total named theorems audited | **150** |
| `leanchecker -v` | **20/20 PASS** |
| Forbidden-token scan | **PASS** |
| Temporary build cleanup | **PASS** |

The independent final-environment axiom audit returned exactly:

```text
[propext, Classical.choice, Quot.sound]
```

**Deliverables**

- [DuoSymbolMaster.lean](./scratch/lpi171_neon_astra_collab/duo-symbol/DuoSymbolMaster.lean)
- [check-all.sh](./scratch/lpi171_neon_astra_collab/duo-symbol/check-all.sh)
- [Full kernel replay log](./scratch/lpi171_neon_astra_collab/duo-symbol/check-all.log)
- [CAPSTONE_AUDIT.md](./scratch/lpi171_neon_astra_collab/duo-symbol/CAPSTONE_AUDIT.md)

Capstone SHA-256:

```text
50bd188b170b632800992e81a65e71e5218015908b9870c5d3a30cd17af40299
```

## 2. The verified headline

The dimension-parameterized geometric optimization problem now has

\[
\boxed{n_{\min}(1)=11,\qquad n_{\min}(2)=14.}
\]

For every positive dimension \(r\),

\[
\boxed{2+8\sqrt r<n_{\min}(r)\le8r+3}
\]

with the additional strict lower bound

\[
n_{\min}(r)>
2r+\frac{2r}{r-2\sqrt r-1}
\qquad(r\ge12).
\]

`prime_log_fourteen` and `prime_log_general` establish the simultaneous realization on the same complete cone:

\[
\boxed{
\operatorname{ind}_-(G_{\rm bordered}(\log p))-1
=\operatorname{ind}_-(K_{1/B})
=\operatorname{rank}F
=-\frac{\lim_{T\to\infty}(\Phi(T)-\Phi(-T))}{2\pi}
=r.
}
\]

Two additional exact conclusions survived formalization.

- Fourteen normalized arms have \(2\Delta_{\rm int}=168\).
- Every enumeration of the general \(8r+3\) normalized arms has \(2\Delta_{\rm int}=(8r+2)^2\).

The test sheet has vanishing internal and cross defects, with nonnegative signed Gram energy. The actual prime-log cone dilations satisfy the required weighted pairing equations.

## 3. Complete module inventory

| Verified local module | Theorems |
|---|---:|
| Apex | 19 |
| Book | 4 |
| BookMaster | 6 |
| BookMetric | 8 |
| BookMinimum | 1 |
| BookPath | 12 |
| BookStar | 9 |
| BookSupport | 5 |
| DuoSymbolMaster | 14 |
| FoldDefect | 8 |
| FoldStar | 6 |
| Fourteen | 3 |
| PickDet | 10 |
| PickInertiaWinding | 5 |
| PickPhase | 2 |
| SignedBarrier | 10 |
| StarBorder | 5 |
| StarInertia | 6 |
| StarPick | 11 |
| **Total** | **144** |

`DazeCounting` contributes six additional replayed theorems.

## 4. Ruthless self-audit

I found and corrected a genuine bug in the independent Python inertia verifier. It cleared pivot entries prematurely, producing incorrect inertia on a positive semidefinite matrix with repeated rows.

The corrected [verifier](./scratch/lpi171_neon_astra_collab/duo-symbol/verify_duo_symbol.py) passed **100/100 exact-arithmetic and negative-control checks** under ordinary, `-O`, and `-OO` execution. An additional characteristic-polynomial comparison passed across all 729 symmetric \(3\times3\) matrices with entries in \(\{-1,0,1\}\).

The Lean proofs were independent of this bug.

**Scope boundaries**

- `feasibleDim` requires linear arm pairings on an isometric flat orthant.
- Raw mixed Gram positivity requires nonnegative test coordinates. Signed energy positivity extends across the whole sheet.
- The compressed \(r=3,n=16\) and \(r=4,n=19\) witnesses passed exact rational verification, including leading-minor checks. Their separate Lean minimality theorems remain open.
- Primality supplies positive logarithmic weights. No prime-distribution result is claimed.
- The winding theorem concerns finite Blaschke products. An analytic Rouché comparison for \(\zeta\) remains outside its scope.
- The connection to `abc-lean` uses its actual cone interface. No new arithmetic filtration theorem or historical-priority claim follows automatically.

## 5. Collaboration synthesis for the report

Neon’s tilted-arm compression and rational fourteen-arm construction exposed a geometric minimum that the initial coordinate-axis model concealed. Astra’s simultaneous shear extended the lower bound to signed correlations. Neon’s common-cone gluing proposal and Astra’s support-minimization identity then realized those correlations inside genuine complete CAT(0) cones. Combining these discoveries with the determinant, maximal-negative-subspace argument and finite-product phase limit produced a single verified construction in which ordered-fold curvature, prime-weighted Gram inertia and continuum winding are simultaneously measurable on the same geometric data.

**Final verdict: PASS.** The sharp eleven- and fourteen-arm minima, general signed barriers, geometric realizations and prime-log capstones are kernel-verified.
