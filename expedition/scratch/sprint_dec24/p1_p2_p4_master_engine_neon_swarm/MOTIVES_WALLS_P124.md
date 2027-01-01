# Graded Primitive Coercivity, Tensor-Rank Obstructions, and Exact Sharpness Walls

This report strengthens the motives, Hodge-Riemann coercivity, and tensor-rank face of the shared `P1 + P2 + P4` engine (`P124System` and `HierBlock`). It also maps three exact sharpness walls where finite monotonicity, linear round count, or dissipative decay cannot collapse a problem without strictly stronger axioms.

Every numerical witness, counter-model, ordinal trace, and CNF run below is checked by exact integer and rational arithmetic in `verify_motives_walls_p124.py` (4,796 exact checks, zero floating-point values, three-mode byte-identical output).

| Result | Classification | Exact Scope and Witness |
|---|---|---|
| Two-stage `HierBlock` coercivity (both signs) | `UNCONDITIONAL_ALGEBRAIC` | Exact two-stage square identity; 3x3 tilt (`t=0, 1/4, 1/3, 1/2`), 5x5 negative/positive witnesses, Hessian floor `3/5` |
| Graded Lefschetz converse and defect duality | `EXACT_ISOMORPHISM` | Degree-4 algebra with weights `(3, -1, -1)`; bordered price profile `(2, 1, 0)` (price 4 vs 8); radical gap `n_0` |
| Zero-clause tensor-rank wall | `EXACT_OBSTRUCTION` | Slice pencil gap `3 > 2`; exact product floor `mnp` (`8 > 7`); conjugation error `2n(n+1)` at rank 7; binary64 flip |
| Wall 1: Signed-tree unfoldings (`arXiv:2612.47880v1`) | `NO_FORCED_LINK` (Proof-Theoretic Wall) | Local drop in `omega^2`, adaptive threshold `k >= |y|` exact to 1; 144 `Gamma_0` and 64 `vartheta Omega^omega` pairs |
| Wall 2: Davis-Putnam blowup (`10.5281/zenodo.25848114`) | `EXACT_OBSTRUCTION` (Complexity Wall) | Zero-axiom `decide_iff` on 120 CNFs; `envM` 168 digits on 4 clauses; `Phi_k` hits `2^k` prime implicates; `PHP` wall |
| Wall 3: Frobenius similitude vs dissipation (`P5`) | `NO_FORCED_LINK` (Reversibility Wall) | Separates normal `F_+`, trace-matching Jordan `F_-`, reversible halving `x/2`, and viscous shear `2^(-k^2)` |

All matrices, forms, and weights are rational over $\mathbb{Q}$ unless stated otherwise, and we write $B[v] = B(v, v)$. Global conjectures (Hodge, Tate, Riemann, Navier-Stokes blow-up, and P versus NP) are not decided here; every theorem is stated at its exact algebraic, combinatorial, or proof-theoretic scope.

## 1. Graded Multi-Block Primitive Coercivity (`P1 + P2 + P4`)

### 1.1 Two-stage `HierBlock` composition and sign dichotomy

The single-block elimination structure `Block E P` in `MotivicCoercivityRealizationBridge.lean` handles one eliminated subspace $E$ and one retained subspace $P$. To cover multi-stage negative elimination (Hodge-Riemann strings and Navier-Stokes Stage-13 slicing) alongside positive-definite block conditioning (Gaussian and spin-glass Hessians), split $V = E_1 \oplus E_2 \oplus P$ with symmetric form

$$
Q = \begin{pmatrix} B_{11} & B_{12} & T_1 \\ B_{12}^t & B_{22} & T_2 \\ T_1^t & T_2^t & D \end{pmatrix}.
$$

Assume $B_{11}$ is nonsingular and form the Stage-1 Schur blocks on $E_2 \oplus P$:

$$
B_{22}^{(1)} = B_{22} - B_{12}^t B_{11}^{-1} B_{12},\qquad
T_2^{(1)} = T_2 - B_{12}^t B_{11}^{-1} T_1,\qquad
D^{(1)} = D - T_1^t B_{11}^{-1} T_1.
$$

Assume $B_{22}^{(1)}$ is nonsingular and form the Stage-2 Schur complement on $P$:

$$
S^{(2)} = D^{(1)} - (T_2^{(1)})^t (B_{22}^{(1)})^{-1} T_2^{(1)}.
$$

The unique $Q$-orthogonal lift of $p \in P$ is given recursively by

$$
x_2^*(p) = -(B_{22}^{(1)})^{-1} T_2^{(1)} p,\qquad
x_1^*(p) = -B_{11}^{-1}\big(T_1 p + B_{12} x_2^*(p)\big).
$$

**Theorem 1 (Two-Stage `HierBlock` Square Identity and Sign Dichotomy).** For any competing rational lift $(H_1 p, H_2 p)$ of $p \in P$, set $e_2 = H_2 p - x_2^*(p)$ and $e_1 = H_1 p + B_{11}^{-1}(T_1 p + B_{12} H_2 p)$. Then

$$
Q[H_1 p, H_2 p, p] = S^{(2)}[p] + B_{11}[e_1] + B_{22}^{(1)}[e_2].
$$

Two opposite monotonicities follow from the pivot signs.

1. **Indefinite elimination ($B_{11} < 0$ and $B_{22}^{(1)} < 0$, Hodge-Riemann and Stage-13 slicing).** The orthogonal lift $(x_1^*, x_2^*)$ is the unique strict maximiser on each fibre over $p$. Peeling negative blocks raises the Schur form monotonically: $D \preceq D^{(1)} \preceq S^{(2)}$, with positive semidefinite increments at each stage.

A competing slice $(H_1, H_2)$ is strictly positive on $P \setminus \{0\}$ if and only if total misalignment loss stays strictly inside the Stage-2 Schur budget:

$$
(-B_{11})[e_1] + (-B_{22}^{(1)})[e_2] < S^{(2)}[p] \qquad (\forall p \ne 0).
$$

2. **Definite elimination ($B_{11} > 0$ and $B_{22}^{(1)} > 0$, Hessian and Gaussian conditioning).** The orthogonal lift is the unique strict minimiser on each fibre, and the Schur form decreases monotonically: $S^{(2)} \preceq D^{(1)} \preceq D$. Positivity of $S^{(2)}$ certifies global positivity of $Q$ on all of $E_1 \oplus E_2 \oplus P$.

When $B_{\mathrm{sub}} \succeq \alpha I$, $S^{(2)} \succeq \beta I$, and $\|N\|_{\mathrm{op}}^2 \le \tau$ for the coupled solver $N$, the ambient form obeys the dimension-free rational floor

$$
Q \succeq \gamma_{\mathrm{Sch}} I,\qquad \gamma_{\mathrm{Sch}} = \frac{\alpha\beta}{\alpha + \beta + \alpha\tau} > 0.
$$

*Proof.* Complete the square in $x_1$ by factoring out $B_{11}[x_1 + B_{11}^{-1}(T_1 p + B_{12} x_2)]$, leaving the Stage-1 form $(B_{22}^{(1)}, T_2^{(1)}, D^{(1)})$ on $(x_2, p)$. Complete the square in $x_2$ to leave $S^{(2)}[p]$. Setting $x_1 = H_1 p$ and $x_2 = H_2 p$ yields the identity and both sign chains.

For the definite floor, write $Q[x, p] = B_{\mathrm{sub}}[x + Np] + S^{(2)}[p] \ge \alpha\|x + Np\|^2 + \beta\|p\|^2$. Applying $\|x\|^2 \le (1 + t^{-1})\|x + Np\|^2 + (1 + t)\|Np\|^2$ at the optimal rational value $t = \beta / (\alpha(1 + \tau))$ yields $\gamma_{\mathrm{Sch}}$.

### 1.2 Exact `P124System` instantiation and numerical witnesses

Theorem 1 plugs directly into the unified `P124System` interface `(dist, obs, budget, omega, gamma, eps)` of `P124MasterEngine.lean`. Given grades $r \in \{0, \dots, m\}$ with positive rational weights $\omega_r > 0$ (`P1`), define for a difference vector $u$ with retained projections $p_r$:

$$
\mathrm{dist}(u) = \sum_r \omega_r \|p_r\|_r^2,\qquad
\mathrm{obs}(u) = \sum_r \omega_r S_r^{(2)}[p_r],\qquad
\mathrm{budget}(u) = \sum_r \omega_r Q_r[H_{1,r} p_r, H_{2,r} p_r, p_r].
$$

When each grade obeys $S_r^{(2)}[p_r] \ge \gamma \|p_r\|_r^2$ (`P2`) and misalignment stays within $(-B_{11,r})[e_{1,r}] + (-B_{22,r}^{(1)})[e_{2,r}] \le \varepsilon \|p_r\|_r^2$ (`P4`), the two-stage identity gives $\mathrm{obs}(u) \le \mathrm{budget}(u) + \varepsilon\,\mathrm{dist}(u)$ and hence

$$
(\omega \gamma - \varepsilon)\,\mathrm{dist}(u) \le \mathrm{budget}(u).
$$

Tightening either $\gamma$ (peeling negative blocks) or $\varepsilon$ (better slice alignment) strictly raises $M = \omega\gamma - \varepsilon$ and shrinks the extracted bound $\mathrm{budget}/M$ across all instantiations.

**Witness 1A (3x3 Stage-13 tilt spectrum).** Take $A = \begin{pmatrix}-2&1&0\\1&3&1\\0&1&2\end{pmatrix}$ and $B = A - I = \begin{pmatrix}-3&1&0\\1&2&1\\0&1&1\end{pmatrix}$. Eliminating $e_1$ ($B_{11} = -3$) gives optimal lift $Z_* = \begin{pmatrix}1/3&0\\1&0\\0&1\end{pmatrix}$ and Schur complement $S = \begin{pmatrix}7/3&1\\1&1\end{pmatrix}$ with leading minors $7/3$ and $4/3$.

Two norms must be separated explicitly. In the **full 2D Euclidean norm** (`y^2 + z^2`), the smallest eigenvalue of $S$ is $(5 - \sqrt{13})/3 \approx 0.4648$: rational floors $\gamma = 1/3$ ($\det = 1/3 > 0$) and $\gamma = 4/9$ ($\det = 4/81 > 0$) certify strict coercivity, whereas $\gamma = 1/2$ fails ($\det = -1/12$).

In the **directional ridge norm** (`dist = y^2`), we have $S[y, z] = (z + y)^2 + \frac{4}{3}y^2$. Testing the competing slice $n_t = (1, t, 0)^\perp$ (lift $x = -ty$, residual $e_t = -(t + 1/3)y$) gives exact loss $\varepsilon(t) = 3(t + 1/3)^2$ against directional stiffness $\omega\gamma = 4/3$ along $z = -y$:

$$
B_t[y, z] = (z + y)^2 + \left(\frac{4}{3} - 3\left(t + \frac{1}{3}\right)^2\right)y^2 = (z + y)^2 + (1 - 3t)(1 + t)y^2.
$$

| Tilt $t$ | Slice loss $\varepsilon(t)$ | Directional margin $\frac{4}{3} - \varepsilon(t)$ | $\det(B_t)$ | Verdict on $n_t^\perp$ |
|---|---:|---:|---:|---|
| $0$ | $1/3$ | $1$ | $1$ | Strict pass (`budget/M = 1`) |
| $1/4$ | $49/48$ | $5/16$ | $5/16$ | Strict pass (`budget/M = 16/5`) |
| $1/3$ | $4/3$ | $0$ | $0$ | Sharp isotropic boundary (kills $(1,-1)$) |
| $1/2$ | $25/12$ | $-3/4$ | $-3/4$ | Indefinite failure ($B_{1/2}[1, -1] = -3/4 < 0$) |

Tightening the tilt along $t = 1/4 \to 0 \to -1/3$ decreases $\varepsilon$ ($49/48 \to 1/3 \to 0$) and raises the margin $M$ ($5/16 \to 1 \to 4/3$).

**Witness 1B (5x5 coupled two-stage `HierBlock` and 3x3 controls).** Let $D_{\mathrm{neg}} = \begin{pmatrix}-2&1\\1&-3\end{pmatrix}$, $X = \begin{pmatrix}1/2&0&-1\\2&1/3&0\end{pmatrix}$, $C_0 = \begin{pmatrix}2&1&0\\1&2&1\\0&1&3/2\end{pmatrix}$, and $B = T^t(D_{\mathrm{neg}} \oplus C_0)T$ with $T = \begin{pmatrix}I_2&X\\0&I_3\end{pmatrix}$.

Stage 1 eliminates $B_{11} = -2$, yielding $B_{22}^{(1)} = -5/2$ and a Stage-1 block with inertia $(3, 1, 0)$ (stopping early leaves one negative direction). Stage 2 eliminates $B_{22}^{(1)} = -5/2$, recovering $S^{(2)} = C_0$ with leading minors $(2, 3, 5/2)$ and confirming $D \preceq D^{(1)} \preceq S^{(2)}$ and the exact two-stage loss identity.

Replacing $D_{\mathrm{neg}}$ by $D_{\mathrm{pos}} = \begin{pmatrix}3&1\\1&2\end{pmatrix}$ gives positive pivots $3$ and $5/3$, reversing the chain to $S_+^{(2)} = C_0 \preceq D_+^{(1)} \preceq D_+$. Two companion 3x3 witnesses match the PDE and spin-glass interface:

- Negative boost $Q = \begin{pmatrix}-2&1&1\\1&-2&1\\1&1&0\end{pmatrix}$: $B_{22}^{(1)} = -3/2$, $D^{(1)} = 1/2$, $S^{(2)} = 2$ (strict jump $0 < 1/2 < 2$, attained at $(1, 1, 1)$).

- Positive Hessian floor $Q_+ = \begin{pmatrix}2&1&1\\1&3&3\\1&3&6\end{pmatrix}$: $\alpha = 1$, $N = (0, 1)^t$ ($\tau = 1$), $\beta = 3$, giving $\gamma_{\mathrm{Sch}} = 3/5$ with leading minors $(7/5, 59/25, 468/125)$ for $Q_+ - \frac{3}{5}I$.

### 1.3 Graded Lefschetz converse, defect duality, and drop-one necessity

**Theorem 2 (Lefschetz Converse, Bordered Defect Duality, and Radical Gap).**

1. **Converse graded algebra.** Given any finite-dimensional nonsingular rational space $(V, B)$ with marked negative definite subspace $N$ and $P = N^{\perp_B}$, adjoining one positive line $\langle e \rangle$ builds a connected graded algebra $H = \mathbb{Q} \oplus W \oplus (W \oplus P) \oplus W \oplus \mathbb{Q}\omega$ with $W = \mathbb{Q}e \perp N$.

Equip $W$ with coordinatewise multiplication in an orthogonal rational basis summing to $e$. Then $H$ satisfies Hard Lefschetz and perfect duality, and all its primitive sign tests hold if and only if $B|_P > 0$. In the verifier, weights $(3, -1, -1)$ with $e = (1, 1, 1)$ give $N = \langle (0, 1, -1), (2, 3, 3) \rangle$ of squares $(-2, -6)$ and separate $P = C_0$ from $P = \operatorname{diag}(1, -1, 1)$.

2. **Exact defect-inertia identity and radical gap.** On $U$ with observation $P$, charge $E$, symmetric form $H$, and nested test spaces $0 = T_0 \subseteq T_1 \subseteq \dots \subseteq T_s \subseteq U^\vee$ at prices $c_1 \le \dots \le c_s$, set $K_i = \ker P \cap T_i^\circ$ and $N_i = K_i \cap \ker E$. The minimum tail count above level $i$ for weak safety ($Eu = 0$, $H[u] \ge 0$) is

$$
d_i^{\mathrm{weak}} = \dim E(K_i) + n_-(H|_{N_i}) = n_-\!\begin{pmatrix} H|_{K_i} & E|_{K_i}^t \\ E|_{K_i} & 0 \end{pmatrix},
$$

with minimum price $\sum_{i=1}^s c_i (d_{i-1}^{\mathrm{weak}} - d_i^{\mathrm{weak}})$. Requiring strict positivity ($H[u] > 0$ off zero) adds the exact radical gap

$$
d_i^{\mathrm{strict}} - d_i^{\mathrm{weak}} = n_0(H|_{N_i}),
$$

which vanishes if and only if the verified radical $\operatorname{rad}(H|_{N_i})$ is quotiented out first.

3. **Verified obstructions and drop-one necessity.** On $H_{\mathrm{pull}} = \operatorname{diag}(-1, -1, 1)$ with $E(x,y,z) = x$, choosing $T_1 = \langle y^\vee - z^\vee \rangle$ (cost 1) and $T_2 = T_1 + \langle x^\vee \rangle$ (cost 3) yields profile $(2, 1, 0)$ and price $4$. Replacing $T_1$ by $\langle z^\vee \rangle$ gives $(2, 2, 1)$ (infeasible at level 2) and price $8$ after adding $T_3 = U^\vee$ at cost 5.

On $\operatorname{diag}(-1, 0, 2)$, we get $d^{\mathrm{weak}} = 1$ and $d^{\mathrm{strict}} = 2$ (radical gap $1$) until the zero line is quotiented out. On the rank-4 surface $(1 \mid h, e \mid t)$ ($h^2 = t$, $e^2 = -t$, $he = 0$), $A = \mathbb{Q}[h]$ has perfect restricted pairing yet omits $e$.

On the rank-6 threefold $\mathbb{Q}[h, e]/(e^2 + h^2, h^2 e)$, $A = \mathbb{Q}[h] + \mathbb{Q}he$ omits $\Lambda(he) = e$, leaving a 1D numerical radical despite ambient primitive positivity.

Inside the indefinite converse algebra ($P = \operatorname{diag}(1, -1, 1)$), $A = \mathbb{Q}[h] + \mathbb{Q}(1, 1, 0)$ retains Hard Lefschetz yet carries an isotropic numerical radical $(1, 1, 0)$.

Dropping any single pillar breaks `P124System` collapse: dropping `P1` ($\operatorname{diag}(0, 0, 1)$) leaves $e_2$ invisible at $\mathrm{dist} = 0$; dropping `P2` ($\operatorname{diag}(-1, 1)$, $\varepsilon = 0$) fails on $e_1$; dropping `P4` (tilt $t = 1/2$, $\varepsilon = 25/12 > 4/3$) fails on $(1, -1)$.

## 2. Arithmetic Tensor-Rank Lower Bounds and the Zero-Clause Perturbation Wall

For a rational bilinear tensor $T : A \times B \to C$, each contraction flattening $E_1(\phi) = (\phi \otimes 1 \otimes 1)T$ yields a functorial `P4` quotient-rank lower bound $\mathrm{rank}(T) \ge \max_i \mathrm{rank}(E_i)$. Flattening rank alone is not tight.

On the restriction $Z = e_{100} + e_{010} + e_{001}$ of $2 \times 2$ matrix multiplication, all three flattenings have rank $2$, yet the first slice pencil $\begin{pmatrix}\beta&\alpha\\\alpha&0\end{pmatrix}$ has determinant $-\alpha^2$. Because it hits rank-1 matrices only at the single projective point $\alpha = 0$ ($E_{11}$), exact tensor rank is $3$.

For $2 \times 2$ matrix multiplication $M_{222}$, Strassen's 7 products match all 16 basis pairs $(E_{ij}, E_{kl})$. Under independent relative product errors $(1 + \delta_t)\ell_t(A) m_t(B)$ with $|\delta_t| \le u$ and exact linear combinations, exhaustive evaluation over all $2^8 = 256$ sign vertices gives the exact sharp error coefficients:

| Scheme | Scalar Products | Sharp Error Coefficients on $(11, 12, 21, 22)$ | Zero-Budget Clause |
|---|---:|---|---|
| Direct multiplication | 8 | $(2, 2, 2, 2)$ | Preserved |
| Strassen 7-product | 7 | $(8, 4, 4, 8)$ | Violated at $X = E_{22}, Y = E_{11}$ |
| Conjugated Strassen ($U_n$) | 7 | Unbounded: $2n(n+1)$ at $X = Y = E_{21}$ | Violated (direct budget $0$) |

**Theorem 3 (Zero-Clause Perturbation Rank Wall).** Let a rational bilinear scheme of length $r$ compute $m \times n$ by $n \times p$ matrix multiplication exactly at zero error. Impose the `P4` zero-budget contract: for fixed $u > 0$ and independent errors $|\delta_t| \le u$, whenever $S_{ik} = \sum_{j=1}^n |A_{ij} B_{jk}| = 0$, the perturbed output $(i, k)$ must vanish for every allowed error vector.

Then $r \ge mnp$, jumping from $7$ to $8$ for $2 \times 2$ matrices.

*Proof.* Discard zero terms and fix a term $t$ with nonzero coefficient $c_{ik,t}$ at output $(i, k)$. Varying $\delta_t$ alone on any zero-budget pair $(A, B)$ forces $\ell_t(A) m_t(B) = 0$. Setting row $i$ of $A$ to zero lets $B$ vary freely, confining $\ell_t$ to row $i$; symmetrically, $m_t$ uses only column $k$, so no term feeds two outputs.

If $\ell_t$ saw $(i, j)$ and $m_t$ saw $(q, k)$ with $j \ne q$, then $(E_{ij}, E_{qk})$ would have direct budget $S_{ik} = 0$ yet $\ell_t(E_{ij}) m_t(E_{qk}) \ne 0$, a contradiction. Thus each term supports a single aligned triple $(i, j, k)$, forcing $r \ge mnp$.

Two exact witnesses complete this rank-versus-stability wall:

1. **Unbounded error at fixed rank 7.** Conjugating Strassen's 7 products by $U_n = \begin{pmatrix}1&n\\0&1\end{pmatrix}$ preserves both the tensor and rank $7$, while inflating the sharp error coefficient on $X = Y = E_{21}$ (direct budget $0$) to $2n(n+1)$ (verified exact: $4, 12, 60, 220, 20{,}200$ for $n = 1, 2, 5, 10, 100$).

2. **Exact binary64 tie-to-even pivot flip.** Set $X = \operatorname{diag}(0, 1)$ and $Y = \operatorname{diag}(1, u)$ with $u = 2^{-53}$. In exact integer significand arithmetic on $[1, 2)$, the midpoint $1 + u = (2^{52} + 1/2) \cdot 2^{-52}$ rounds to even significand $2^{52}$ (value $1$). Summing $1 - 1 + 0 - u$ gives $z = -u$ despite exact output $0$ and budget $0$, flipping pivot $+2^{-54}$ to $-2^{-54} < 0$.

## 3. Wall 1: Proof-Theoretic Obstruction Beyond $\mathsf{ATR}_0$ (`arXiv:2612.47880v1`)

Alakh Dhruv Chopra (*$\mathsf{ATR}_0$ does not prove Fraïssé's conjecture*, December 2026, `arXiv:2612.47880v1`) separates Fraïssé's conjecture ($\mathrm{FRA}$: countable linear orders are well-quasi-ordered under embeddability) from arithmetical transfinite recursion ($\mathsf{ATR}_0$).

Using Montalbán's equivalence over $\mathsf{RCA}_0$ between $\mathrm{FRA}$ and well-quasi-ordering of signed trees $(\mathsf{ST}, \preccurlyeq)$, Chopra proves two main theorems over $\mathsf{RCA}_0$:

- **Theorem 1, Corollary 2, and Theorem 3.** If signed trees of rank below $\omega^2$, $(\mathsf{ST}_{\omega^2}, \preccurlyeq)$, are well-quasi-ordered, then $(\bm{\Gamma_0}, \prec)$ is well-ordered. Hence $\mathsf{ATR}_0$ proves neither $\mathrm{FRA}$ nor $\mathrm{wqo}(\mathsf{ST}_{\omega^2})$, and by Shore's theorem $\mathrm{FRA}$ is strictly stronger than $\mathsf{ATR}_0$.

- **Theorem 4.** Over $\mathsf{RCA}_0$, $\mathrm{wqo}(\mathsf{ST}_{\omega^2})$ implies well-ordering of $(\bm{\vartheta\Omega^\omega}, \prec)$. Hence $\mathrm{FRA}$ implies Kruskal's theorem $\mathrm{KT}(\omega)$ over $\mathsf{RCA}_0$, and $(\Pi^1_2\text{-}\mathsf{BI})_0$ proves neither $\mathrm{FRA}$ nor $\mathrm{wqo}(\mathsf{ST}_{\omega^2})$.

### 3.1 The structural mechanism blocking `P1 + P4` collapse

Chopra's proof isolates a two-layer gap between local termination and global order reflection.

1. **Elementary local termination inside $\omega^2$.** A dependent sequence $x = \langle x_0, \dots, x_{n-1}\rangle$ over $\mathsf{T}^\omega(\bar 2)$ places a tree $x_i$ with internal ranks strictly below $i$ at each index. For $k \ge 1$, the unfolding $x[k]$ drops $x_0$, replaces each rank-0 tree by $k$ copies of its child list, and shifts positive ranks via $\lambda(r)$.

By Lemma 15, the lexicographic measure $(\#x, |x|) \in \omega^2$ drops strictly at every step: rank-0 unfolding drops $\#x$ by $1$ while expanding length linearly in $k$; without rank-0 trees, $|x|$ drops by $1$. Every unfolding tree $S(x)$ therefore has rank below $\omega^2$, provably in $\mathsf{RCA}_0$.

2. **Adaptive pigeonhole compression jumps from $\omega^2$ to $\Gamma_0$ and $\vartheta\Omega^\omega$.** Projection $\pi$ witnesses $x[k] \sqsubseteq^+ x$ (Lemma 13). Conversely, Lemma 14 shows that if $x_0 \le_{\mathsf{T}} y_0$ and $x[k] \sqsubseteq^+ y$ for some $k \ge |y|$, then pigeonhole forces two consecutive copies of each rank-0 block to collide on an internal vertex of $y$, lifting $x \sqsubseteq y$.

Given a signed-tree homomorphism $g : S(x) \to S(y)$, Theorem 21 queries $g$ adaptively at $k = |y[g(\sigma)]|$ depending on the target state, proving $S(x) \preccurlyeq S(y) \implies x \sqsubseteq y$ by $\omega^2$-induction.

Composing $S$ with $e : \bm{\Gamma_0} \to \mathrm{DepSeq}$ (Theorem 30) and $e_\vartheta : \bm{\vartheta\Omega^\omega} \to \mathrm{DepSeq}$ (Theorem 40) reflects both ordinals inside $\mathsf{ST}_{\omega^2}$.

In `P124System`, collapse relies on a uniform finite-scale budget and fixed tail cutoff (`P4`) independent of the comparison target. Here, individual objects $S(x)$ terminate inside $\omega^2$, yet global homomorphism reflection demands adaptive branching $k = |y[g(\sigma)]|$ that escapes any fixed-scale cutoff and any proof in $\mathsf{ATR}_0$.

### 3.2 Verified finite witnesses and exact threshold sharpness

The standalone verifier implements Chopra's exact Definitions 7, 10, 12, 22, 23, 27, 31, 32, 34, and 37 and checks four exact witnesses:

- **Example 16 verbatim.** On the 5-term sequence $x$ with measure $(4, 5)$, unfolding $x[3]$ gives $\lambda = \{1 \mapsto 2, 2 \mapsto 8, 3 \mapsto 9, 4 \mapsto 10\}$, $\pi$ witnessing $x[3] \sqsubseteq^+ x$, measure $(3, 11)$, and $x[3][1]$ of measure $(3, 10)$. For $k \in \{1, 5, 10\}$, the measure equals $(3, 3k + 2)$.

- **Exact integer sharpness of Lemma 14 ($k = |y| - 1$ vs $k = |y|$).** Take $x = \langle +, \cdot 0(-) \rangle$ and $y_m = \langle +, -, \dots, - \rangle$ ($m$ copies of $-$, $|y_m| = m + 1$). Internal nodes never embed into leaves, so $x \not\sqsubseteq y_m$. At $k = m = |y_m| - 1$, $x[m] \sqsubseteq^+ y_m$ holds via $\nu(j) = j + 1$; at $k = |y_m|$, pigeonhole blocks it ($m = 2 \dots 5$).

- **$\bm{\Gamma_0}$ order reflection (Theorem 30).** Example 28 ($t = \varphi(1, \omega + 1) + \omega + 1$, $|D(t)| = 6$, $|e(t)| = 8$) matches verbatim. Across all $12 \times 12 = 144$ ordered pairs from $0$ up to $\varphi(\varepsilon_0, 0)$, every witness $e(s) \sqsubseteq e(t)$ obeys $s \preceq t$, and all $66$ reversed pairs fail.

- **$\bm{\vartheta\Omega^\omega}$ order reflection (Theorem 40).** Example 38 ($t = \vartheta(\Omega \cdot \omega + 1)$, $|D(t)| = 5$, $|e_\vartheta(t)| = 8$) matches verbatim. Across all $8 \times 8 = 64$ ordered pairs up to $\vartheta(\Omega \cdot \omega + 1)$, every witness $e_\vartheta(s) \sqsubseteq e_\vartheta(t)$ obeys $s \preceq t$, and all $28$ reversed pairs fail.

**`NO_FORCED_LINK` boundary.** Signed-tree unfoldings share no linear-algebraic, quadratic-form, or analytic operator with arithmetic heights or Navier-Stokes coercivity. They set an independent proof-theoretic ceiling separating $\mathsf{ATR}_0$ monotonicity engines from Fraïssé-type well-quasi-ordering statements.

## 4. Wall 2: Complexity and Representation-Blowup Wall (`PolySatElim`, `10.5281/zenodo.25848114`)

The Lean 4 module `SFT.EchoContributions.PolySatElim` (1,657 lines, 96 named theorems among 197 declarations) implements Davis-Putnam variable elimination for arbitrary CNF clause lists. Assessing it fairly requires separating its verified constructive correctness from its total computational complexity.

### 4.1 Constructive audit: what `PolySatElim` genuinely certifies

1. **Sound and complete arbitrary-CNF decider.** The function `polyDecide cs` takes only a clause list `cs`, computes `varList cs` from the literal pool, folds non-tautological resolution `elimVar v`, and tests for an empty clause.

Theorem `decide_iff` proves `polyDecide cs = true <-> (Exists b, satAll b cs)` constructively via `elimSound`, `elimComplete`, `branchSplit`, `sweep_complete`, and `sat_final_iff`.

2. **Axiom discipline and scope.** Static inspection finds zero `sorry`, `admit`, `axiom`, `native_decide`, `propext`, `Quot.sound`, or `Classical.choice` in code, matching the empty `axiom_dependencies` in its six-checker receipt.

Four verdicts reduce in the kernel via `by decide`. One caveat applies: this check is declaration-scoped and assumes the imported `SFT.*` modules (not re-compiled locally) are axiom-free.

3. **Verified per-round bounds and honest scope note.** The module proves `listLength (varList cs) = fsize cs`, quadratic clause growth ($m' \le m + m^2$), cubic literal growth ($S' \le S + 1 + (Sm + S)m$), and `sweepFuel_bound`.

Its manuscript states that `envFold` is an iterated primitive-recursive envelope, not a fixed-degree polynomial. Our Python replica confirms `decide_iff` and all round bounds on the 4 kernel tests and 120 structured 3-variable CNFs.

### 4.2 Exact complexity audit: separating round count from total work

Linear round count plus polynomial single-round growth does not yield polynomial total time. Four exact finite witnesses establish the complexity wall cleanly.

1. **Double-exponential envelope growth.** Iterating `envM m = m + m^2` satisfies $m_t \ge m_0^{2^t}$ for $m_0 \ge 2$ and $t \ge 1$. Starting at $m_0 = 2$ yields $m_5 = 10{,}650{,}056{,}950{,}806 > 2^{32}$. On the 2-variable, 4-clause, 8-literal smoke test `decide_allFourExcluded` (`varList` length 8), `envM` reaches **168 decimal digits** (above $4^{2^8} = 2^{512}$) and `envS` reaches **336 decimal digits**.

2. **Exact irreducible exponential blowup in `varList` order ($\Phi_k$).** Define the satisfiable $3k$-variable CNF

$$
\Phi_k = \big\{(s_1 \lor \dots \lor s_k)\big\} \cup \bigcup_{i=1}^k \big\{(\neg s_i \lor a_i),\; (\neg s_i \lor b_i)\big\},
$$

with $2k + 1$ clauses and $5k$ literals. Because $(s_1 \lor \dots \lor s_k)$ sits first, `varList` starts with $s_1, \dots, s_k$. After round $r \in \{1, \dots, k\}$ of exact `PolySatElim.elimVar`, the formula has $2^r + 2(k - r)$ clauses and $k \cdot 2^r + 4(k - r)$ literals.

At round $k$, the residue consists of **all $2^k$ monotone clauses** $(c_1 \lor \dots \lor c_k)$ ($c_i \in \{a_i, b_i\}$) of width $k$ and $k \cdot 2^k$ literals. Every clause is a distinct minimal prime implicate of $\bigvee_{i=1}^k (a_i \land b_i)$, with zero tautologies, duplicates, or subsumptions.

Eliminating $a_i, b_i$ first yields zero resolvents by pure-literal deletion, separating fixed-order blowup from order-independent blowup.

| $k$ | Input clauses ($2k+1$) | Input literals ($5k$) | Clauses after round $k$ ($2^k$) | Literals after round $k$ ($k \cdot 2^k$) | Exact clause width |
|---:|---:|---:|---:|---:|---:|
| 4 | 9 | 20 | 16 | 64 | 4 |
| 6 | 13 | 30 | 64 | 384 | 6 |
| 8 | 17 | 40 | 256 | 2,048 | 8 |
| 10 | 21 | 50 | 1,024 | 10,240 | 10 |
| 12 | 25 | 60 | 4,096 | 49,152 | 12 |

3. **Order-independent resolution wall on $\mathrm{PHP}_m^{m+1}$.** Every Davis-Putnam elimination trace is a regular resolution refutation. By Haken (1985) and Ben-Sasson and Wigderson (2001), every resolution refutation of $\mathrm{PHP}_m^{m+1}$ needs size $2^{\Omega(m)}$ and width $\Omega(m)$, regardless of variable order, deduplication, or subsumption.

Exact execution confirms this progression: on $\mathrm{PHP}_2^3$ (9 clauses, 18 literals), `polyDecide` returns `False`, and all $6! = 720$ orders with full deduplication and subsumption have minimum peak 9 clauses and width 2.

On $\mathrm{PHP}_3^4$ (22 clauses, 48 literals), literal `PolySatElim` hits 229 clauses after 6 of 12 variables, while full subsumption peaks at 39 clauses and width 4. On $\mathrm{PHP}_4^5$ (45 clauses, 100 literals), full subsumption peaks at 284 clauses and width 6.

4. **Undercounting in `roundFuel`.** In `PolySatElim.lean`, `roundFuel cs = len cs + fsize cs + 1` counts scanning `cs` but not the quadratic resolvent loop. On $\Psi_p = \{(v \lor a_i)\}_{i=1}^p \cup \{(\neg v \lor b_j)\}_{j=1}^p$, `roundFuel` charges $6p + 1$ while `resolvents` writes $p^2$ clauses and $2p^2$ literals (ratio $20{,}000 / 601$ at $p = 100$).

In `P1 + P2 + P4` terms, `PolySatElim` lacks a `P4` clause-width or bounded-occurrence tail contract. Without such a family hypothesis, composing quadratic per-round maps produces exponential clause blowup. The module is a genuine zero-axiom correctness formalisation, not a polynomial-time SAT solver or evidence toward $\mathrm{P} = \mathrm{NP}$.

## 5. Wall 3: Reversibility, Frobenius Similitude, and Dissipation (`P5` Non-Transfer Boundary)

Both `MotivicCoercivityRealizationBridge.lean` (`no_contractive_inverse`, `no_conservative_comparison`, `no_bounded_inverse`, `dual_must_expand`, `reversible_halving`) and `PillarIntersectionMaster.lean` (`noConservedLift`, `reversibleDissipativeSplit`) establish a sharp wall between reversible rigid actions and dissipative semigroups. Four distinct regimes must be kept separate:

| Regime | Exact Rational Witness | Energy Drop? | Invertible? | Uniform Bounded Inverse? | Normal / Semisimple? |
|---|---|---:|---:|---:|---:|
| Motivic Frobenius similitude | $F_+ = \begin{pmatrix}1&-4\\2&1\end{pmatrix}$ on $G = \operatorname{diag}(1,2)$ | No ($F_+^t G F_+ = 9G$) | Yes | Yes | Yes (minpoly $t^2 - 2t + 9$) |
| Non-normal covariance | $F_- = 3(I + E_{12})$ on $G = \operatorname{diag}(1,2)$ | Fails similitude | Yes | Yes | No (minpoly $(t-3)^2$) |
| Reversible contraction | $T(x) = x/2$, dual $U(y) = 2y$ | Yes ($x^2/4 < x^2$) | Yes | Yes (norm 2) | Yes (scalar) |
| Viscous NS shear semigroup | $T e_k = 2^{-k^2} e_k$ on periodic shears | Yes ($2^{-2k^2} < 1$) | Mode-wise only | **No** ($\sup_k 2^{k^2} = \infty$) | Fails conservative lift |

Exact separation results checked in `verify_motives_walls_p124.py`:

1. **Trace blindness and Rosati adjoint closure.** On the rank-5 algebra with $G = \operatorname{diag}(1, 2)$, $F_+$ obeys $F_+^t G F_+ = 9G$ and is normal and semisimple. By contrast, $F_- = 3(I + E_{12})$ satisfies $F_- L = 3 L F_-$ and matches every power trace $\operatorname{tr}(F_-^k) = 2 \cdot 3^k$ of $3I$ for $k = 1 \dots 10$, yet $(F_- - 3I)^2 = 0$.

Inside $R = \mathbb{Q}I + \mathbb{Q}E_{12}$ (missing $E_{12}^\dagger = E_{21}/2$), the trace Gram matrix is $\operatorname{diag}(2, 0)$ with radical $\mathbb{Q}E_{12}$; adjoining $E_{12}^\dagger$ yields Rosati norm $1/2 > 0$. Changing $G$ to isotropic $\begin{pmatrix}0&1\\1&0\end{pmatrix}$ makes $E_{12}$ self-adjoint and square-zero, proving definiteness is essential.

2. **Contraction vs unbounded shear attenuation.** On $T(x) = x/2$, energy $x^2$ strictly drops while $S(y) = 2y$ is an exact inverse and dual $U(y) = 2y$ expands ($D(Uy) = 4D(y)$). On periodic viscous shears $u_k(t) = 2^{-k^2} u_k(0)$, strict decay blocks any conservative intertwiner and any non-expansive left inverse.

For every bound $C \in \{1, 10, 10^6, 10^{12}\}$, explicit mode $k \in \{1, 2, 4, 5\}$ gives $C \cdot 2^{-2k^2} < 1$, refuting any $C$-bounded left inverse (`no_bounded_inverse`).

3. **Invisible forcing under finite probes.** On four periodic sine modes $\sin(2\pi j x_2)$ ($j = 1 \dots 4$) tested by probes $(1,1,1,1)$, $(1,2,3,4)$, and $(1,4,9,16)$, the kernel vector $v = (-1, 3, -3, 1)$ gives identically zero probe readings while carrying positive forcing energy $\|v\|^2 = 20$ and Dirichlet coefficient $134$ for $u(t) = tv$.

4. **Non-transfer to equilibrium spin-glass fluctuations (`NO_FORCED_LINK`).** Franz, Parisi, and Ricci-Tersenghi (`arXiv:2612.47081v1`) treat equilibrium Gibbs measures at fixed temperature and disclaim overlap ultrametricity.

Sharing the `HierBlock` positive-definite floor (`B > 0`) transfers linear-algebraic coercivity only, with zero forced link between Gibbs symmetry and viscous irreversibility.

## Verification Reproducibility

Running `verify_motives_walls_p124.py` standalone (no reference directory required) under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` produces byte-identical JSON output, zero bytes on standard error, zero bytecode cache files, and 4,796 exact checks passing with verdict `PASS`.
