<a name="p1"></a>

# The 3D Ising model · From spins to critical behavior

A guide to the ten Lean challenges in Paper II · 21 December 2026

How can the energy cost of a single flipped spin lead us to the pressure of an infinite magnet?

![A down spin surrounded by six up spins breaks six bonds. Its weight relative to the aligned state is t times y cubed.](figures/lattice.svg)

A single down spin surrounded by up spins breaks six bonds. Its weight relative to the aligned state is $t y^3$. This example will follow us from the spin sum to the first integer row.

[Contents](#p2) · [Definition index](#p31) · [Orders 1–34 (CSV)](../data/b_nk_n1_to_34.csv) · [Repository](../README.md)


---

<a name="p2"></a>

## 02 · Ten questions about one model

*Paper II · lines 1-22 and 488-803*

How much physics can we recover from a table of integers? The full infinite sequence of rows gives the pressure at every real field. With sufficiently rich exact pressure data, we can recover the table in turn.

| Target | Question | Sections |
| --- | --- | ---: |
| [C8](#c8) | Why are the rows integer polynomials? | [8](#p8) |
| [C9](#c9) | How can one finite cube give a complete row? | [9-12](#p9) |
| [C13](#c13) | How do the rows give the pressure and an error bound? | [14-15](#p14) |
| [C16](#c16) | What can exact high-field data recover? | [16-17](#p16) |
| [C69](#c69) | Which magnetic series resist differential equations? | [18-21](#p18) |
| [C18](#c18) | How do large orders reveal spontaneous magnetization? | [22](#p22) |
| [C65](#c65) | How can finite rows bound the critical temperature? | [23-24](#p23) |
| [C67](#c67) | How accurate is a finite difference at fixed step? | [26](#p26) |
| [C110](#c110) | When does a two-scale ratio recover the exponent? | [27](#p27) |
| [C106](#c106) | What can three consecutive terms tell us? | [28-29](#p28) |

**C110 and C106** recover the specific-heat exponent under (8.10). C106 also has two unconditional conclusions. [Folded zeros](#p13) and the [single-row estimate](#p25) are background.

### Two ways to use the guide

For a first physics lecture, start with the spins in [sections 3–5](#p3), work through the first row in [section 8](#p8), then read [C13](#p14) and [C18](#p22). For the algebra behind the table, follow [C9](#p9) through its three filters before returning to C13.

> **Reading the file**
>
> Labels like C8 identify targets. A subscript in $C_n(y)$ denotes a polynomial order. The challenge states the targets and the separate library proves them. Each `L` number refers to a line of the December 21 specification. Equation numbers refer to the [arXiv v1 PDF](https://arxiv.org/pdf/2612.31314v1). In the Lean file, `Bpoly n` represents $`\mathtt{Pal}_n`$ and `pressure3D y h` represents $`\psi_{3\mathrm D}(y,h)`$. The index begins in [section 31](#p31). Five entries marked “background” supply context. The remaining 76 occur directly or indirectly in the ten statement types.


---

<a name="p3"></a>

## 03 · What does the spin sum count?

*Paper II · lines 33-68 · manuscript section 2.1*

A site carries a spin $\sigma_i=+1$ or $-1$. The coupling rewards agreement between neighbors. A positive magnetic field rewards the plus orientation.

$$
K=\frac{J}{k_B T},\qquad h=\frac{H}{k_B T},\qquad V=L^3.
$$

Here $J>0$ sets the interaction energy, $H$ is the field in energy units, and $k_B$ is Boltzmann’s constant. Both $K$ and $h$ are dimensionless. Holding $h$ fixed and cooling increases $K$.

![A periodic line with a wrap-around edge, and the six neighbors of one cubic-lattice site.](figures/neighbors.svg)

<a name="d3"></a>

[`Torus` · L50](../3d-ising-lean/Challenges/PaperII.lean#L50)

A site is a triple of coordinates modulo the side length $L$. Stepping off one face brings a spin back through the opposite face. Periodic boundaries remove surfaces from the finite model.

<a name="d4"></a>

[`torusGraph` · L55](../3d-ising-lean/Challenges/PaperII.lean#L55)

The undirected graph joins sites one lattice step apart in one coordinate. For $L\ge3$, the six neighbors are distinct. There are $6V/2=3V$ bonds. At $L=2$ the two directions along an axis coincide.

<a name="d5"></a>

[`DecidableRel (torusGraph L).Adj` · L59](../3d-ising-lean/Challenges/PaperII.lean#L59)

The unnamed instance decides whether two sites are adjacent, so Lean can enumerate a finite edge set. It implements the bond-counting rule and adds no interaction.

<a name="d6"></a>

[`torusPartitionFn` · L65](../3d-ising-lean/Challenges/PaperII.lean#L65)

The partition function sums $e^{-\mathcal H(\sigma)/(k_BT)}$ over the configurations, where $\mathcal H$ is the spin energy. Lean uses the integer units `ℤˣ` for the two spin values and counts each unordered bond in $E_G$ once, with $G=(\Lambda_L,E_G)$ and $\Lambda_L=(\mathbb Z/L\mathbb Z)^3$.

```math
Z_V(K,h)=\sum_{\sigma\in\{-1,1\}^{\Lambda_L}}\exp\left(K\sum_{\{i,j\}\in E_G}\sigma_i\sigma_j+h\sum_{i\in\Lambda_L}\sigma_i\right).
```


---

<a name="p4"></a>

## 04 · Which limit describes a magnet?

*Paper II · lines 70-89 · manuscript sections 2.1 and 6.7*

The logarithm turns multiplication of partition functions into addition. Dividing by volume then gives a quantity per spin, even as the number of configurations grows as $2^V$.

<a name="d7"></a>

[`finitePressure` · L71](../3d-ising-lean/Challenges/PaperII.lean#L71)

$\psi_V(y,h)=V^{-1}\log Z_V(K,h)$ is the dimensionless pressure, with $y=e^{-4K}$. Lean passes the side $L$ and coupling $K$ to `finitePressure`. The corresponding free energy per spin is $-k_BT\psi_V$. This convention fixes the sign of the magnetic response.

<a name="d8"></a>

[`couplingOf` · L75](../3d-ising-lean/Challenges/PaperII.lean#L75)

$K(y)=-\tfrac14\log y$ inverts $y=e^{-4K}$. The ferromagnetic range $K\ge0$ gives $0<y\le1$. The endpoint $y=1$ means zero coupling. The endpoint $y=0$ is excluded.

<a name="d9"></a>

[`pressure3D` · L81](../3d-ising-lean/Challenges/PaperII.lean#L81)

$\psi_{3\mathrm D}(y,h)$ names the infinite-volume pressure. Lean takes the sequence of sides $L+1$ to avoid zero volume. Shifting the index leaves the limit unchanged. [C13](#p14) proves convergence, so this expression represents a thermodynamic limit.

$$
\psi_{3\mathrm D}(y,h)=\lim_{L\to\infty}\psi_V(y,h),\qquad V=L^3.
$$

<a name="d10"></a>

[`magnetization` · L85](../3d-ising-lean/Challenges/PaperII.lean#L85)

$m(y,h)=\partial_h\psi_{3\mathrm D}(y,h)$ at fixed $y$. In a finite cube, $\partial_h\psi_V$ is the average spin per site. [C18](#p22) establishes the infinite-volume derivative for $h\ne0$.

<a name="d11"></a>

[`spontaneousMag` · L89](../3d-ising-lean/Challenges/PaperII.lean#L89)

$m_{\rm sp}(y)=\lim_{h\downarrow0}m(y,h)$. Keep the positive field while taking the volume limit. Then let it vanish. This tests whether alignment persists after the bias is removed.

![Setting the field to zero in a finite cube gives zero mean spin by symmetry. Taking the volume limit first can leave a nonzero right-hand magnetization.](figures/order.svg)

> **Why the order matters**
>
> At zero field, each finite configuration is paired with its spin reversal at equal weight. Their total spins cancel. In infinite volume an even pressure can develop a cusp, with opposite one-sided slopes.


---

<a name="p5"></a>

## 05 · Count the bonds that change sign

*Paper II · lines 91-116 and 503-518 · C9*

On a cube with $L\ge3$, flip a set $S$ of spins from the all-plus state. Each flip contributes a field factor $t=e^{-2h}$. Only bonds crossing the boundary of $S$ change their interaction energy.

<a name="d12"></a>

[`edgesIn` · L103](../3d-ising-lean/Challenges/PaperII.lean#L103)

$e(S)$ counts bonds with both ends in $S$. The six bonds incident to each flipped spin count every internal edge twice. Hence $|\partial S|=6|S|-2e(S)$.

$$
\frac{\mathrm{weight}(S)}{\mathrm{weight}(\varnothing)}=t^{|S|}e^{-2K|\partial S|}=t^{|S|}y^{3|S|-e(S)}.
$$

![Four sites form a square inside a cubic lattice. Initially two adjacent sites are down. The other spins of the lattice remain up.](figures/flips.svg)

All spins outside the square are up. Here $|S|=2$, $e(S)=1$ and $|\partial S|=10$. The relative weight is $t^2y^5$.

<a name="d13"></a>

[`Qpoly` · L109](../3d-ising-lean/Challenges/PaperII.lean#L109)

Sum the relative weights over every subset. In `(ℤ[X])[X]` the outer variable $t$ counts minus spins and the inner variable $y$ counts half the broken bonds. For a general graph the exponent uses natural-number subtraction. [C9](#p9) proves it cannot truncate on the intended cubes.

<a name="d14"></a>

[`QV` · L116](../3d-ising-lean/Challenges/PaperII.lean#L116)

$Q_V$ is this polynomial on the periodic cube. The empty set contributes $1$ and flipping every spin contributes $t^V$. Restoring the all-plus weight gives

$$
Q_V(t,y)=\sum_S t^{|S|}y^{3|S|-e(S)},\qquad Z_V(K,h)=e^{(3K+h)V}Q_V(t,y).
$$

> **Why does an adjacent pair weigh more?**
>
> All other spins in the example stay up. The two adjacent down spins share one satisfied bond. Two isolated flips cost $t^2y^6$, an adjacent pair costs $t^2y^5$, and their ratio is $1/y=e^{4K}$ in favor of adjacency for $K>0$.


---

<a name="p6"></a>

## 06 · Why take a logarithmic derivative?

*Paper II · lines 118-136 · manuscript sections 3.3-3.4*

A product of independent weights contributes additively to the log pressure. The operation $`t\,\partial_t\log Q`$ makes the coefficient of each order accessible without factoring $Q$.

<a name="d15"></a>

[`logDerivCoeff` · L122](../3d-ising-lean/Challenges/PaperII.lean#L122)

With $D=t\partial_t$, the paper writes $H_m[Q]{}(y)=[t^m]{}(DQ/Q)$. The bracket means “take the coefficient of $t^m$.” When $Q(0)=1$, the inverse exists as a formal series. Convergence plays no role in this step.

<a name="d16"></a>

[`newtonSum` · L127](../3d-ising-lean/Challenges/PaperII.lean#L127)

The normalized Newton sum at finite volume is $-H_m[Q_V]{}(y)/V$. The minus sign is intentional. A factor $1-t/r$ in $Q_V$ contributes $-r^{-m}$ to $H_m$ for $m\ge1$. This explains the term *Newton sum*.

<a name="d17"></a>

[`G` · L132](../3d-ising-lean/Challenges/PaperII.lean#L132)

For $L>2m$ the normalized sum stabilizes at $G_m(y)=-H_m[Q_V]{}(y)/V$. Lean chooses $L=2m+1$. At order $m$ the response rooted at one site sees only a bounded neighborhood. For $L>2m$ it cannot detect a path wrapping around the cube. [C9](#p9) gives the exact stabilization statement.

<a name="d18"></a>

[`fSeries` · L136](../3d-ising-lean/Challenges/PaperII.lean#L136)

The formal pressure correction has polynomial coefficients in $y$. Integrating the logarithmic derivative divides the coefficient by $m$. Normalization fixes the constant term at zero.

$$
f(t,y)=-\sum_{m\ge1}\frac{G_m(y)}{m}t^m.
$$

### Follow one flip

There are $V$ choices for one minus spin, each of relative weight $ty^3$. The linear coefficient survives taking a logarithm unchanged.

$$
Q_V=1+Vy^3t+O(t^2)\quad\Rightarrow\quad G_1=-y^3,\qquad [t]f=y^3.
$$

> **A useful sign check**
>
> The first coefficient of the normalized log partition function is positive for physical $y$. Losing the minus sign in `newtonSum` would reverse that term.


---

<a name="p7"></a>

## 07 · Why change the field variable?

*Paper II · lines 138-154 · manuscript sections 4.1-4.2*

Reversing every spin sends $h$ to $-h$ and $t$ to $1/t$. The combination $s=t/(1+t)^2$ stays fixed. It puts positive and negative fields on the same footing.

$$
s=\frac{t}{(1+t)^2}=\frac{1}{4\cosh^2 h},\qquad \xi=(1-y)s.
$$

<a name="d19"></a>

[`Cpoly` · L142](../3d-ising-lean/Challenges/PaperII.lean#L142)

The numerator combines the first $n$ Newton sums. The binomial weights come from expanding $z^{-n}(1+z)^{2n}$ and pairing powers $z^m$ and $z^{-m}$. The central term comes alone, hence its factor $1/2$.

$$
C_n(y)=\frac12\binom{2n}{n}+\sum_{m=1}^n\binom{2n}{n+m}G_m(y).
$$

<a name="d20"></a>

[`Bpoly` · L148](../3d-ising-lean/Challenges/PaperII.lean#L148)

For $n\ge1$, the row polynomial is the quotient of $C_n(y)$ by $(1-y)^n$. Lean divides by the monic polynomial $(y-1)^n$ and multiplies by $(-1)^n$. [C8](#p8) guarantees an exact integer polynomial. Equation (4.35) denotes this quotient by $\mathtt{Pal}_n(y)$.

<a name="d21"></a>

[`calF` · L151](../3d-ising-lean/Challenges/PaperII.lean#L151)

$\mathcal F$ collects the rows with the factor $1/n$ needed by the pressure. Near $t=0$, the normalized pressure is $\log(1+t)-\mathcal F(\xi,y)$.

<a name="d22"></a>

[`calB` · L154](../3d-ising-lean/Challenges/PaperII.lean#L154)

$\mathcal B$ collects the same rows without $1/n$ and has zero constant term. It naturally appears when the pressure is differentiated.

$$
\mathcal F(\xi,y)=\sum_{n\ge1}\frac{\mathtt{Pal}_n(y)}{n}\xi^n,\qquad \mathcal B(\xi,y)=\xi\partial_\xi\mathcal F=\sum_{n\ge1} \mathtt{Pal}_n(y)\xi^n.
$$

> **Keep three objects distinct**
>
> $`\mathtt{Pal}_n`$ is one polynomial, $`a_{n,k}=[y^k]\mathtt{Pal}_n`$ is one integer, and $\mathcal B$ is the formal generating series of rows. Here “formal” means coefficients are manipulated before any analytic convergence claim.


---

<a name="p8"></a>

## 08 · The division is exact

*Paper II · lines 493-498 · manuscript Theorem 4.4*

<a name="c8"></a>

**C8**  [`divisibility_and_degree` · L495](../3d-ising-lean/Challenges/PaperII.lean#L495) · [Proof](../3d-ising-lean/Ising/PaperII/Results/Arithmetic/DivisibilityAndDegree.lean#L107)

For every $n\ge1$ the numerator contains the factor $(1-y)^n$. After division, every coefficient is an integer and the degree is at most $2n$.

$$
C_n(y)=(1-y)^n \mathtt{Pal}_n(y),\qquad \mathtt{Pal}_n(y)=\sum_{k=0}^{2n}a_{n,k}y^k,\qquad a_{n,k}\in\mathbb Z.
$$

### The first row

Because $G_1=-y^3$, we get $C_1=1-y^3$. Cancelling $1-y$ gives $\mathtt{Pal}_1(y)=1+y+y^2$. In particular $\mathtt{Pal}_1(1)=3$. The value at the uncoupled endpoint comes from the polynomial, even though the original ratio there is $0/0$.

### The second row

There are $3V$ adjacent pairs and $\binom V2-3V$ nonadjacent pairs on a cube with $L>4$. Write $Q_V=1+at+bt^2+\cdots$. From the broken bonds in [section 5](#p5) we obtain

$$
a=Vy^3,\qquad b=3Vy^5+\left(\binom V2-3V\right)y^6.
$$

Hence $G_2=-(2b-a^2)/V=7y^6-6y^5$. The binomial transform and division now give

```math
\begin{aligned}
C_2&=3+4G_1+G_2=3-4y^3-6y^5+7y^6,\\[2pt]
\mathtt{Pal}_2(y)&=3+6y+9y^2+8y^3+7y^4.
\end{aligned}
```

> **Why cancellation persists**
>
> At $y=1$ spins are independent. An interaction expansion of order $r$ involves at most $2r$ sites. Spin reversal reduces this order’s field dependence to degree at most $r$ in $s$. Thus a term in $s^n$ needs at least $n$ powers of $1-y$. The integer Newton sums and monic division give integrality. The initial degree bound $3n$ falls to $2n$.

C8 guarantees at least $n$ factors of $1-y$ in $C_n$. It does not assert exact multiplicity at $y=1$.


---

<a name="p9"></a>

## 09 · One cube supplies a whole row

*Paper II · lines 42-45, 164-174 and 503-553 · manuscript sections 2-4*

<a name="c9"></a>

**C9**  [`partition_function_and_coefficient_traces` · L503](../3d-ising-lean/Challenges/PaperII.lean#L503) · [Proof](../3d-ising-lean/Ising/PaperII/Results/Arithmetic/SpinNormalization.lean#L21)

Fix $n\ge1$ and choose a single side $L>2n$. Every normalized Newton sum of order $1$ through $n$ on this cube already equals its canonical value. No volume extrapolation is needed for the row.

### The physical part

For every $L\ge3$, C9 proves degree six, $e(S)\le3|S|$ and $Q_V(0,y)=1$. In particular the natural-number subtraction in [section 5](#p5) is exact. The spin sum is positive and equals $e^{(3K+h)V}Q_V(e^{-2h},e^{-4K})$ for **all real** $K,h$. The pressure theorem uses a narrower coupling range.

### How Lean keeps the symbols apart

<a name="d1"></a>

[`RatFn` · L42](../3d-ising-lean/Challenges/PaperII.lean#L42)

`RatFn k` is the fraction field $k(x)$ of a polynomial ring. The letter $k$ stands for a coefficient field. Its choice tells us which quantities stay fixed when we vary $x$.

<a name="d2"></a>

[`ratVar` · L45](../3d-ising-lean/Challenges/PaperII.lean#L45)

`ratVar k` is the image of $X$ in $k(x)$. It allows exact algebra before a temperature or field is chosen.

<a name="d23"></a>

[`KummerBase` · L164](../3d-ising-lean/Challenges/PaperII.lean#L164)

$k_0=\mathbb Q(\zeta_7)(t,y)$ contains a primitive seventh root of unity and two independent symbols. The extra root makes an exact averaging operation possible.

<a name="d24"></a>

[`kT` · L167](../3d-ising-lean/Challenges/PaperII.lean#L167)

$t$ is the outer polynomial variable in $k_0$. Its power counts down spins before we assign the physical value $e^{-2h}$.

<a name="d25"></a>

[`kY` · L170](../3d-ising-lean/Challenges/PaperII.lean#L170)

$y$ is the inner variable, constant with respect to $t$. Its power counts broken bond pairs.

<a name="d26"></a>

[`evalTY` · L173](../3d-ising-lean/Challenges/PaperII.lean#L173)

This map sends a polynomial in $\mathbb Z[y][t]$ into $k_0$ by substituting `kY` and `kT`. It lets the trace and the spin count be compared in the same field.

> **The rest of C9**
>
> [Select legal configurations](#p10) by a trace in vertex variables. [Recover the Newton sums](#p11) by multiplying rotations in $t$. [Read a single integer](#p12) by averaging rotations in $y$.


---

<a name="p10"></a>

## 10 · Why does the trace use seven?

*Paper II · lines 176-203 and 519-526 · manuscript section 3.1*

The normalized field trace is an exact average over independent changes of phase. The average discards any term whose local choices disagree about a spin.

<a name="d27"></a>

[`KummerField` · L181](../3d-ising-lean/Challenges/PaperII.lean#L181)

$L_G=k_0(z_v:v\in\Lambda_L)$ attaches an independent formal variable to each vertex. These labels record local choices and disappear from the answer.

<a name="d28"></a>

[`zVar` · L186](../3d-ising-lean/Challenges/PaperII.lean#L186)

$z_v$ is the label at site $v$. Multiplying it by $\zeta_7$ changes a monomial by a phase determined by its exponent at $v$.

<a name="d29"></a>

[`KummerBaseField` · L191](../3d-ising-lean/Challenges/PaperII.lean#L191)

With $u_v=z_v^7$, the subfield $E_G^*=k_0(u_v:v\in\Lambda_L)$ keeps the seventh powers fixed. Each $z_v$ has seven phase choices. The extension has degree $7^V$, hence the normalization of the trace.

<a name="d30"></a>

[`incidenceProduct` · L198](../3d-ising-lean/Challenges/PaperII.lean#L198)

The vertex product marks down spins. Its exponent on $z_v$ is minus the degree, here $-6$. Each edge then records which ends are down. When both ends are down the factor $y^{-1}$ removes one unit from the exponent, exactly as in $3|S|-e(S)$.

```math
\Phi_G(t,y,\mathbf z)=\prod_{v\in\Lambda_L}(1+ty^3 z_v^{-6})\prod_{\{v,w\}\in E_G}\left(1+z_v+z_w+y^{-1}z_vz_w\right).
```

![The exponent of a vertex variable lies between minus six and six. Only zero survives the average over seven phases.](figures/sieve.svg)

> **The local test**
>
> Let $s_v$ be 1 for a marked vertex and 0 otherwise. If $\eta_{e,v}$ records whether edge $e$ selects that endpoint, the exponent is $r_v=\sum_{e\ni v}\eta_{e,v}-6s_v$. Only multiples of seven survive, and zero is the only such possibility here. Thus all six incidences agree with the vertex. Each surviving term describes one spin configuration.

```math
Q_V(t,y)=7^{-V}\mathrm{Tr}_{L_G/E_G^*}\Phi_G(t,y,\mathbf z).
```


---

<a name="p11"></a>

## 11 · Rotate the field variable

*Paper II · lines 205-240 and 525-535 · manuscript sections 3.2-3.4*

The trace in the previous section adds conjugates. A norm multiplies them. Taking a logarithm turns that product back into a sum, where rotations can cancel unwanted powers of $t$.

<a name="d31"></a>

[`Ey` · L213](../3d-ising-lean/Challenges/PaperII.lean#L213)

$E=\mathbb Q(y)$. Temperature stays symbolic while we manipulate the field variable $t$.

<a name="d33"></a>

[`intToE` · L219](../3d-ising-lean/Challenges/PaperII.lean#L219)

Embed each integer polynomial in $y$ into $E$. This change of coefficient ring keeps all temperature dependence and permits exact division.

<a name="d34"></a>

[`QE` · L223](../3d-ising-lean/Challenges/PaperII.lean#L223)

View $Q_V$ as a polynomial in $t$ over $E$. Its coefficients now live in the field used for the norms.

<a name="d35"></a>

[`evalRot` · L226](../3d-ising-lean/Challenges/PaperII.lean#L226)

Replace $t$ by $\zeta t$ in that polynomial. A term of order $j$ gains the phase $\zeta^j$.

<a name="d36"></a>

[`cycFactor` · L232](../3d-ising-lean/Challenges/PaperII.lean#L232)

For $d\ge1$, take the cyclotomic norm of $Q_V(\zeta_d t,y)$ down to $E(t)$. It collects rotations by primitive $`d`$th roots. The code assigns $1$ at $d=0$, outside the positive-order construction.

<a name="d37"></a>

[`cycNorm` · L240](../3d-ising-lean/Challenges/PaperII.lean#L240)

Multiply the norm factors for all divisors $d$ of $m$. Together they include every $`m`$th root of unity exactly once. C9 supplies a polynomial representative $\mathscr C_m[Q_V]{}(t,y)$ for this field element.

```math
\begin{aligned}
\mathscr C_m[Q_V]{}(t,y)&=\prod_{\zeta^m=1}Q_V(\zeta t,y),\\[2pt]
{}[t^m]\mathscr C_m[Q_V]{}(t,y)&=H_m[Q_V]{}(y)=-V G_m(y)\qquad(L>2m).
\end{aligned}
```

> **Why the diagonal works**
>
> The constant term is one. In $\log\mathscr C_m[Q_V]$, the phase sum kills every positive degree below $m$. At degree $m$ it multiplies the coefficient by $m$, cancelling the $1/m$ in the logarithm. The first nonconstant coefficient survives exponentiation unchanged.

For $m=2$, the product is $Q_V(t)Q_V(-t)$. Its quadratic term is $2b-a^2$ from [section 8](#p8). The same $L>2n$ works for every $m\le n$.


---

<a name="p12"></a>

## 12 · Extract one integer from a row

*Paper II · lines 527-553 · manuscript Theorem 4.5*

Substitute the diagonal coefficients of $\mathscr C_m[Q_V]$ into the binomial transform. The minus sign comes from $G_m(y)=-H_m[Q_V]{}(y)/V$.

$$
C_n(y)=\frac12\binom{2n}{n}-\frac1V\sum_{m=1}^n\binom{2n}{n+m}[t^m]\mathscr C_m[Q_V]{}(t,y).
$$

After [C8](#p8) gives $\mathtt{Pal}_n$, fix $0\le k\le2n$. Write $q=2n+1$ and choose a primitive $`q`$th root $\zeta_q$, labeled $\omega$ in the diagram and the Lean statement. This $q$ counts samples. It is independent of the seventh roots in [section 10](#p10).

### The two equivalent readings in C9

Let $k_q=\mathbb Q(\zeta_q)$. Take the field trace from $k_q(y)$ down to $k_q(y^q)$. The bracketed quantity simplifies to $\mathtt{Pal}_n(y)y^{-k}$.

```math
a_{n,k}=\frac{1}{q}\mathrm{Tr}_{k_q(y)/k_q(y^q)}\left(\frac{C_n(y)}{y^k(1-y)^n}\right).
```

Over the complex numbers the same coefficient is a finite Fourier average. The samples are complex arguments of the **polynomial**, including $\zeta=1$. They require no physical measurements.

$$
a_{n,k}=\frac1{2n+1}\sum_{\zeta^{2n+1}=1}\zeta^{-k}\mathtt{Pal}_n(\zeta),\qquad 0\le k\le2n.
$$

![For row two, the five phases in the average select the coefficient 8 at degree three.](figures/fourier.svg)

> **Why $2n+1$ values suffice**
>
> A monomial $y^\ell$ contributes a phase sum of frequency $\ell-k$. Its average vanishes unless $q$ divides $\ell-k$. Since both indices lie between $0$ and $2n$, only $\ell=k$ survives. One could not separate the endpoints with only $2n$ equally spaced roots.


---

<a name="p13"></a>

## 13 · What a folded zero remembers

*Background · lines 216 and 242-254 · manuscript sections 4.1 and 7.1*

The next three names give a geometric interpretation of the binomial transform. None occurs in the dependency graph of the ten target statements.

<a name="d32"></a>

[`yE` · L216](../3d-ising-lean/Challenges/PaperII.lean#L216) *(background)*

The element $y$ of $E=\mathbb Q(y)$ supplies the temperature symbol in the folded-zero construction. Here $1-y$ is a nonzero rational function.

<a name="d38"></a>

[`AV` · L249](../3d-ising-lean/Challenges/PaperII.lean#L249) *(background)*

$A_V=E[Z]/(Q_V(Z,y))$ is a finite algebra in which the class of $Z$ satisfies the partition polynomial. It packages the zeros together. A quotient by a reducible polynomial need not be a field.

<a name="d39"></a>

[`alphaV` · L252](../3d-ising-lean/Challenges/PaperII.lean#L252) *(background)*

Write $Z$ for the class of the variable. It is invertible since $Q_V$ has constant coefficient one. The expression below assigns the same value to $Z$ and $Z^{-1}$. The Lean name `alphaV` refers to this object. The specific-heat exponent $\alpha$ enters later.

$$
\Omega=\frac{2+Z+Z^{-1}}{1-y}=\frac{(1+Z)^2}{(1-y)Z}.
$$

![Two complex-conjugate points on the unit circle fold to one real point between zero and one.](figures/fold.svg)

For $\theta=\pm60^\circ$, both values give $\lambda=3/4$.

### How this becomes a physical moment

For physical $0<y<1$, the Lee-Yang circle theorem puts the finite-volume zeros on $Z=e^{i\theta}$. The rescaled value $\lambda=(1-y)\Omega/4=\cos^2(\theta/2)$ lies in $[0,1]$. The average of $\lambda^n$ over the zeros gives the finite-volume moment. For $L>2n$ it equals the row moment in [section 14](#p14).

> **The point of folding**
>
> High powers suppress $\lambda<1$ and emphasize zeros near $Z=1$, the zero-field point. This is why the large-order tail can reveal a magnetic transition. At $y=1$ use the row formula directly to avoid division by zero.


---

<a name="p14"></a>

## 14 · The pressure in any real field

*Paper II · lines 262-277 and 560-587 · manuscript Theorem 6.1*

<a name="c13"></a>

**C13**  [`pressure_in_magnetic_field` · L560](../3d-ising-lean/Challenges/PaperII.lean#L560) · [Proof](../3d-ising-lean/Ising/PaperII/Results/Pressure/FieldSeriesAndRemainder.lean#L239)

For every $0<y\le1$ and $h\in\mathbb R$, finite periodic pressures converge to $\psi_{3\mathrm D}(y,h)$. A single series over the rows represents this function, even at zero field.

$$
\boxed{\displaystyle\psi_{3\mathrm D}(y,h)=\log(2\cosh h)-\frac34\log y-\sum_{n\ge1}\frac{\mathtt{Pal}_n(y)}{n}\left(\frac{1-y}{4\cosh^2 h}\right)^n.}
$$

<a name="d40"></a>

[`Bval` · L264](../3d-ising-lean/Challenges/PaperII.lean#L264)

Evaluate the symbolic polynomial $\mathtt{Pal}_n$ at a real temperature coordinate. At $y=1/2$, for example, $\mathtt{Pal}_1(1/2)=7/4$ and $\mathtt{Pal}_2(1/2)=155/16$.

<a name="d41"></a>

[`xiOf` · L267](../3d-ising-lean/Challenges/PaperII.lean#L267)

$\xi=\xi_0 w=(1-y)/(4\cosh^2 h)$ with $\xi_0=(1-y)/4$ and $`w=\mathrm{sech}^2\,h`$. It is even in $h$. Increasing $|h|$ shrinks the expansion variable because strong fields favor one orientation.

<a name="d42"></a>

[`truncatedPressure` · L271](../3d-ising-lean/Challenges/PaperII.lean#L271)

$\psi^{[N]}(y,h)$ keeps rows $1,\ldots,N$ in the boxed equation. It is a partial sum for the infinite-volume function. The finite cube pressure $\psi_V$ uses a box of side $L$ and includes all its configurations.

<a name="d43"></a>

[`moment` · L277](../3d-ising-lean/Challenges/PaperII.lean#L277)

$m_n(y)=2\xi_0^n \mathtt{Pal}_n(y)$ for $n\ge1$. These moments describe the folded zeros. The subscript distinguishes $m_n$ from the field response $m(y,h)$.

### A form that makes the physics visible

Put $`w=\mathrm{sech}^2\,h`$. The independent-spin term, the aligned bond energy and the row correction separate as

$$
\psi_{3\mathrm D}(y,h)=\log(2\cosh h)+3K-\frac12\sum_{n\ge1}\frac{m_n(y)}{n}w^n.
$$

> **Check the endpoint**
>
> At $y=1$ the coupling is zero and $\xi=0$. The formula reduces to $\log(2\cosh h)$, just as it must for independent spins. At $h=0$ the field factor $w$ is one, so all orders matter.


---

<a name="p15"></a>

## 15 · How much can the omitted rows change?

*C13 · lines 567-587 · manuscript sections 5.4-5.5 and 6.1*

The correction series converges absolutely at each point and uniformly on the full product $(0,1]\times\mathbb R$. For every $N\ge1$ the partial pressure is an upper bound.

```math
0\le \psi^{[N]}(y,h)-\psi_{3\mathrm D}(y,h)\le\frac{w^{N+1}}{\sqrt N},\qquad w=\mathrm{sech}^2\,h.
```

![The graph shows the C13 error bound for four retained rows as the field changes. The bound is largest at zero field.](figures/tail.svg)

For $N=4$, the bounds at $h=0,0.5,1$ are approximately $0.5000$, $0.1504$ and $0.00653$.

### Put the first two rows to work

At $y=1/2$ and $h=0$ we have $\xi=1/8$. Substituting the rows computed in [section 8](#p8) gives

$$
\psi^{[2]}(1/2,0)=\frac74\log 2-\frac{7}{4}\cdot\frac18-\frac{155}{32}\cdot\frac1{64}\approx0.918574.
$$

The true pressure lies between $\psi^{[2]}-1/\sqrt2$ and $\psi^{[2]}$. The bound is rigorous but wide at this order. It does not say that the actual error is as large as $1/\sqrt2$.

> **Where uniformity comes from**
>
> The folded zeros give $0\le m_n(y)\le1/\sqrt{n+1}$. Each omitted term is bounded by $w^n/(2n^{3/2})$. Pull out $w^{N+1}$ and bound the remaining tail by an integral. The bound works for every temperature in the stated range, even when $w=1$.

The decimal illustrates this example. The challenge certifies the inequality for all admissible inputs.


---

<a name="p16"></a>

## 16 · Can high fields determine low fields?

*C16, clauses 1-2 · lines 279-294 and 593-621 · manuscript Theorem 6.2*

<a name="c16"></a>

**C16**  [`pressure_germ_and_recovery` · L593](../3d-ising-lean/Challenges/PaperII.lean#L593) · [Proof](../3d-ising-lean/Ising/PaperII/Results/Pressure/PressureGerm.lean#L60)

At fixed $0<y\le1$, a large positive field puts $t$ near zero. A **germ** records just the function near this point. Subtract the all-plus contribution $3K+h$ before studying the pressure there.

<a name="d44"></a>

[`fy` · L283](../3d-ising-lean/Challenges/PaperII.lean#L283)

The complex Newton series has an actual sum on $|t|<1$. C16 makes $f_y$ holomorphic there, with $f_y(0)=0$. Along the physical segment $0<t<1$ it satisfies

$$
f_y(t)=-\sum_{m\ge1}\frac{G_m(y)}{m}t^m=\psi_{3\mathrm D}(y,h)-3K-h,\qquad t=e^{-2h},\quad h>0.
$$

<a name="d45"></a>

[`taylorAtZero` · L286](../3d-ising-lean/Challenges/PaperII.lean#L286)

The Taylor series of $F$ at zero stores $F^{(m)}(0)/m!$ as its $`m`$th coefficient. Equality of every coefficient fixes the local behavior of analytic functions.

<a name="d46"></a>

[`IsExactPressureGerm` · L292](../3d-ising-lean/Challenges/PaperII.lean#L292)

A candidate $F$ must be analytic at zero and agree with the normalized pressure at arbitrarily large positive fields. C16 shows this is equivalent to agreeing with $f_y$ throughout some neighborhood of zero.

![Positive fields approach zero in the fugacity disk as the field increases. Zero field is reached radially from inside the disk.](figures/disk.svg)

> **When local agreement extends**
>
> For $F$ holomorphic throughout the disk, a common germ, matching Taylor coefficients, or exact agreement on a field interval $(a,b)$ with $0\le a<b$ gives equality throughout the disk by the identity theorem. Changing only $F(1/2)$ would preserve the germ but destroy holomorphy on the disk.

Spin reversal handles $h<0$ by replacing $h$ with $|h|$. At $h=0$ use the radial limit $f_y(t)\to\psi_{3\mathrm D}(y,0)-3K$ as $t\uparrow1$. No holomorphic extension through $t=1$ is required.


---

<a name="p17"></a>

## 17 · Can one recover the entire table?

*C16, clauses 3-7 · lines 622-671 · manuscript Theorem 6.2*

There are two inverse problems. A pressure germ at one temperature gives the **values** $`\mathtt{Pal}_n(y)`$. Determining the individual **coefficients** $`a_{n,k}`$ requires more information.

### 3-4  /  Recover values

For $0<y<1$, $\xi=(1-y)t/(1+t)^2$ has nonzero derivative at zero. Its local inverse $t_y(\xi)$ satisfies

$$
t_y(0)=0,\qquad (1-y)t_y(\xi)=\xi(1+t_y(\xi))^2.
$$

The Taylor series of this inverse is also the unique formal solution with zero constant term. Equation (6.4) recovers each value from the normalized pressure germ $f_y$.

```math
\mathtt{Pal}_n(y)=n[\xi^n]\{\log(1+t_y(\xi))-f_y(t_y(\xi))\},\qquad n\ge1.
```

The formal version uses the Taylor series of $f_y$ and the formal logarithm. At $y=1$ the whole map collapses to $\xi=0$, so this inversion cannot work.

### 5-6  /  Recover coefficients

**Infinitely many temperatures**

Values on any infinite set of distinct $y\in(0,1)$ determine the **real** coefficients. A nonzero polynomial has only finitely many roots.

**One transcendental value**

At one $y\in(0,1)$ transcendental over $\mathbb Q$, exact values determine the **integer** coefficients. Two different integer rows would give a nonzero polynomial vanishing at $y$.

### 7  /  Return to pressure

Conversely, the complete integer table gives every $`\mathtt{Pal}_n(y)`$ by finite evaluation, then [C13](#p14) gives $`\psi_{3\mathrm D}(y,h)`$ for $0<y\le1$ and every real field.

> **Is one high-precision measurement enough?**
>
> No. The single-temperature conclusion requires an exact germ at a transcendental $y$ and an integer coefficient model. A finite list of noisy measurements supplies neither an infinite Taylor series nor an exact real number.


---

<a name="p18"></a>

## 18 · What would a differential equation say?

*Paper II · lines 296-327 · manuscript section 6.5*

Could a differential equation generate the magnetic response? Even a nonlinear equation involving many derivatives is subject to the obstruction in C69.

### A test for a series $g(x)$

Ask whether some nonzero polynomial $P$ and finite order $r$ make the identity

$$
P\big(x,g(x),g'(x),\ldots,g^{(r)}(x)\big)=0
$$

hold coefficient by coefficient. The coefficients of $P$ may lie in a specified field of constants. Rational functions of $x$ are allowed after clearing denominators. A linear homogeneous equation is just one possible case.

<a name="d47"></a>

[`E0` · L304](../3d-ising-lean/Challenges/PaperII.lean#L304)

$E_0=\mathbb C((y))$ is the field of formal Laurent series in the temperature symbol $y$. Its elements may have finitely many negative powers. They are constants for differentiation in the **outer** variable $x$.

<a name="d48"></a>

[`toE0` · L307](../3d-ising-lean/Challenges/PaperII.lean#L307)

Embed $\mathbb Q[y]$ into $E_0$. The coefficients of $f$, $\mathcal F$ and $\mathcal B$ remain symbolic. All powers of $y$ retain their meaning.

<a name="d49"></a>

[`IsDiffAlgebraic` · L313](../3d-ising-lean/Challenges/PaperII.lean#L313)

The predicate asks for such a polynomial relation over $E_0(x)$. Lean indexes derivative slots by natural numbers. A polynomial uses only finitely many slots, with slot zero holding $g$.

<a name="d50"></a>

[`IsDiffAlgebraicOver` · L320](../3d-ising-lean/Challenges/PaperII.lean#L320)

This version keeps the coefficient field arbitrary. The fixed-temperature conclusions of [C69](#p21) take the field to be $\mathbb C$.

<a name="d51"></a>

[`specAt` · L326](../3d-ising-lean/Challenges/PaperII.lean#L326)

Substitute one value $y_0$ into a polynomial coefficient. When $y_0$ is transcendental over $\mathbb Q$, a nonzero rational polynomial cannot vanish there. This lets the specialization argument preserve algebraic information about the coefficients.

> **Does an infinite series automatically fail the test?**
>
> No. The series for $e^x$ has infinitely many nonzero terms and satisfies $g'-g=0$. Differential transcendence rules out even nonlinear polynomial equations of the displayed form. It is compatible with the exact reconstruction in C9.


---

<a name="p19"></a>

## 19 · What changes when loops disappear?

*Paper II · lines 329-358 and 377-378 · manuscript section 6.4*

A simple cubic lattice and a six-regular tree have identical first neighborhoods. Walking around a square reveals a difference that a count of neighbors cannot see.

![Two degree-six neighborhoods. On the cubic lattice two paths meet to form a square. On the tree the same turns end at different vertices.](figures/hosts.svg)

<a name="d52"></a>

[`CubicSite` · L336](../3d-ising-lean/Challenges/PaperII.lean#L336)

A point of $\mathbb Z^3$ has three integer coordinates. This infinite lattice has no periodic identification.

<a name="d53"></a>

[`cubicUnit` · L339](../3d-ising-lean/Challenges/PaperII.lean#L339)

$e_d$ increases just coordinate $d$ by one. The three unit vectors, together with their negatives, specify the six possible steps.

<a name="d54"></a>

[`cubicLattice` · L346](../3d-ising-lean/Challenges/PaperII.lean#L346)

The nearest-neighbor graph of $\mathbb Z^3$. Steps in distinct coordinate directions commute and make elementary squares possible.

<a name="d55"></a>

[`regularTree6` · L351](../3d-ising-lean/Challenges/PaperII.lean#L351)

The comparison graph is the Cayley graph of the free group on three generators. Each generator and its inverse gives a step. A path without backtracking cannot close.

<a name="d60"></a>

[`pairWeight` · L378](../3d-ising-lean/Challenges/PaperII.lean#L378)

The pair weight $q_{\rm pair}=e^{4K}=1/y$ is the bonus for two adjacent down spins relative to two isolated flips. Lean writes this weight as $\beta$ in the block sums.

<a name="d56"></a>

[`mayerFactor` · L357](../3d-ising-lean/Challenges/PaperII.lean#L357)

The Mayer factor encodes exclusion and interaction. Coincident labels contribute $-1$, neighbors contribute $\beta-1$, and distant distinct sites contribute zero. These signed factors are weights in a series expansion.

> **From spins to a gas**
>
> Call each down spin a particle. One particle at a site has weight $ty^3$. Every neighboring pair contributes $1/y$. Their product is exactly $t^{|S|}y^{3|S|-e(S)}$ from [section 5](#p5). Comparing hosts keeps the local interaction fixed and changes the possible loops.


---

<a name="p20"></a>

## 20 · How do we count a loop correction?

*Paper II · lines 360-387 · manuscript sections 6.4-6.5*

Distinguish the small graph of interacting **labels** from the large graph of physical **sites**. Sum over placements of the first graph in the second. Labels may coincide.

<a name="d57"></a>

[`blockGraphs` · L362](../3d-ising-lean/Challenges/PaperII.lean#L362)

Choose connected graphs on $m+1$ labels that stay connected after deleting any one vertex. These blocks are the pieces left after splitting a connected graph at its articulation points. The single edge on two labels is allowed.

<a name="d58"></a>

[`mayerWeight` · L367](../3d-ising-lean/Challenges/PaperII.lean#L367)

Place the labels at sites $x_i$. Multiply the Mayer factors along the edges of the label graph $H$. The condition $i<j$ prevents doubling an undirected edge.

```math
W_G(H,x)=\prod_{\{i,j\}\in E(H)} f_G(x_i,x_j),\qquad f_G=\text{Mayer factor}.
```

<a name="d59"></a>

[`blockSum` · L374](../3d-ising-lean/Challenges/PaperII.lean#L374)

Fix label zero at a root $o$. Sum $W_G$ over blocks and all placements of the $m$ remaining labels. Fixing the root removes an infinite multiplicity from global translations.

<a name="d61"></a>

[`blockSumCubic` · L381](../3d-ising-lean/Challenges/PaperII.lean#L381)

Root the cubic sum at the origin with $\beta=e^{4K}$. Denote it by $S_{m+1,\mathbb Z^3}$.

<a name="d62"></a>

[`blockSumTree` · L384](../3d-ising-lean/Challenges/PaperII.lean#L384)

Root the tree sum at the group identity with the same weight. Denote it by $S_{m+1,T_6}$.

<a name="d63"></a>

[`latticeCorrCoeff` · L387](../3d-ising-lean/Challenges/PaperII.lean#L387)

Subtract those sums and divide by $m!$ to account for the free labels. This gives the coefficient of the density variable $r^m$ in the lattice correction.

```math
\mathcal I_y(r)=\sum_{m\ge0}\frac{S_{m+1,\mathbb Z^3}-S_{m+1,T_6}}{m!}\,r^m.
```

At small down-spin density $r$, the cubic lattice requires fugacity $t_{\rm tree}(r)e^{-\mathcal I_y(r)}$ to attain the density that the tree attains at $t_{\rm tree}(r)$. This is the physical role of the correction in the paper’s equation (6.30).

> **A square leaves a signature**
>
> The two series first differ symbolically at $m=3$. Each of three labeled four-cycles has $6\cdot4$ rooted square placements in the cubic lattice and none in the tree. Dividing by $3!$ gives $[r^3]\mathcal I_y=12(e^{4K}-1)^4$. This calculation in the library is separate from C69.


---

<a name="p21"></a>

## 21 · Which series resist every such equation?

*C69 · lines 391-392 and 679-699 · manuscript Theorem 6.6*

<a name="c69"></a>

**C69**  [`magnetic_transcendence_and_block_support` · L679](../3d-ising-lean/Challenges/PaperII.lean#L679) · [Proof](../3d-ising-lean/Ising/PaperII/Results/MagneticField/BlockSupport.lean#L29)

<a name="d64"></a>

[`minusDensity` · L392](../3d-ising-lean/Challenges/PaperII.lean#L392)

$\rho_y(t)=t f_y'(t)$ is the density of down spins on the positive-field path. Each $t$-power counts their number. From $\psi_{3\mathrm D}(y,h)=3K+h+f_y(e^{-2h})$ we get $m=1-2\rho_y$, just the mean of spins taking values $+1,-1$.

### 1  /  Fixed-order sums are finite

For every real pair weight and every order $m\ge0$, on **both** hosts the placements with nonzero total block weight have finite support. Along each edge of a contributing placement one may stay put or take one step. Connectivity confines every label to the finite radius-$`m`$ ball about the root.

### 2  /  Temperature kept symbolic

Three series are differentially transcendental separately, with no real-temperature hypothesis.

$$
f(t,y)\ \text{over }E_0(t),\qquad\mathcal F(\xi,y),\ \mathcal B(\xi,y)\ \text{over }E_0(\xi).
$$

### 3  /  Temperature fixed

For $0<y<1$ **transcendental over $\mathbb Q$**, each of these five series is differentially transcendental over the field in its row.

| Series tested | Variable | Coefficient field |
| --- | --- | --- |
| Lattice correction $\mathcal I_y$ | Density $r$ | $\mathbb C(r)$ |
| Taylor series of $f_y$ and $\rho_y$ | Fugacity $t$ | $\mathbb C(t)$ |
| Specialized $\mathcal F$ and $\mathcal B$ | Invariant $\xi$ | $\mathbb C(\xi)$ |

> **Why geometry enters**
>
> A cube of side $\ell$ contributes volume $\ell^3$ at half-boundary cost $3\ell^2$. At these costs the largest powers of $t$ in the pressure jump by ever larger amounts, which rules out a finite differential relation. The chain rule and the density equation transfer this result. Transcendence of $y$ prevents polynomial cancellations in specialization.

These are individual statements. Joint independence, a conclusion at every algebraic $y$, and a claim about derivatives in temperature would each need additional arguments.


---

<a name="p22"></a>

## 22 · Read magnetization from the tail

*C18 · lines 704-714 · manuscript Corollary 7.2*

<a name="c18"></a>

**C18**  [`magnetization_and_zero_field_remainder` · L704](../3d-ising-lean/Challenges/PaperII.lean#L704) · [Proof](../3d-ising-lean/Ising/PaperII/Results/Pressure/FieldDerivative.lean#L17)

For $0<y\le1$ and $h\ne0$, the pressure is differentiable in $h$ with $\partial_h\psi_{3\mathrm D}(y,h)=m(y,h)$. Its derivative tends to $m_{\rm sp}(y)$ as $h\downarrow0$. Two large-order tests recover that same magnetization.

```math
\begin{aligned}
\lim_{n\to\infty}\sqrt n\,m_n(y)&=\frac{m_{\rm sp}(y)}{\sqrt\pi},\\[3pt]
\lim_{N\to\infty}\sqrt N\big(\psi^{[N]}(y,0)-\psi_{3\mathrm D}(y,0)\big)&=\frac{m_{\rm sp}(y)}{\sqrt\pi}.
\end{aligned}
```

**When $m_{\rm sp}>0$**

The moments and the zero-field pressure error both have an inverse-square-root leading term. Its amplitude measures spontaneous order.

**When $m_{\rm sp}=0$**

Both scaled limits vanish. The moments and error decay faster than the inverse square root. The theorem gives no particular next power.

### Why two tails agree

At zero field $w=1$, so [the pressure expansion](#p14) gives an exact tail identity. Substituting $m_n\sim c/\sqrt n$ in the positive-amplitude case explains the common constant.

```math
\psi^{[N]}(y,0)-\psi_{3\mathrm D}(y,0)=\sum_{n>N}\frac{m_n(y)}{2n},\qquad \int_N^\infty\frac{c}{2x^{3/2}}\,dx=\frac{c}{\sqrt N}.
```

> **How a field limit reaches a coefficient**
>
> For $h>0$, $m(y,h)/\tanh h=1+\sum_{n\ge1}m_n(y)w^n$ with $`w=\mathrm{sech}^2\,h`$. As $h\downarrow0$, $w\uparrow1$. Positivity and monotonicity of the moments let a Tauberian argument convert this boundary behavior into a precise coefficient limit.

The right limit permits a cusp at zero field. At $y=1$ every positive-order moment vanishes and every truncation is exact.


---

<a name="p23"></a>

## 23 · How can finite rows locate a transition?

*C65 · lines 394-425 and 720-729 · manuscript Theorem 8.1*

<a name="c65"></a>

**C65**  [`critical_temperature_bounds` · L720](../3d-ising-lean/Challenges/PaperII.lean#L720) · [Proof](../3d-ising-lean/Ising/PaperII/Results/CriticalPhenomena/TemperatureAndHeatBounds.lean#L1115)

Compare two ways to define a coupling. One uses an infinite-volume magnetic response. The other needs only the first $N$ integer rows and a rule for selecting a polynomial root.

<a name="d67"></a>

[`critCoupling` · L413](../3d-ising-lean/Challenges/PaperII.lean#L413)

The physical threshold $K_c$ is the infimum of positive $K$ with $m_{\rm sp}(e^{-4K})>0$. C65 proves that some positive coupling orders the spins and that $K_c>0$.

<a name="d65"></a>

[`critX` · L403](../3d-ising-lean/Challenges/PaperII.lean#L403)

$X_N(y)=1+\sum_{n=1}^N m_n(y)$. This partial sum probes the growth of the response as the field goes to zero. The initial 1 is essential.

<a name="d66"></a>

[`critXPoly` · L406](../3d-ising-lean/Challenges/PaperII.lean#L406)

Clear the factors of four to obtain $4^N X_N(y)$. Lean represents this polynomial over $\mathbb Q$. For every $N\ge0$, C65 proves integrality of the coefficients and the identity for every real $y$.

$$
4^N X_N(y)=4^N+2\sum_{n=1}^N4^{N-n}(1-y)^n \mathtt{Pal}_n(y).
$$

<a name="d68"></a>

[`critRoots` · L416](../3d-ising-lean/Challenges/PaperII.lean#L416)

The admissible roots lie in $0<y<1$ and solve $\left[4^N X_N(y)\right]^4=(N+1)4^{4N}$. Since $X_N\ge1$ there, the equation sets $X_N$ equal to the positive threshold $(N+1)^{1/4}$.

<a name="d69"></a>

[`critY` · L421](../3d-ising-lean/Challenges/PaperII.lean#L421)

$y_N$ is the supremum of these roots. C65 proves the set is nonempty and contains its supremum for every $N\ge1$. This really selects the **largest** root.

<a name="d70"></a>

[`critK` · L424](../3d-ising-lean/Challenges/PaperII.lean#L424)

$K_N=-\tfrac14\log y_N$. Since increasing $K$ decreases $y$, the largest $y$ selects the first crossing when cooling from zero coupling.

> **Why the fourth root?**
>
> Below $K_c$ the partial sums stay bounded at fixed coupling. Above it they grow on the scale $\sqrt N$ by C18. The threshold $N^{1/4}$ grows between these regimes, so a crossing can locate the transition.


---

<a name="p24"></a>

## 24 · A running bound on temperature

*C65 · lines 426-429 and 729-737 · manuscript section 8.1*

C65 proves $K_N\to K_c$. It also supplies a correction that turns each finite coupling estimate into a rigorous lower bound on $K_c$.

$$
K_N\sqrt{1-(N+1)^{-1/2}}\le K_c,\qquad N\ge1.
$$

<a name="d71"></a>

[`critTBound` · L428](../3d-ising-lean/Challenges/PaperII.lean#L428)

Take reciprocals to bound the **reduced** critical temperature $k_BT_c/J=1/K_c$ from above. Keep the smallest bound seen so far. Lean indexes `Fin N` from zero, so the formula uses the orders $1$ through $N$.

$$
\lim_{N\to\infty}K_N=K_c,\qquad \lim_{N\to\infty}\min_{1\le n\le N}\frac{1}{K_n\sqrt{1-(n+1)^{-1/2}}}=\frac{k_BT_c}{J}.
$$

### One row, end to end

With $\mathtt{Pal}_1(y)=1+y+y^2$ the first moment and crossing reduce to

$$
m_1=\frac{1-y^3}{2},\qquad X_1=\frac{3-y^3}{2}=2^{1/4}.
$$

It follows that $y_1=(3-2\cdot2^{1/4})^{1/3}$. The numbers below are rounded. In particular, the exact upper bound is $1/(K_1\sqrt{1-2^{-1/2}})\approx46.63297$.

![The first root is about 0.85343, the first coupling about 0.03962 and the first reduced-temperature upper bound about 46.63.](figures/firstbound.svg)

> **What makes the estimate rigorous?**
>
> The moment sum bounds the spontaneous magnetization at a crossing. Combining it with a lower bound on spontaneous order for $K>K_c$ gives the factor $\sqrt{1-(N+1)^{-1/2}}$. Bounded response away from the transition on the high-temperature side controls the other direction. The running minimum makes the temperature bounds nonincreasing.

This first bound is loose. C65 proves that the bounds decrease or stay fixed and that $K_N$ converges. It makes no monotonicity claim for $K_N$ itself.


---

<a name="p25"></a>

## 25 · A different construction uses one row

*Background · lines 448-463 · manuscript Theorem 8.2*

Two background definitions estimate the temperature coordinate $y_c=e^{-4K_c}$ using just the row numbered $n^2$. This construction is separate from C65 and from both exponent formulas.

<a name="d75"></a>

[`critRowBracket` · L457](../3d-ising-lean/Challenges/PaperII.lean#L457) *(background)*

For $n\ge1$, take the entries $a_{n^2,k}$ of that one row. Divide each by a binomial coefficient, sum exactly over $0\le k\le2n^2$, then multiply by a rational scale factor.

```math
\widehat y_n^{\,n+2}=\frac{8(n+1)(n+2)}{4^{n^2}}\sum_{k=0}^{2n^2}\frac{a_{n^2,k}}{\binom{n^2+n+k+1}{n^2+1}}.
```

<a name="d76"></a>

[`critRowY` · L463](../3d-ising-lean/Challenges/PaperII.lean#L463) *(background)*

Equation (8.8) defines $\widehat y_n$ by taking the real $`(n+2)`$th root of the bracket above. This sequence probes where the high-order moments cease to be small. Its convergence is a separate result in the manuscript.

### Why binomial denominators?

The weights encode a temperature average. In the integral below, $y^n$ favors larger $y$ while the high-order moment suppresses contributions well inside the disordered regime.

```math
\widehat y_n^{\,n+2}=4(n^2+1)(n+1)(n+2)\int_0^1 y^n m_{n^2}(y)\,dy.
```

Expanding the moment into powers of $y$ gives elementary beta integrals. Their binomial factors are exactly those in the bracket.

> **Is $\widehat y_1$ the root in the previous section?**
>
> No. Substituting the row $(1,1,1)$ gives $\widehat y_1^3=12(1/3+1/6+1/10)=36/5$. Its cube root exceeds 1. In contrast, the root $y_1$ used in C65 lies in $(0,1)$. A low-order one-row estimate need not itself be a physical temperature coordinate.

> **Which input should we use next?**
>
> The next sections use $y_N=$ `critY N`, the largest admissible root built from **all** rows through $N$. Neither of the two definitions in this section enters the ten challenge statements.


---

<a name="p26"></a>

## 26 · Measure curvature at a fixed step

*C67 · lines 438-444, 468 and 741-744 · manuscript (8.11)*

<a name="c67"></a>

**C67**  [`heat_difference_error` · L741](../3d-ising-lean/Challenges/PaperII.lean#L741) · [Proof](../3d-ising-lean/Ising/PaperII/Results/CriticalPhenomena/TemperatureAndHeatBounds.lean#L1189)

Approach the transition at zero field from the hot side. Put $\tau=1-K/K_c=(T-T_c)/T$. Then $0<\tau<1$, and cooling toward $T_c$ sends $\tau$ down to zero.

<a name="d72"></a>

[`heatP` · L438](../3d-ising-lean/Challenges/PaperII.lean#L438)

$p(\tau)=\psi_{3\mathrm D}(e^{-4K_c(1-\tau)},0)$ is the exact pressure along this path. Its curvature measures the response of the energy to temperature.

<a name="d73"></a>

[`heatPN` · L441](../3d-ising-lean/Challenges/PaperII.lean#L441)

$p_N(\tau)=\psi^{[N]}(y_N^{1-\tau},0)$ uses the first $N$ rows twice. They determine both the approximate temperature scale $K_N$ and the truncated pressure. The input requires no knowledge of $K_c$.

<a name="d74"></a>

[`secondDiff` · L444](../3d-ising-lean/Challenges/PaperII.lean#L444)

Equation (8.11) measures curvature around $2d$. Constants and linear trends cancel.

$$
H_N(d)=\frac{p_N(d)-2p_N(2d)+p_N(3d)}{d^2},\qquad 0<d<1/3.
$$

Lean's `secondDiff` applies the same operation to any function. We write $H(d)$ for the result on the exact pressure $p$.

<a name="d77"></a>

[`heatD` · L468](../3d-ising-lean/Challenges/PaperII.lean#L468)

$D(d)=p(d)-2p(2d)+p(3d)=d^2H(d)$ keeps the unscaled difference for the three-term formula in [section 28](#p28).

![The three samples have weights 1, minus 2 and 1. The step must satisfy 3d less than 1 so all samples are inside the hot phase.](figures/stencil.svg)

For $N\ge1$ and $0<d<1/3$, C67 gives an **unconditional** error bound.

```math
\left|d^2H_N(d)-D(d)\right|\le 2/\sqrt N+12\,|K_N-K_c|.
```

> **Where the two errors come from**
>
> C13 puts each truncation error in $[0,1/\sqrt N]$, so their weighted sum has magnitude at most $2/\sqrt N$. Three bonds per site bound the pressure change by three times the coupling change. The absolute weights sum to four, giving $12|K_N-K_c|$.

Dividing by $d^2$ gives the form of the bound in C67. C65 now implies convergence at each fixed step. Shrinking $d$ amplifies both errors by $d^{-2}$, so this bound alone gives no arbitrary simultaneous limit.


---

<a name="p27"></a>

## 27 · Compare two step sizes

*C110 · lines 746-775 · manuscript (8.10) and (8.12)*

<a name="c110"></a>

**C110**  [`critical_exponent_from_differences_power_law` · L760](../3d-ising-lean/Challenges/PaperII.lean#L760) · [Proof](../3d-ising-lean/Ising/PaperII/Results/CriticalPhenomena/PowerLawExponent.lean#L158)

How could a sequence of pressure values reveal a singular heat capacity? The first method compares the same curvature measurement at two scales.

### The extra physical assumption

At zero field, the specific heat per spin in units of $k_B$ is $K^2\partial_K^2\psi_{3\mathrm D}$. Equation (8.10) assumes a one-sided power law with a positive amplitude and exponent.

$$
\frac{c(T,0)}{k_B}=(1-\tau)^2 p''(\tau)\sim A_+\tau^{-\alpha}\qquad(\tau\downarrow0),\quad A_+>0,\ \alpha>0.
$$

Here $\sim$ means the ratio tends to one. The **whole** of C110 assumes this law. Whether the law holds and the numerical value of $\alpha$ both lie outside the conclusion.

### What the theorem recovers

```math
\boxed{\displaystyle\alpha=\lim_{q\to\infty}\lim_{N\to\infty}\frac{\log\left[H_N(1/q)/H_N(2/q)\right]}{\log 2}}
```

![First increase the row cutoff N at each sufficiently large fixed q. Then increase q to approach the transition.](figures/limits.svg)

For every sufficiently large integer $q$, both differences are positive for all sufficiently large $N$, and the inner limit exists. The required cutoff may depend on $q$. Taking $q>6$ puts both sets of samples in $(0,1)$ but does not by itself guarantee positivity.

> **Why the amplitude disappears**
>
> $H(d)$ is a weighted average of $p''$ over $[d,3d]$ with triangular weight. Under (8.10) it scales as $C d^{-\alpha}$ for some $C>0$. Doubling the step multiplies this by $2^{-\alpha}$. The ratio cancels $C$, and the logarithm extracts $\alpha$.

The Lean witness `Lq` stores the inner limits for all sufficiently large $q$. Its values at small $q$ play no role.


---

<a name="p28"></a>

## 28 · Use three neighboring terms

*C106 · lines 471-486 and 776-801 · manuscript (8.13)*

<a name="c106"></a>

**C106**  [`heat_three_terms_from_finite_rows` · L780](../3d-ising-lean/Challenges/PaperII.lean#L780) · [Proof](../3d-ising-lean/Ising/PaperII/Results/CriticalPhenomena/FiniteRowExponent.lean#L58)

### Two unconditional results

The exact pressure $p$ is twice continuously differentiable throughout $0<\tau<1$. For every fixed integer $j\ge4$, the finite values below converge to $b_j$ as $N\to\infty$. The restriction keeps $3/j<1$.

<a name="d78"></a>

[`heatB` · L471](../3d-ising-lean/Challenges/PaperII.lean#L471)

$b_j=j^{-1}\lim_{N\to\infty}H_N(1/j)=jD(1/j)$ rescales the curvature by the distance scale $1/j$.

<a name="d79"></a>

[`heatBN` · L475](../3d-ising-lean/Challenges/PaperII.lean#L475)

$b_{N,j}=H_N(1/j)/j$ uses the same rescaling on the finite pressure. Its input consists of the row data and the indices $N,j$.

### A quotient for any sequence $b$

<a name="d80"></a>

[`heatThreeDenom` · L479](../3d-ising-lean/Challenges/PaperII.lean#L479)

For the denominator of Eq. (8.13) we use the shorthand $\Delta_j(b)$. It compares the product of the two neighbors with the square of the middle term. Its sign matters because the next operation is division.

$$
\Delta_j(b)=(j+1)b_{j-1}b_{j+1}-jb_j^2.
$$

<a name="d81"></a>

[`heatThree` · L484](../3d-ising-lean/Challenges/PaperII.lean#L484)

The paper writes $A_j$ for the expression below on the exact sequence. To show the dependence on the input, we write $A_j(b)$ and use $A_j(b_N)$ for a common finite cutoff. Multiplying every term by the same nonzero constant leaves the quotient unchanged.

$$
A_j=\frac{j^2b_j^2-(j^2-1)b_{j-1}b_{j+1}}{(j+1)b_{j-1}b_{j+1}-jb_j^2}.
$$

### What follows under (8.10)

Assuming the power law in [section 27](#p27), C106 gives $\alpha<1$. Write $b_N=(b_{N,j})_j$. For all sufficiently large $j$, $b_j>0$ and $\Delta_j(b)>b_j^2$. At each such $j$, the finite denominator $\Delta_j(b_N)$ is positive for all sufficiently large $N$, and

$$
\lim_{N\to\infty}A_j(b_N)=A_j,\qquad \alpha=\lim_{j\to\infty}A_j.
$$

> **Why separate the claims?**
>
> For $j\ge5$ all three individual terms have unconditional limits. That alone cannot justify dividing by their limiting denominator. The positivity conclusion above supplies the missing step. The idea behind the formula is in [section 29](#p29).


---

<a name="p29"></a>

## 29 · How three terms detect a power

*C106 · the idea behind (8.13) · manuscript section 8.2*

The quotient measures curvature in the logarithm of a sequence. This is how it can distinguish exponents without knowing the amplitude.

### Why the exponent must be below one

There are three bonds per spin, so $|p'|\le3K_c$ in the hot phase. If $p''(\tau)\sim A_+\tau^{-\alpha}$ with $\alpha\ge1$ and $A_+>0$, its integral would diverge at zero and force $p'$ to be unbounded. Thus (8.10) implies $0<\alpha<1$.

### Why the middle term is squared

Let $b(x)=xD(1/x)$. Under the same assumption it behaves like a positive constant times $x^{\alpha-1}$. The key extra control concerns the curvature of $\log b$.

$$
x^2(\log b)''(x)\longrightarrow 1-\alpha,\qquad R_j=\frac{b_{j-1}b_{j+1}}{b_j^2}=1+\frac{1-\alpha}{j^2}+o(j^{-2}).
$$

Indeed $\log R_j$ is a centered second difference. After dividing the quotient by $b_j^2$ above and below, the numerator becomes $j^2-(j^2-1)R_j\to\alpha$ and the denominator becomes $(j+1)R_j-j\to1$.

### A classroom example with a known answer

Try $`b_j^*=j^{a-1}`$ with $`a=1/2`$. Then $`R_j^*=(1-1/j^2)^{a-1}`$. Insert this ratio into the quotient and watch the result approach the exponent chosen in advance.

For the test sequence with exponent one half, the three-term quotient increases from 0.44949 at index 5 to 0.49750 at index 100.

| Index $j$ | 5 | 10 | 20 | 50 | 100 |
| --- | ---: | ---: | ---: | ---: | ---: |
| $A_j$ | 0.44949 | 0.47494 | 0.48749 | 0.49500 | 0.49750 |

> **What this example checks**
>
> These values use a made-up sequence. They illustrate the cancellation in the formula and give no estimate for the Ising exponent. The leading term of $b_j$ alone cannot control second differences of its logarithm. The pressure argument supplies that stronger control.


---

<a name="p30"></a>

## 30 · What information do we really have?

*Exercises · C8, C9, C13, C16, C18, C65, C67, C110 and C106*

Cover the answers and ask which theorem is needed. Each question changes just one input or one order of limits.

> **1  /  If $L=5$, how many complete rows are guaranteed?**
>
> Two. C9 needs $2n<L$. The one cube yields $G_1$ and $G_2$, hence both rows. C8 gives degree at most four for the second row. Five phase samples suffice for its five entries.

> **2  /  Can two rows recover the zero-field pressure at all temperatures?**
>
> They give an upper bound and a controlled interval by C13. At $y=1$ the answer is exact because $\xi=0$. At a general $y$ the omitted tail still contributes.

> **3  /  Can an exact germ at $y=1/2$ identify every integer coefficient?**
>
> C16 recovers every value $\mathtt{Pal}_n(1/2)$. For a single row, adding $2y-1$ changes integer coefficients while leaving that value fixed. The transcendence condition excludes this ambiguity.

> **4  /  If $`\sqrt n\,m_n`$ tends to zero, what follows?**
>
> C18 gives $m_{\rm sp}=0$ and a zero-field error $o(N^{-1/2})$. These facts alone do not distinguish a critical point from a whole region without spontaneous order.

> **5  /  Is the smallest root the first one met on cooling?**
>
> No. Cooling increases $K$ and decreases $y=e^{-4K}$. C65 chooses the largest admissible $y_N$. The running minimum is taken later, over the corrected temperature bounds.

> **6  /  May we substitute $q=N$ in the exponent formula?**
>
> C67 at $d=1/N$ would multiply the error bound by $N^2$. The hypotheses give no such rate of convergence. C110 and the conditional part of C106 each fix the step while $N$ tends to infinity.

One last distinction for discussion. C69 rules out finite polynomial differential equations in specified variables. C13 supplies a convergent series. These two statements are compatible.


---

<a name="p31"></a>

## 31 · Definition index  /  1-41

*In declaration order · the rightmost number is the section in this guide*

| No. | Lean declaration | Line | Section |
| ---: | --- | ---: | ---: |
| 1 | [`RatFn`](#d1) | [L42](../3d-ising-lean/Challenges/PaperII.lean#L42) | [9](#p9) |
| 2 | [`ratVar`](#d2) | [L45](../3d-ising-lean/Challenges/PaperII.lean#L45) | [9](#p9) |
| 3 | [`Torus`](#d3) | [L50](../3d-ising-lean/Challenges/PaperII.lean#L50) | [3](#p3) |
| 4 | [`torusGraph`](#d4) | [L55](../3d-ising-lean/Challenges/PaperII.lean#L55) | [3](#p3) |
| 5 | [`Adjacency instance`](#d5) | [L59](../3d-ising-lean/Challenges/PaperII.lean#L59) | [3](#p3) |
| 6 | [`torusPartitionFn`](#d6) | [L65](../3d-ising-lean/Challenges/PaperII.lean#L65) | [3](#p3) |
| 7 | [`finitePressure`](#d7) | [L71](../3d-ising-lean/Challenges/PaperII.lean#L71) | [4](#p4) |
| 8 | [`couplingOf`](#d8) | [L75](../3d-ising-lean/Challenges/PaperII.lean#L75) | [4](#p4) |
| 9 | [`pressure3D`](#d9) | [L81](../3d-ising-lean/Challenges/PaperII.lean#L81) | [4](#p4) |
| 10 | [`magnetization`](#d10) | [L85](../3d-ising-lean/Challenges/PaperII.lean#L85) | [4](#p4) |
| 11 | [`spontaneousMag`](#d11) | [L89](../3d-ising-lean/Challenges/PaperII.lean#L89) | [4](#p4) |
| 12 | [`edgesIn`](#d12) | [L103](../3d-ising-lean/Challenges/PaperII.lean#L103) | [5](#p5) |
| 13 | [`Qpoly`](#d13) | [L109](../3d-ising-lean/Challenges/PaperII.lean#L109) | [5](#p5) |
| 14 | [`QV`](#d14) | [L116](../3d-ising-lean/Challenges/PaperII.lean#L116) | [5](#p5) |
| 15 | [`logDerivCoeff`](#d15) | [L122](../3d-ising-lean/Challenges/PaperII.lean#L122) | [6](#p6) |
| 16 | [`newtonSum`](#d16) | [L127](../3d-ising-lean/Challenges/PaperII.lean#L127) | [6](#p6) |
| 17 | [`G`](#d17) | [L132](../3d-ising-lean/Challenges/PaperII.lean#L132) | [6](#p6) |
| 18 | [`fSeries`](#d18) | [L136](../3d-ising-lean/Challenges/PaperII.lean#L136) | [6](#p6) |
| 19 | [`Cpoly`](#d19) | [L142](../3d-ising-lean/Challenges/PaperII.lean#L142) | [7](#p7) |
| 20 | [`Bpoly`](#d20) | [L148](../3d-ising-lean/Challenges/PaperII.lean#L148) | [7](#p7) |
| 21 | [`calF`](#d21) | [L151](../3d-ising-lean/Challenges/PaperII.lean#L151) | [7](#p7) |
| 22 | [`calB`](#d22) | [L154](../3d-ising-lean/Challenges/PaperII.lean#L154) | [7](#p7) |
| 23 | [`KummerBase`](#d23) | [L164](../3d-ising-lean/Challenges/PaperII.lean#L164) | [9](#p9) |
| 24 | [`kT`](#d24) | [L167](../3d-ising-lean/Challenges/PaperII.lean#L167) | [9](#p9) |
| 25 | [`kY`](#d25) | [L170](../3d-ising-lean/Challenges/PaperII.lean#L170) | [9](#p9) |
| 26 | [`evalTY`](#d26) | [L173](../3d-ising-lean/Challenges/PaperII.lean#L173) | [9](#p9) |
| 27 | [`KummerField`](#d27) | [L181](../3d-ising-lean/Challenges/PaperII.lean#L181) | [10](#p10) |
| 28 | [`zVar`](#d28) | [L186](../3d-ising-lean/Challenges/PaperII.lean#L186) | [10](#p10) |
| 29 | [`KummerBaseField`](#d29) | [L191](../3d-ising-lean/Challenges/PaperII.lean#L191) | [10](#p10) |
| 30 | [`incidenceProduct`](#d30) | [L198](../3d-ising-lean/Challenges/PaperII.lean#L198) | [10](#p10) |
| 31 | [`Ey`](#d31) | [L213](../3d-ising-lean/Challenges/PaperII.lean#L213) | [11](#p11) |
| 32 | [`yE`](#d32) (background) | [L216](../3d-ising-lean/Challenges/PaperII.lean#L216) | [13](#p13) |
| 33 | [`intToE`](#d33) | [L219](../3d-ising-lean/Challenges/PaperII.lean#L219) | [11](#p11) |
| 34 | [`QE`](#d34) | [L223](../3d-ising-lean/Challenges/PaperII.lean#L223) | [11](#p11) |
| 35 | [`evalRot`](#d35) | [L226](../3d-ising-lean/Challenges/PaperII.lean#L226) | [11](#p11) |
| 36 | [`cycFactor`](#d36) | [L232](../3d-ising-lean/Challenges/PaperII.lean#L232) | [11](#p11) |
| 37 | [`cycNorm`](#d37) | [L240](../3d-ising-lean/Challenges/PaperII.lean#L240) | [11](#p11) |
| 38 | [`AV`](#d38) (background) | [L249](../3d-ising-lean/Challenges/PaperII.lean#L249) | [13](#p13) |
| 39 | [`alphaV`](#d39) (background) | [L252](../3d-ising-lean/Challenges/PaperII.lean#L252) | [13](#p13) |
| 40 | [`Bval`](#d40) | [L264](../3d-ising-lean/Challenges/PaperII.lean#L264) | [14](#p14) |
| 41 | [`xiOf`](#d41) | [L267](../3d-ising-lean/Challenges/PaperII.lean#L267) | [14](#p14) |

### A short Lean reading key

| Lean expression | How to read it |
| --- | --- |
| `Finset.range N` | The integers $0,\ldots,N-1$. With an index shift by 1 they select exactly $N$ positive orders. |
| `Icc 1 N`, `Ioc 0 1`, `Ioo 0 1` | The intervals $[1,N]$, $(0,1]$, $(0,1)$ in the indicated number system. |
| `coeff`, `aeval` | Extract one coefficient, or evaluate a polynomial at a point. |
| `limUnder`, `deriv`, `tsum` | Lean can name a limit, derivative or infinite sum before proving it exists. Look for `Tendsto`, `HasDerivAt` and `HasSum`. |


---

<a name="p32"></a>

## 32 · Definition index  /  42-81

*In declaration order · five entries are marked as background*

| No. | Lean declaration | Line | Section |
| ---: | --- | ---: | ---: |
| 42 | [`truncatedPressure`](#d42) | [L271](../3d-ising-lean/Challenges/PaperII.lean#L271) | [14](#p14) |
| 43 | [`moment`](#d43) | [L277](../3d-ising-lean/Challenges/PaperII.lean#L277) | [14](#p14) |
| 44 | [`fy`](#d44) | [L283](../3d-ising-lean/Challenges/PaperII.lean#L283) | [16](#p16) |
| 45 | [`taylorAtZero`](#d45) | [L286](../3d-ising-lean/Challenges/PaperII.lean#L286) | [16](#p16) |
| 46 | [`IsExactPressureGerm`](#d46) | [L292](../3d-ising-lean/Challenges/PaperII.lean#L292) | [16](#p16) |
| 47 | [`E0`](#d47) | [L304](../3d-ising-lean/Challenges/PaperII.lean#L304) | [18](#p18) |
| 48 | [`toE0`](#d48) | [L307](../3d-ising-lean/Challenges/PaperII.lean#L307) | [18](#p18) |
| 49 | [`IsDiffAlgebraic`](#d49) | [L313](../3d-ising-lean/Challenges/PaperII.lean#L313) | [18](#p18) |
| 50 | [`IsDiffAlgebraicOver`](#d50) | [L320](../3d-ising-lean/Challenges/PaperII.lean#L320) | [18](#p18) |
| 51 | [`specAt`](#d51) | [L326](../3d-ising-lean/Challenges/PaperII.lean#L326) | [18](#p18) |
| 52 | [`CubicSite`](#d52) | [L336](../3d-ising-lean/Challenges/PaperII.lean#L336) | [19](#p19) |
| 53 | [`cubicUnit`](#d53) | [L339](../3d-ising-lean/Challenges/PaperII.lean#L339) | [19](#p19) |
| 54 | [`cubicLattice`](#d54) | [L346](../3d-ising-lean/Challenges/PaperII.lean#L346) | [19](#p19) |
| 55 | [`regularTree6`](#d55) | [L351](../3d-ising-lean/Challenges/PaperII.lean#L351) | [19](#p19) |
| 56 | [`mayerFactor`](#d56) | [L357](../3d-ising-lean/Challenges/PaperII.lean#L357) | [19](#p19) |
| 57 | [`blockGraphs`](#d57) | [L362](../3d-ising-lean/Challenges/PaperII.lean#L362) | [20](#p20) |
| 58 | [`mayerWeight`](#d58) | [L367](../3d-ising-lean/Challenges/PaperII.lean#L367) | [20](#p20) |
| 59 | [`blockSum`](#d59) | [L374](../3d-ising-lean/Challenges/PaperII.lean#L374) | [20](#p20) |
| 60 | [`pairWeight`](#d60) | [L378](../3d-ising-lean/Challenges/PaperII.lean#L378) | [19](#p19) |
| 61 | [`blockSumCubic`](#d61) | [L381](../3d-ising-lean/Challenges/PaperII.lean#L381) | [20](#p20) |
| 62 | [`blockSumTree`](#d62) | [L384](../3d-ising-lean/Challenges/PaperII.lean#L384) | [20](#p20) |
| 63 | [`latticeCorrCoeff`](#d63) | [L387](../3d-ising-lean/Challenges/PaperII.lean#L387) | [20](#p20) |
| 64 | [`minusDensity`](#d64) | [L392](../3d-ising-lean/Challenges/PaperII.lean#L392) | [21](#p21) |
| 65 | [`critX`](#d65) | [L403](../3d-ising-lean/Challenges/PaperII.lean#L403) | [23](#p23) |
| 66 | [`critXPoly`](#d66) | [L406](../3d-ising-lean/Challenges/PaperII.lean#L406) | [23](#p23) |
| 67 | [`critCoupling`](#d67) | [L413](../3d-ising-lean/Challenges/PaperII.lean#L413) | [23](#p23) |
| 68 | [`critRoots`](#d68) | [L416](../3d-ising-lean/Challenges/PaperII.lean#L416) | [23](#p23) |
| 69 | [`critY`](#d69) | [L421](../3d-ising-lean/Challenges/PaperII.lean#L421) | [23](#p23) |
| 70 | [`critK`](#d70) | [L424](../3d-ising-lean/Challenges/PaperII.lean#L424) | [23](#p23) |
| 71 | [`critTBound`](#d71) | [L428](../3d-ising-lean/Challenges/PaperII.lean#L428) | [24](#p24) |
| 72 | [`heatP`](#d72) | [L438](../3d-ising-lean/Challenges/PaperII.lean#L438) | [26](#p26) |
| 73 | [`heatPN`](#d73) | [L441](../3d-ising-lean/Challenges/PaperII.lean#L441) | [26](#p26) |
| 74 | [`secondDiff`](#d74) | [L444](../3d-ising-lean/Challenges/PaperII.lean#L444) | [26](#p26) |
| 75 | [`critRowBracket`](#d75) (background) | [L457](../3d-ising-lean/Challenges/PaperII.lean#L457) | [25](#p25) |
| 76 | [`critRowY`](#d76) (background) | [L463](../3d-ising-lean/Challenges/PaperII.lean#L463) | [25](#p25) |
| 77 | [`heatD`](#d77) | [L468](../3d-ising-lean/Challenges/PaperII.lean#L468) | [26](#p26) |
| 78 | [`heatB`](#d78) | [L471](../3d-ising-lean/Challenges/PaperII.lean#L471) | [28](#p28) |
| 79 | [`heatBN`](#d79) | [L475](../3d-ising-lean/Challenges/PaperII.lean#L475) | [28](#p28) |
| 80 | [`heatThreeDenom`](#d80) | [L479](../3d-ising-lean/Challenges/PaperII.lean#L479) | [28](#p28) |
| 81 | [`heatThree`](#d81) | [L484](../3d-ising-lean/Challenges/PaperII.lean#L484) | [28](#p28) |

### Quantifiers, limits and sources

`atTop` means the index tends to infinity. `∀ᶠ` means “eventually” and `∃ᶠ` means “frequently.” At infinity these mean, respectively, beyond some threshold or at arbitrarily large indices. The notation $`\mathcal N[>]\,0`$ means approaching zero from the right, and $`\mathcal N[<]\,1`$ means approaching one from the left.

**Manuscript**  Jinzheng Li, Yuqi Li, Yidi Qi and Hao-Yu Sun, [An exact solution to the three-dimensional Ising model: the arithmetic construction](https://arxiv.org/abs/2612.31314v1).

**Lean**  [Challenges/PaperII.lean](../3d-ising-lean/Challenges/PaperII.lean) · [Definition dependencies](../3d-ising-lean/Challenges/DEFINITIONS.md) · [Proof imports](../3d-ising-lean/Verification/Proofs/PaperII.lean) · [Combined verification record](../verification/comparator-linux-2026-12-20.md).

SHA-256 of the standalone challenge file is `e2def2e134c2b2cd4b93e63274f82755ec1030a3a22c2ea25b1b29b475b9b0b8`.

**Scope**  This guide follows the ten statements. Worked examples illustrate the definitions.
