# LPI-501 bare operators — *tupu* yield measure and *chakana* / *ceque* geometry

Phase-1 only. Exact checks live in `t0_raw/tupu_chakana_lab.py` (integer `Pal_n^G`, float64 only for quadrature and spline norms). No Lean, no packaging.

## 0. N0 quarantine (Law-5)

Killed. None of these is an input to the operators below.

| Claim | Verdict |
|---|---|
| *Chakana* encodes a sacred π, a golden-ratio arm ratio, or a physical constant | **N0.** No primary archaeological metrology. |
| The stepped cross “is” the Lie algebra \(D_4=\mathfrak{so}(8)\), its triality, or \(\det C_{D_4}=4\) | **N0.** Notation collision. The geometric symmetry computed here is the dihedral group of the square, order 8. The Weyl group of Lie \(D_4\) has order 192. |
| 328 *huacas* prove a sidereal-month clock | **N0 as an operator.** 328 is the sum of Cobo’s four *suyu* tallies (85+78+85+80). The calendar reading is Zuidema’s interpretation, not a bare identity. |
| The Inca cross depicts the Arctic circle of a random domino tiling | **N0.** Jockusch–Propp–Shor is a theorem about the Aztec diamond, a different polyomino. |
| “The *chakana* is the \(\ell_1\) ball” as a historical theorem | **Not claimed.** The \(\ell_1\) ball is the exact discrete diamond adopted here as a model. Colonial and archaeological sources attest a stepped cross and four-fold layout, not the \(\ell_1\) norm. |
| Degree set of the \(\ell_1\)-ball grid graph is \(\{2,3,4\}\) | **False.** Computed degree set is \(\{1,2,4\}\). Degree 3 does not occur. |

## 1. *Tupu* — attested measure, then the operator

**Attested (Rostworowski, *Historia del Tahuantinsuyu*):** the agricultural *tupu* was a relative area. Its Euclidean size depended on land quality and on the fallow the plot required, and it was sized to feed a couple. It is not a fixed square metre.

**Attested (Murra):** a household’s subsistence sits on several ecological floors at once (coastal irrigation, *quechua* maize, *puna* tubers). The same food target therefore occupies different Euclidean areas.

**A different object:** the itinerary *tupu* is a road length. Colonial glosses put it near a league and a half. Constant length, not a yield parcel. Do not mix the two.

The factor “\(2\times\) to \(10\times\)” is the brief’s quantitative gloss. It is not re-derived from a chronicle in this file. The operator does produce any ratio \(\rho_{\max}/\rho_{\min}\) once a yield density is given. Illustration only: \(\rho\in\{1, 0.1\}\) with equal integrals cuts \([0,1]\) at \(1/11\), and the two areas stand in the ratio \(10\).

### Bare operator

A *tupu* partition of a domain is a measurable partition \(\{\Omega_i\}\) with

\[
\int_{\Omega_i}\rho\,d\mu = C
\]

for one constant \(C\), where \(\rho\) is the yield (or, in the analytic collision, the derivative weight). Uniform coordinate steps \(\Delta x=\mathrm{const}\) are the special case \(\rho\equiv 1\).

On an interval the partition is the quantile mesh of \(\rho\,dx\): if \(F(x)=\int_a^x\rho\), the knots are \(F^{-1}(i F(b)/N)\). That is de Boor’s equidistribution mesh for the \(L^\infty\) error of splines of order \(k\) when

\[
\rho = \bigl|f^{(k)}\bigr|^{1/k},
\]

and it is the Radon–Nikodym reweighting that turns \(\rho\,d\mu\) into Lebesgue measure on the knot parameter.

### Collision with the Takebe stall (LPI-498)

Target \(\int_0^1\sqrt{1-x^2}\,dx=\pi/4\). The integrand is smooth on \([0,1)\) and \(f''(x)=-(1-x^2)^{-3/2}\), which is not in \(L^1\) at \(x=1\). Euler–Maclaurin therefore contains a half-integer \(h^{3/2}\) tower. Even powers of \(h\) cannot cancel it.

Reproduced uniform trapezoid plus \(4^k\) Richardson, nodes \(N=4,8,16,32,64\). Final column at \(N=64\):

\[
5.739\times 10^{-4},\; 2.244\times 10^{-4},\; 1.970\times 10^{-4},\; 1.913\times 10^{-4},\; \mathbf{1.899\times 10^{-4}}.
\]

This is the LPI-498 stall at \(1.90\times 10^{-4}\). Successive uniform errors scale by \(2^{3/2}\approx 2.828\) when \(N\) doubles (measured \(1.623\times 10^{-3}/5.739\times 10^{-4}=2.83\)).

Three meshes at the same node count:

1. **\(\rho=|f'|\) (the \(k=1\) reading).** Exact identity, not a numerical tie. \(\int_0^x|f'|=1-f(x)\), so the quantiles are \(x_i=\sqrt{1-(1-i/N)^2}\), the uniform samples of the arch read off the other axis. The quarter circle is symmetric under \(x\leftrightarrow y\), and the trapezoidal sum is invariant:
   \[
   T_N^{\mathrm{uniform}}=T_N^{|f'|}=\frac{1}{2N}+\frac1N\sum_{k=1}^{N-1}\sqrt{1-(k/N)^2}.
   \]
   Checked to \(<10^{-12}\) at \(N=4,16,64\). **Reduction factor \(1\).** This density does not touch the stall.

2. **\(\rho=|f''|^{1/2}=(1-x^2)^{-3/4}\) (de Boor, piecewise linears).** Integrable (\(-3/4>-1\)). Trapezoid errors: \(N=16,32,64\) give \(2.230\times 10^{-3}\), \(5.585\times 10^{-4}\), \(1.397\times 10^{-4}\). Ratios \(\approx 4\), so the \(h^2\) rate is restored. Against uniform at \(N=64\): \(5.739\times 10^{-4}/1.397\times 10^{-4}=\mathbf{4.11\times}\). Piecewise-linear max-norm on the same knots: uniform \(4.428\times 10^{-2}\) vs tupu \(2.095\times 10^{-4}\), **\(211\times\)** at \(N=64\) (and \(9.5\times\), \(27\times\), \(75\times\) at \(N=8,16,32\)).

3. **Algebraic Radon–Nikodym map** \(x=1-u^2\), \(dx=-2u\,du\). The integral becomes \(\int_0^1 2u^2\sqrt{2-u^2}\,du\), and the new integrand is \(C^\infty\) on \([0,1]\). The same \(4^k\) table at \(N=64\) ends at \(\mathbf{5.385\times 10^{-13}}\). Reduction against the stall: \(\mathbf{3.53\times 10^{8}}\).

So the brief’s formula is right only for the order it names. \(k=1\) is a null test on this arch. \(k=2\) repairs the rate. The closed substitution is what actually kills a Richardson table.

### What this is not (Buckmaster / Markov, LPI-493 U-2)

Markov’s bound \(|P_k'|\le k(k+1)/2\) on \([-1,1]\) certifies a Legendre evaluation. de Boor knots move breakpoints of a piecewise polynomial. Same diagnosis (a half-integer singularity is invisible to even-power extrapolation), different operator. No claim that a *tupu* mesh replaces an interval enclosure.

Model profiles, labeled as models, not as Buckmaster’s DSS solution:

- \(g(x)=(1-x)^{3/2}\), \(\int_0^1 g=2/5\), \(\rho=|g''|^{1/2}\propto(1-x)^{-1/4}\). At \(N=64\), trap error improves only \(1.10\times\) (\(2.974\times 10^{-5}\to 2.711\times 10^{-5}\)); piecewise-linear max-norm improves \(7.11\times\) (\(2.894\times 10^{-4}\to 4.069\times 10^{-5}\)). Mild singularity, mild gain.
- Shock \(s(x)=\tanh((x-1/2)/0.05)\). Piecewise-linear max-norm at \(N=64\): \(9.089\times 10^{-3}\to 5.004\times 10^{-4}\), **\(18.2\times\)**. The integral of \(s\) on \([0,1]\) is \(0\) by oddness about \(1/2\), and both the uniform mesh and this symmetric \(\rho\) preserve that, so the trap “error” is roundoff. Not a quadrature win.

## 2. *Chakana* as an \(\ell_1\) ball — exact counts

\[
B_1(k)=\{(x,y)\in\mathbb{Z}^2:|x|+|y|\le k\}.
\]

Grid edges are the 4-neighbour pairs inside the ball.

| quantity | formula | checked |
|---|---|---|
| order | \(2k^2+2k+1\) | \(k=1,2,3\) give \(5,13,25\) |
| edges | \(4k^2\) | \(4,16,36\) |
| exposed sides \(4|V|-2|E|\) | \(4(2k+1)\) | \(12,20,28\) |
| degree 1 (four tips) | \(4\) | yes |
| degree 2 | \(4(k-1)\) | \(0,4,8\) |
| degree 4 | \(\|B_1(k-1)\|=2(k-1)^2+2(k-1)+1\) | \(1,5,13\) |
| degree 3 | \(0\) | yes |

The cell count \(2k^2+2k+1\) is odd, so this polyomino has **no domino tiling**.

### Aztec diamond is a different graph

Order-\(n\) Aztec diamond: \(2n(n+1)\) unit squares, domino tilings \(2^{n(n+1)/2}\). The lab’s orthogonal grid on those squares has

| \(n\) | \(\|V\|\) | \(\|E\|\) | tilings counted | formula |
|---|---|---|---|---|
| 1 | 4 | 4 | 2 | 2 |
| 2 | 12 | 16 | 8 | 8 |
| 3 | 24 | 36 | 64 | 64 |

Degree histograms: \(n=1\) is \(C_4\) (all degree 2); \(n=2\) is \(\{2:8,\,4:4\}\); \(n=3\) is \(\{2:12,\,4:12\}\). Again no degree 3. Vertex-transitive only for \(n=1\).

### Geometric \(D_4\), not Cartan \(D_4\)

The rotation-reflection group of the square acts on both vertex sets. Character inner products against the five irreps \(\{A_1,A_2,B_1,B_2,E\}\) (class order: id, \(180^\circ\), the two \(90^\circ\), the two axis reflections, the two diagonal reflections):

| graph | character \((\mathrm{id},r^2,r,\mathrm{axis},\mathrm{diag})\) | multiplicities |
|---|---|---|
| \(\ell_1\) \(k=1\) | \((5,1,1,3,1)\) | \(2A_1+B_1+E\) |
| \(\ell_1\) \(k=2\) | \((13,1,1,5,3)\) | \(4A_1+2B_1+B_2+3E\) |
| \(\ell_1\) \(k=3\) | \((25,1,1,7,3)\) | \(6A_1+A_2+4B_1+2B_2+6E\) |
| Aztec \(n=1\) | \((4,0,0,0,2)\) | \(A_1+B_2+E\) |
| Aztec \(n=2\) | \((12,0,0,0,2)\) | \(2A_1+A_2+B_1+2B_2+3E\) |
| Aztec \(n=3\) | \((24,0,0,0,4)\) | \(4A_1+2A_2+2B_1+4B_2+6E\) |

Dimension check: sum of \(\dim(\rho)\cdot m_\rho\) equals \(|V|\) in every row. \(A_2\) (trivial on rotations, sign \(-1\) on reflections) is absent for \(k\le 2\) and present for \(k=3\).

## 3. Ising \(\mathrm{Pal}_n^G(x)\) on these graphs

### Definition used

Weighted ferromagnetic graph, \(x=e^{-2K}\), edge weights positive integers, \(d_v=\sum_{e\ni v}w_e\),

\[
Q(t)=\sum_{S\subseteq V}t^{|S|}x^{\mathrm{cut}(S)},\qquad
\mathrm{cut}(S)=\sum_{v\in S}d_v-2\,e(S).
\]

Newton cumulants \(p_m=m[t^m]\log Q\), \(G_m=-p_m\), and

\[
\mathrm{Num}_n=\frac{|V|}{2}\binom{2n}{n}+\sum_{m=1}^{n}\binom{2n}{n+m}G_m,
\qquad
\mathrm{Pal}_n^G=\mathrm{Num}_n/(1-x)^n.
\]

This is the finite-graph moment transform whose \(n=1\) case is \(\sum_v(1-x^{d_v})/(1-x)\) and whose \(n=2\) numerator is the discovery-map polynomial \(C_2\). Both matches are asserted in the lab, including the weighted triangle with edge weights \((1,1,5)\). Disjoint union adds \(\mathrm{Pal}_n\) (extensivity asserted on two edges). Division by \((1-x)^n\) is exact in \(\mathbb{Z}[x]\).

Small closed forms found by the same code, verified not extrapolated:

- one edge, \(n\le 6\): \(\mathrm{Pal}_n=2^n\) (a positive constant)
- triangle \(C_3\), \(n\le 5\): \(\mathrm{Pal}_n=3^n(1+x)^n\)
- \(K_4\): \(\mathrm{Pal}_1=[4,4,4]\). Strictly positive, weakly log-concave, **not strictly** log-concave. Same flat tie the cubic-lattice \(\mathrm{Pal}_1=1+y+y^2\) has.

### Positivity and log-concavity

Strict positivity means every coefficient \(>0\). Weak log-concavity means \(a_k^2\ge a_{k-1}a_{k+1}\). Strict means \(>\). A polynomial with fewer than three coefficients has no triple; that case is marked separately.

| graph | orders | min coeff | positivity | log-concavity |
|---|---|---|---|---|
| \(\ell_1\) \(k=1\) (the star \(K_{1,4}\)) | \(n=1..5\) | \(1\) | strict | **fails weak LC at every \(n\)**. \(\mathrm{Pal}_1=[5,1,1,1]\), gap \(1-5=-4\) |
| \(\ell_1\) \(k=2\) | \(n=1..5\) | \(\ge 5\) | strict | **\(n=1\) fails** (\([13,9,5,5]\), gap \(-20\)); **\(n=2..5\) strict LC** (min gaps \(65\), \(6627\), \(185110\), \(4057200\)) |
| \(\ell_1\) \(k=3\) | \(n=1..4\) | \(\ge 13\) | strict | **\(n=1\) fails** (\([25,21,13,13]\), gap \(-104\)); **\(n=2..4\) strict LC** |
| Aztec \(n=1=C_4\) | \(n=1..5\) | \(\ge 4\) | strict | \(n=1\) has only \([4,4]\) (no triple). \(n=2..5\) strict LC. Vertex-transitive |
| Aztec \(n=2\) | \(n=1..5\) | \(\ge 4\) | strict | **\(n=1\) fails** (\([12,12,4,4]\), gap \(-32\)); \(n=2..5\) strict LC |
| Aztec \(n=3\) | \(n=1..3\) | \(\ge 12\) | strict | **\(n=1\) fails** (\([24,24,12,12]\), gap \(-144\)); \(n=2,3\) strict LC |

Reading, against Swarm AE (LPI-493 U-1):

- No negative coefficient and no internal zero on this battery. The ferromagnetic positivity conjecture is **not** broken here. \(k=1\) is the star already in the irregular-graph list, so that row is a replicate, not a new graph.
- Irregular degree does **not** kill log-concavity at every \(n\). On these \(D_4\)-symmetric planar graphs the failure sits in \(\mathrm{Pal}_1\), whose coefficients are the degree thresholds \(|\{v:\deg(v)>j\}|\). The repeated tail (equally many vertices of degree \(>2\) and degree \(>3\), because nothing has degree 3) forces \(a_2=a_3\) and then \(a_2^2<a_1 a_3\). From \(n=2\) upward, every tested polynomial on \(k\ge 2\) and on Aztec \(n\ge 2\) is strictly log-concave.
- The star is the exception inside the same family: weak LC fails for all \(n\le 5\). “Irregular \(\Rightarrow\) LC breaks” is true for \(K_{1,4}\) and false as a blanket statement about the \(\ell_1\) balls of radius \(\ge 2\).
- Vertex-transitive does not mean strictly log-concave. \(K_4\) and \(\mathrm{Pal}_1\) of any \(d\)-regular graph with \(d\ge 3\) are flat on an interior range.

## 4. *Ceque* address, and why it is not \(D_4\times C_3\)

Cobo’s *Relación de las huacas* (1653), as tabulated by Zuidema (1964) and Bauer (1998):

| *suyu* | *ceques* | *huacas* | *(collana, payan, cayao)* where the triad split is clean |
|---|---|---|---|
| Chinchaysuyu | 9 | 85 | \(33+31+21\) |
| Antisuyu | 9 | 78 | \(25+31+22\) |
| Collasuyu | 9 | 85 | \(32+26+27\) |
| Cuntisuyu | 15 (Cobo) or 14 (Zuidema’s 41) | 80 | not three triads: \(18+17+15+15+15\), the last two being the split *Cu.* 8 and *Anahuarqui* *Cu.* 1 |

Checks: \(85+78+85+80=328\), \(9+9+9+15=42\), \(9+9+9+14=41\).

The bare object that survives is a **radial tree with unequal branch loads**:

\[
\text{Coricancha}\to\text{suyu}\to\text{cluster}\to\text{rank}\in\{\text{collana},\text{payan},\text{cayao}\}\to\text{huaca index}.
\]

*Collana / payan / cayao* are prestige ranks on the lines inside a cluster (Bauer; Rowe). They are not a group factor \(C_3\) acting freely. Chinchaysuyu is listed counterclockwise and the other three clockwise (Zuidema). Hanan Cusco (Chinchaysuyu + Antisuyu) versus Hurin Cusco (Collasuyu + Cuntisuyu) is a further \(\mathbb{Z}/2\) cut, so the top symmetry is not the dihedral action of the \(\ell_1\) ball either.

Per-line *huaca* counts are not constant. Bauer: *Cu.* 1 holds 15 shrines, *Cu.* 9 holds 3.

### Against a *khipu* tree

A *khipu* (Ascher, Urton, Hyland) is a rooted cord tree: primary cord, pendant position, subsidiary level, knot-tier place value, plus attributes (color, S/Z ply). Its checked content is numerical. A *ceque* address is a ray in the valley plus a rank and a social assignee (*ayllu* / *panaca*). Both are hierarchical administrative indices. They are not the same encoding. A *khipu* can list obligations that a *ceque* map also lists; that is a serialization of a tree, not an isomorphism with \(\ell_1\) geometry and not a decipherment of narrative cords.

## 5. Verdicts for the map

| operator | novelty | verdict |
|---|---|---|
| *Tupu* quantile mesh on \(\sqrt{1-x^2}\) | Classical (de Boor; the substitution is the Wada / algebraic desingularization already in LPI-498). New measured point: stall \(1.899\times 10^{-4}\) vs \(5.385\times 10^{-13}\), and the \(\rho=\|f'\|\) null identity | **HOLD_NO_PR** as a theorem. **LIVE_INJECT** the three numbers into the LPI-498 quadrature note |
| *Chakana* / Aztec \(\mathrm{Pal}_n^G\) | No counterexample to positivity. LC sharpening: star fails all tested \(n\); radius \(\ge 2\) fails only \(n=1\) | **HOLD_NO_PR**. Evidence for Swarm AE, not a new prover target. \(k=1\) is the known star |
| Geometric dihedral decomposition | Exact, small, and not Lie \(D_4\) | **N0** for the Cartan conflation. Keep the character table as a checksum |
| Uniform \(D_4\times C_3\) *ceque* product | Refuted by \(9+9+9+15\) and the unequal rank totals | **HOLD_NO_PR**. The radial tree with unequal loads is the surviving description |
