# Sangaku bare operators — phase-1 notes

Probe: `t0_raw/sangaku_probe.py` (exact `Fraction` / SymPy). Run: `uv run --with sympy python3 -I -B t0_raw/sangaku_probe.py`. All asserts passed.

RAG read (read-only): `epistemic_rag.sqlite` built 2027-01-01T12:00:23Z. `portal:P256` already indexes `0thernes/apollonian-sandpile-markov` (`T1e` Soddy \(d\in\{2,3\}\)). Neon’s curvature-only check (99 quadruples, \(Q_{\mathrm{Desc}}=0\), eigenvalues of \(J_4-2I\) equal to \(\{+2,-2,-2,-2\}\)) is the same quadric on curvatures. The notes below start past that.

`kernels#128` algebra table used for the cost collision is the one in `lpi494_weft104_bayt43_kernels103_128/neon_t0/k127_readme.md`: Gaussian / Eisenstein \(4N^3\to 2N^3\), Hurwitz \(16N^3\to 8N^3\), Dirac \(\mathrm{Cl}(1,3)\simeq M_4(\mathbb{F}_p)\) \(256N^3\to 64N^3\), Zorn mod 256 separate and non-associative.

## 1. Bend-lattice (Möbius), then Lie quadric

Coordinates \((b, bx, by, \bar b)\) with
\[
\langle v,w\rangle = b\bar b' + \bar b\, b' - 2(bx\, bx' + by\, by').
\]
Form matrix \(\eta\) has eigenvalues \(+1,-1,-2,-2\) (multiplicities 1,1,2): signature \((1,3)\).

Root packing, all vectors in \(\mathbb{Z}^4\):

| circle | bend-vector | center | radius |
|---|---|---|---|
| outer | \((-1,0,0,1)\) | \((0,0)\) | 1 (signed curvature \(-1\)) |
| right | \((2,1,0,0)\) | \((1/2,0)\) | \(1/2\) |
| left | \((2,-1,0,0)\) | \((-1/2,0)\) | \(1/2\) |
| upper | \((3,0,2,1)\) | \((0,2/3)\) | \(1/3\) |
| inner Soddy | \((15,0,4,1)\) | \((0,4/15)\) | \(1/15\) |

Every self-product equals \(-2\). Every tangency in the root quadruple and between the inner Soddy and the three inner circles equals \(+2\).

The other Soddy solution tangent to three mutually tangent bend-vectors \(w_1,w_2,w_3\) is the integer update
\[
v' = -v + 2(w_1+w_2+w_3).
\]
Checked: it preserves \(\langle v',v'\rangle=-2\) and \(\langle v',w_i\rangle=+2\), and it sends the right circle to \((6,-3,4,4)\). After the seed, a Sangaku chain step is four integer linear combinations. No further square root.

Hermitian picture, \(\det=-1\), entries in \(\mathbb{Z}[i]\):
\[
\begin{pmatrix} b & bx-iby \\ bx+iby & \bar b \end{pmatrix}.
\]
The five matrices above all have determinant \(-1\).

**Quadric correction.** In this normalization the circle is the hyperboloid \(\langle v,v\rangle=-2\), and tangency is \(\langle v,w\rangle=+2\). The light cone \(\langle v,v\rangle=0\) is a different locus (point-circles / the cone point of the same quadratic form).

**Lie upgrade (oriented contact).** Homogeneous coordinates
\[
Y=\Bigl(\frac{1+|c|^2-r^2}{2},\;\frac{1-|c|^2+r^2}{2},\; x,\; y,\; r\Bigr)
\]
in the diagonal form \(-Y_0^2+Y_1^2+Y_2^2+Y_3^2-Y_4^2\), signature \((3,2)\). Self-product \(0\). External tangency of the two curvature-2 circles is null when the radius signs are opposite, and equals \(-1/2\) when the signs agree. Internal tangency of the outer unit circle against the right circle is null when the radius signs agree. Oriented contact is null separation on this quadric. It is a different quadratic form from \(\eta\).

## 2. The Apollonian group is a proper subgroup of \(O(\eta;\mathbb{Z})\)

Curvature generators \(S_i\in\mathrm{Mat}_4(\mathbb{Z})\), \(\det=-1\), preserve \(Q(k)=(\sum k_i)^2-2\sum k_i^2\). On the orbit of \((-1,2,2,3)\):

**Mod-4 wall.** Each reflection preserves the residue of every slot. Starting from residues \((3,2,2,3)\), every curvature that appears is \(2\) or \(3\pmod 4\). Proof: the quadruple always has two evens \(\equiv 2\) and two odds \(\equiv 3\). Replacing an even slot, the other three sum to \(0\pmod 4\), so \(k'\equiv -k\equiv 2\). Replacing an odd slot, the other three sum to \(3\pmod 4\), so \(2\cdot(\mathrm{sum})\equiv 2\) and \(k'\equiv 2-3\equiv 3\). Checked on the depth-6 orbit: 1093 quadruples inside the curvature cap 5000, zero residues outside \(\{2,3\}\).

The strip \((0,0,1,1)\) is an integer null quadruple of \(Q\) (residues \(0,0,1,1\)) and lies off this orbit.

Swapping \(b\leftrightarrow\bar b\) is the integer Lorentz transformation of inversion in the unit circle. It preserves \(\eta\) and sends \((2,1,0,0)\) to the line \((0,1,0,2)\), curvature \(0\), which the wall forbids. So this element of \(O(\eta;\mathbb{Z})\) is outside the Apollonian reflection group.

**Parabolic vs hyperbolic words.** Every pair \(S_i S_j\) (\(i\neq j\)) is parabolic: characteristic polynomial \((\lambda-1)^4\), spectral radius 1. (Every pair of root circles is tangent, so the product of those two reflections is parabolic.) The length-4 word \(S_0 S_1 S_0 S_2\) is hyperbolic:
\[
\chi(\lambda)=(\lambda-1)^2(\lambda^2-34\lambda+1),\qquad \lambda=17\pm 12\sqrt{2}.
\]
Dominant root \(17+12\sqrt{2}\approx 33.9706\). Bit-length of the curvature tuple under iteration: \(7,13,18,23,28,33\) (about \(+5\) bits per application; \(\log_2(17+12\sqrt{2})\approx 5.09\)). All 24 words of shape \(S_i S_j S_i S_k\) with three distinct indices gave the same radius on this root.

## 3. Which `kernels#128` order actually appears

- The five bend matrices lie in \(M_2(\mathbb{Z}[i])\). That is the Gaussian channel: split \( \mathbb{F}_p\times\mathbb{F}_p \) for \(p\equiv 1\pmod 4\), MAC collapse \(4N^3\to 2N^3\). Cheapest algebra in the engine.
- Conjugation by the Gaussian parabolic \(g=\begin{pmatrix}1&1\\0&1\end{pmatrix}\in\mathrm{SL}_2(\mathbb{Z}[i])\) sends the right circle to \(\begin{pmatrix}4&1\\1&0\end{pmatrix}\), curvature \(4\equiv 0\pmod 4\), still on the hyperboloid. The Bianchi group preserves the bend-lattice and is strictly larger than the Apollonian even subgroup.
- Hurwitz units: the 24 elements \(\{\pm 1,\pm i,\pm j,\pm k\}\) and \((\pm 1\pm i\pm j\pm k)/2\). Real parts lie in \(\{0,\pm 1/2,\pm 1\}\). Maximum order is 6. A spatial rotation by \(60^\circ\) would be conjugation by a quaternion with real part \(\cos 30^\circ=\sqrt{3}/2\), which is not in that set. The hyperbolic unit \(17+12\sqrt{2}\) is infinite order. Neither sits in the Hurwitz unit group.
- The hexlet step spinor \(\zeta_{12}=e^{i\pi/6}\) has minimal polynomial \(x^4-x^2+1\), degree 4. It lies in neither \(\mathbb{Q}(i)\) (minpoly \(x^2+1\)) nor \(\mathbb{Q}(\omega)\) (minpoly \(x^2+x+1\)).
- \(\mathrm{Cl}(1,3)\simeq M_4(\mathbb{F}_p)\) is the Dirac representation, \(256N^3\to 64N^3\). The Sangaku vector representation on the bend-lattice is the \(4\times 4\) integer matrix \(S_i\) with entries in \(\{-1,0,1,2\}\). Routing that matvec through the Dirac GEMM is the wrong cost tier. Zorn(\(\mathbb{Z}/256\mathbb{Z}\)) stays out: non-associative, and the mod-4 wall is an associative Lorentz-lattice fact.

## 4. Two-core necklace vs three-core hexlet

Two externally tangent spheres of radii \(1\) and \(R\), and a symmetric necklace of \(n\) equal spheres of radius \(\rho\). The resultant in \(\rho\) is linear over the field \(\mathbb{Q}(\sin^2(\pi/n))\), and a positive \(\rho(R)\) exists for every \(n\in\{3,4,5,6,7,8\}\) tested. Closed forms checked by identity:

| \(n\) | \(\rho(R)\) | field |
|---|---|---|
| 3 | \(3R(R+1)/(R^2-R+1)\) | \(\mathbb{Q}(R)\) |
| 4 | \(2R(R+1)/(R^2+1)\) | \(\mathbb{Q}(R)\) |
| 6 | \(R(R+1)/(R^2+R+1)\) | \(\mathbb{Q}(R)\) |
| 5 at \(R=2\) | \(75/11 - 27\sqrt{5}/11\), minpoly \(11x^2-150x+180\) | \(\mathbb{Q}(\sqrt{5})\) |
| 7 | resultant retains \(\sin(\pi/7)\) | real subfield of the 7th cyclotomic, degree 3 |
| 8 | resultant retains \(\sqrt{2}\) | \(\mathbb{Q}(\sqrt{2})\) |

So two cores do not force \(n=6\). Rational \(\rho(R)\) occurs for \(n\in\{3,4,6\}\), the \(n\) with \(\sin^2(\pi/n)\in\mathbb{Q}\) (Niven range). 

The hexlet needs a third mutually tangent sphere. Symmetric integer case (the configuration in Soddy’s 1937 bowl, received as a Kanagawa sangaku of 1822 — dating not re-collated from a tablet in this pass): bends \((-1,2,2)\) force six spheres of bend \(3\), centers on the circle of radius \(2/3\) in the plane \(x=0\). Chord of \(60^\circ\) equals \(2/3\), which is the diameter \(2\cdot(1/3)\). That equality is what freezes \(n=6\). With only two cores you tune \(\rho\) and any \(n\) closes; the third core removes the tuning.

**Steiner field degree** (2D chain closure): \(\deg\mathbb{Q}(\cos 2\pi/n)=\varphi(n)/2\).

| \(n\) | degree | minpoly |
|---|---|---|
| 3 | 1 | \(2x+1\) |
| 4 | 1 | \(x\) |
| 5 | 2 | \(4x^2+2x-1\) |
| 6 | 1 | \(2x-1\) |
| 7 | 3 | \(8x^3+4x^2-4x-1\) |
| 8 | 2 | \(2x^2-1\) |
| 9 | 3 | \(8x^3-6x+1\) |
| 10 | 2 | \(4x^2-2x-1\) |
| 11 | 5 | \(32x^5+16x^4-32x^3-12x^2+6x+1\) |
| 12 | 2 | \(4x^2-3\) |

Iterated quadratic extraction reaches the \(n\) with \(\varphi(n)\) a power of 2. \(n=7,9\) are cubics. \(n=11\) is degree 5. That is the algebraic reason a tablet chain comes out “clean”: the closure condition lands in a cyclotomic real subfield of small degree, and each later tangency is the linear reflection of §1.

## 5. Japanese theorem = Euclidean Carnot coboundary

Exact anchor, 3-4-5 right triangle, vertices \((0,0),(3,0),(0,4)\). Circumcenter \((3/2,2)\), \(R=5/2\), \(r=1\). Signed distances from the circumcenter to the sides: \(2\), \(3/2\), \(0\). Sum \(7/2=R+r\).

On a unit-circle triangle cut from the rational cyclic quadrilateral
\((1,0),\ (3/5,4/5),\ (-5/13,12/13),\ (-8/17,-15/17)\),
the same identity holds to \(2.22\times 10^{-16}\). The internal diagonal’s signed distances from the two triangles sum to \(0\) (measured \(0.000\times 10^{0}\)). Boundary sum remains. SymPy says the two triangulations have identical inradius sums.

Non-cyclic quadrilateral \((0,0),(3,0),(2.2,1.5),(0.4,2)\): Ptolemy defect \(0.337\), inradius sums \(1.1895\) vs \(1.0570\), delta \(0.133\).

**Off the Euclidean plane the sum moves.** Same four points, Euclidean-cyclic so the Euclidean sums agree to \(0\), hyperbolic inradii (Poincaré disk, \(\tanh r=\sqrt{\sinh(s-a)\sinh(s-b)\sinh(s-c)/\sinh s}\)):

| quantity | delta between triangulations |
|---|---|
| hyperbolic \(r\), mild quad | \(7.59\times 10^{-5}\) |
| hyperbolic \(\tanh r\), mild | \(1.27\times 10^{-4}\) |
| hyperbolic \(r\), quad nearer the boundary | \(2.16\times 10^{-3}\) |
| hyperbolic \(\tanh r\), far | \(2.67\times 10^{-3}\) |
| spherical \(r\), latitude \(0.30\) | \(2.89\times 10^{-2}\) |
| spherical \(r\), latitude \(0.60\) | \(9.99\times 10^{-3}\) |
| spherical \(\tan r\) | \(2.02\times 10^{-3}\) |

The formula is the standard one (hyperbolic right triangle: \(\tan(\theta/2)\) identity rearranges to the displayed \(\tanh r\); tangent lengths \(s-a\) are pure length addition). The delta grows as the quad leaves the Euclidean regime, so it is not float noise. \(\tanh r\) and \(\tan r\) do not repair it.

What survives in any metric is discrete Stokes for an exact 1-cochain: if a cell quantity is the sum of edge values, internal edges cancel under a \(2\leftrightarrow 2\) flip. Carnot supplies that cochain only when every triangle shares one circumcenter and \(r=\sum d_e-R\) is linear. Buckmaster / MHD flip-invariance holds for fluxes that are already coboundaries. It does not hold for a nonlinear function of edge lengths (hyperbolic inradius is the example).

Somos-4 / Ptolemy mutation is the multiplicative exchange relation on the same flip graph. The inradius sum is constant on Euclidean clusters, so it is a Casimir of that graph in the Euclidean representation. It is not a cluster variable, and the Casimir dies when \(r\) stops being linear. Neon’s integer Somos-4 check can stand; it is a different representation of the same graph.

## 6. Casey is one Plücker relation

Four circles internally tangent to the unit circle, radii \(1/2,1/3,1/4,1/5\), centers \((1/2,0),\ (-2/3,0),\ (0,3/4),\ (0,-4/5)\). Squared external-tangent lengths:
\[
t_{01}^2=4/3,\ t_{02}^2=3/4,\ t_{03}^2=4/5,\ t_{12}^2=1,\ t_{13}^2=16/15,\ t_{23}^2=12/5.
\]
The pairing \(t_{02}t_{13}+t_{03}t_{12}-t_{01}t_{23}\) has residual \(0\). The other two pairings have residual \(32/5\). So Casey is the Ptolemy / \(\mathrm{Gr}(2,4)\) Plücker relation on tangent lengths.

On the same lengths, \(\det(t_{ij})\) with zero diagonal equals \(-3.2\), and the Cayley–Menger determinant equals \(-242/225\). Neither vanishes. The rank-drop slogan \(\det(t_{ij})=0\) is the wrong matrix.

## 7. Malfatti on the 3-4-5 is a degree-4 eliminant

Half-angle cotangents are rational: \(\cot(A/2)=3,\ \cot(B/2)=2,\ \cot(C/2)=1\), \(r=1\), \(s=6\). With \(u=\sqrt{x},\ v=\sqrt{y},\ w=\sqrt{z}\),
\begin{align*}
2v^2+w^2+2vw&=3,\\
3u^2+w^2+2uw&=4,\\
3u^2+2v^2+2uv&=5.
\end{align*}
Resultant in \(w\), then in \(v\), gives
\[
256(9u^8-30u^6+29u^4-10u^2+1).
\]
In the radius \(z=u^2\),
\[
9z^4-30z^3+29z^2-10z+1,
\]
irreducible over \(\mathbb{Q}\) (no rational-coefficient quadratic factors: the \(bd=\pm 1\) systems have discriminants \(8\), \(24\), and negative). Exactly one positive real solution \((u,v,w)\). This is a full resultant, degree 4 on the radius. It is the Seki / *Sìyuán* elimination pattern. It is not the Descartes pattern (one square root, then a \(\mathbb{Z}\)-linear reflection).

## 8. Envelope → Arnold \(A_2\), and what does not linearize

Family of unit circles centered on the parabola, \(F=(x-t)^2+(y-t^2)^2-1\). The condition \(F=F_t=F_{tt}=0\) holds at
\[
t^2=\frac{2^{2/3}-1}{4},\qquad y=\tfrac12+3t^2,
\]
and \(F_{ttt}=12\sqrt{2^{2/3}-1}\neq 0\). That is the \(A_2\) jet (radius of curvature of \(y=x^2\) equals 1). *En'yōjutsu* elimination of the family parameter is the discriminant whose first singularity is this jet. Same test as the \(LPI\text{-}495\) caustic recognition.

Lie null-product makes oriented tangency bilinear. It does not linearize an envelope (the envelope remains a discriminant), a degree-4 Malfatti eliminant, a hyperbolic inradius, or a general flux in `continuum` / Buckmaster. Poincaré geodesics of the disk are the linear slice \(\langle v, v_{\mathrm{abs}}\rangle=0\) inside the same hyperboloid: the line \((0,1,0,0)\) and the circular geodesic of center \(2\) and radius \(\sqrt{3}\) are both orthogonal to \(v_{\mathrm{abs}}=(1,0,0,-1)\). Integer points on that slice are the bend-lattice vectors with \(b=\bar b\). That is a bit-exact subset of the disk, not a discretization of it.

## Verdicts to hand the skeptic

| id | claim | measured status |
|---|---|---|
| S-1 | Bend-lattice \(\langle v,v\rangle=-2\), tangency \(+2\), integer reflection \(v'=-v+2\sum w_i\) | holds on the root packing |
| S-2 | Apollonian orbit of \((-1,2,2,3)\) is cut out of \(O(\eta;\mathbb{Z})\) by the mod-4 wall | holds (1093 quadruples; strip and unit inversion are outside) |
| S-3 | Spin cover for this packing is Gaussian \(M_2(\mathbb{Z}[i])\), and that group is still larger than the Apollonian even subgroup | holds (\(g\) sends curvature \(2\to 4\)) |
| S-4 | Hurwitz units or \(\mathrm{Cl}(1,3)\) Dirac GEMM are the right silicon target for the 2D chain | fails (finite unit group; wrong MAC tier) |
| S-5 | Two tangent cores force a hexlet of 6 | fails; \(\rho\in\mathbb{Q}(R)\) for \(n\in\{3,4,6\}\), and \(n=5,7,8\) also close in larger fields |
| S-6 | Three mutually tangent cores, symmetric integer case, chord \(=\) diameter at \(60^\circ\) | holds |
| S-7 | Inradius sum invariant for hyperbolic / spherical cyclic quads, or for \(\tanh r\) / \(\tan r\) | fails, and the gap grows toward the boundary |
| S-8 | \(\det(t_{ij})=0\) is Casey | fails on the rational example; the Plücker pairing is the identity that vanishes |
| S-9 | Malfatti 3-4-5 collapses after one square root | fails; irreducible quartic in the radius, one positive branch |
