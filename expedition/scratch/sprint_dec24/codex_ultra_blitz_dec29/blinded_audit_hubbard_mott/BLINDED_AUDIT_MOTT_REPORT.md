# Blinded Adversarial Audit — 2D Hubbard Mott Crossover

VERDICT: AUDIT_FAIL

**The infinite-lattice numbers survive. The stated scope does not.** All 14 fractions, 210 Gram blocks, 20,173 pivots, the free endpoint, exact interpolation, and both sets of ground-state brackets check out with the qualifications below. `REPORT.md` line 149 extends the results too far. A periodic square meeting **every** listed size cutoff violates the first chord at positive coupling. Even on the plane the brackets are false for general translation-invariant half-filled states. These are blocking defects in the statement as written. Neither requires changing a certificate fraction.

## Decisive counterexamples and minimal repair

1. **Periodic curve, lines 24, 30–38 and 149.** Take \(L=21\), periodic with no twist, exactly 441 particles. In momentum indices write \(k_x=a+b,\ k_y=a-b\bmod 21\). This is bijective since 2 is invertible. The band is \(-4\cos(2\pi a/21)\cos(2\pi b/21)\). There are 11 positive cosines and 10 negative ones, giving 221 negative momenta per spin. Fill them all and remove one least-bound electron. With \(s=\sin(\pi/42)\), the sum of absolute cosines is \(1/s\) by the finite geometric sum, and the least absolute cosine is \(s\). The band has zero trace. Therefore
   \[
     e_{21}(0)=\frac4{441}(s^2-s^{-2})<-1.6228
       < -16000000000000000000000000000000/9869604401089357120529513782849 .
   \]
   For an exact upper estimate set \(x=11/147\). From \(\pi<22/7\) and the alternating sine series, \(s<x-x^3/6+x^5/120=615797452391/8236978260840\). The displayed energy increases with \(s\). The classical upper bound follows, for example, by integrating \(t^4(1-t)^4/(1+t^2)>0\) on \((0,1)\), with integral \(22/7-\pi\).

   The same Slater trial state has uniform densities \(220/441,221/441\), hence \(D\le1/4\). At \(U=1/100\) its energy is **below −1.6203**, whereas the exact first chord \((199L_0+L_2)/200\) is **above −1.6203**. The printed lower line also fails there. See `indep_ed_check.py` lines 152–196. This avoids any ambiguity about exempting only the endpoint. Line 149 acknowledges the infinite-lattice origin of the endpoint but gives no finite-volume replacement. Odd squares are allowed by the size criterion. The local SOS proof at positive knots does not require bipartiteness.
2. **Which states, lines 54–77 and 149.** The translation-invariant product with one up-spin on every site has \(n=1,D=0\), contradicting the unconditional \(D\ge0.140483\) at 2 if applied to all such states. An equal mixture of empty and fully occupied lattices has \(n=1,D=1/2\) and violates the upper end. Even a fixed-number version exists by averaging the two checkerboards of empty and doubly occupied sites. These examples are not energy minimizers. The omission is substantive even though section 3 refers to ground states elsewhere.

**Repair.** State the five energy inequalities for all half-filled translation-invariant states, or for the spatial average on squares meeting the individual windows. Use both endpoint windows for each positive-to-positive chord. State the full curve on the infinite lattice. State the brackets for translation-invariant half-filled **minimizers** or the corresponding spatial averages, conditional as indicated in part (a). On a torus the local stationary inequalities survive in the applicable windows. Recompute the brackets using an upper bound for that same torus, and use a valid finite free bound wherever needed. No implication from the infinite Slater integral to an upper bound of the same value on every torus has been shown.

## Independent arithmetic record

Only the snapshot data, the report and its benchmark notes enter the comparisons. I consulted selected sections of `verify_mott_curve.py` to decode the otherwise unspecified basis, group labels, normalization, residual convention and trial parameters. I did not run or import it, copy code, use its computed results, or open `ed_sanity.py`. The new verifier normal-orders words with explicit spin equalities and recomputes the vacuum independently. The separate bitstring program reads the two exported residuals as test polynomials and rebuilds the other side from the raw files. No GPU or Lean tools were used.

### Rational comparison, lines 9–26 and 81–93

Here \(U\) is the dynamics coupling for the offset rows and \(V\) the coefficient of double occupancy in the target. Equal labels denote energy certificates with **no** dynamics rows. The independently recovered fraction uses the numerator of the exact identity after the remainder charge. The charge column gives the penalty in units of \(1/S\), with \(S=2^{80}\) in every file. Every decimal in this table is a strict downward rounding. The last column is a sufficient side length in sites.

| U | V | Recomputed | Claimed | Printed lower | Charge numerator | Side |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | 2 | `-1456482737212002632486617/1208925819614629174706176` | `-1456482737212002632486617/1208925819614629174706176` | -1.204774282739935 | 16176275390884510 | 21 |
| 4 | 4 | `-1087595618222593003201429/1208925819614629174706176` | `-1087595618222593003201429/1208925819614629174706176` | -0.899638009691354 | 30868460415103186 | 13 |
| 6 | 6 | `-209318196282376467112217/302231454903657293676544` | `-209318196282376467112217/302231454903657293676544` | -0.692575815277405 | 39306320776591124 | 11 |
| 8 | 8 | `-669497305724815777794505/1208925819614629174706176` | `-669497305724815777794505/1208925819614629174706176` | -0.553795191452055 | 75307330925572142 | 9 |
| 12 | 12 | `-467218082995978437538481/1208925819614629174706176` | `-467218082995978437538481/1208925819614629174706176` | -0.386473740088465 | 35396083609909530 | 9 |
| 2 | 5 | `-433645354837479192376135/604462909807314587353088` | `-433645354837479192376135/604462909807314587353088` | -0.717406060491 | 25275945140861182 | 15 |
| 4 | 2 | `-1445405789185600903058715/1208925819614629174706176` | `-1445405789185600903058715/1208925819614629174706176` | -1.195611646087 | 13971394266456736 | 9 |
| 4 | 8 | `-546762991318175260611721/1208925819614629174706176` | `-546762991318175260611721/1208925819614629174706176` | -0.452271746080 | 23019889240241152 | 9 |
| 6 | 4 | `-1077837165341307939507579/1208925819614629174706176` | `-1077837165341307939507579/1208925819614629174706176` | -0.891566006660 | 17103269237187088 | 9 |
| 6 | 12 | `-77246880884585122710905/302231454903657293676544` | `-77246880884585122710905/302231454903657293676544` | -0.255588488992 | 28219627423970486 | 9 |
| 8 | 6 | `-207434315520002337298891/302231454903657293676544` | `-207434315520002337298891/302231454903657293676544` | -0.686342576706 | 16655485097501796 | 9 |
| 8 | 16 | `-96447509969695383592529/604462909807314587353088` | `-96447509969695383592529/604462909807314587353088` | -0.159559020752 | 30045543756078262 | 9 |
| 12 | 9 | `-147107344757218992346363/302231454903657293676544` | `-147107344757218992346363/302231454903657293676544` | -0.486737374190 | 20293145471977618 | 9 |
| 12 | 24 | `-2656866393639117728961/37778931862957161709568` | `-2656866393639117728961/37778931862957161709568` | -0.070326667871 | 36308935253335834 | 9 |

The five PH fractions also agree exactly after subtracting \(U/4\). Their decimals and line 24 use equality signs where an approximation or downward inequality is needed. The distinction is real. For example, the first PH fraction has reduced denominator \(2^{80}\) and cannot equal a terminating 15-place decimal. All five energy basis counts and all nine offset basis counts agree with the report, as do 31,888 Pauli rows and 1,167 commutator rows in total. The individual scalar and density coefficients are in `r4.1.out`.

## Mathematical audit

### Convention and thermodynamic state space, lines 5, 30, 145, 149–151

Write \(M\) for the number of sites and \(\mathcal N\) for total charge. The exact finite operator relation is
\[
 H_{\rm PH}=H_{\rm std}-(U/2)\mathcal N+UM/4.
\]
Thus \(e_{\rm std}=e_{\rm PH}+U/4\) at unit mean density. It is an operator shift by a scalar on the fixed half-filled sector. The two positive coordinate bonds per site each enter with their reverse. Summing spin inside a hopping monomial leaves four directed terms of coefficient \(-1\) per site. This agrees with the ordered-pair convention in [Han, Eq. 5](https://arxiv.org/pdf/2006.06002v2#page=3). On a periodic length-two axis parallel bonds survive. An open plaquette has four bonds, the periodic one eight.

Use the infimum over translation-invariant CAR states with mean density one. This compact slice is nonempty and the local functional attains its minimum. The identification with the canonical thermodynamic energy uses locality. Spatially averaged finite-volume states have translation-invariant limit points with the required density, and boundary terms cost \(O(|\partial\Lambda|)\). Conversely restrict a trial state to a large tile and dephase in total tile charge. This leaves the intratile energy unchanged. The sector probabilities have mean charge equal to the tile area. Approximate them by rational probabilities with exactly that mean, possible by the rational vertices of this finite probability polytope. Use the corresponding proportions of fixed-charge tiles in a larger box. Their even product has zero hopping across cuts, whose total energy cost per site is \(O(1/\text{tile side})\). Fill leftover sites singly and take the large-box limit first. This proves equality of the energy densities. The same tiling argument explains the open-cluster upper bounds in line 145. For nonuniform states the argument controls averages, never a distinguished site's \(D\).

### CAR, positive forms and the actual identity, lines 7–23, 57, 81–106

For a list \(p=((a_j,b_j))_{j=1}^m\) define
\[
 E(p)=\sum_{\sigma_1,\ldots,\sigma_m}
 c^\dagger_{a_1\sigma_1}\cdots c^\dagger_{a_m\sigma_m}
 c_{b_m\sigma_m}\cdots c_{b_1\sigma_1}.
\]
The empty list gives \(I\). Swapping two whole pairs produces two minus signs. The adjoint interchanges each pair's sites. A single on-site pair gives \(n\), two such pairs give \(2D\). In `indep_mott_verifier.py` lines 96–173 the adjacent inversion \(cc^\dagger=\delta-c^\dagger c\) branches into an exchange and a possible contraction. The latter identifies two dummy spins or closes a spin sum of size two. Reconnection of the remaining annihilators to reversed creation order supplies the last permutation sign. This direct word procedure preserves formal Pauli dependencies until their explicit subtraction. Each ordinary Ward row sums the six permutations of three annihilation sites with **positive** coefficients. At fixed spin assignment at least two of the three spins coincide, so swapping their arguments gives cancellation, also when sites coincide by nilpotence. A row with all three tags \(-2\) instead inserts \([H_U,E(p)]\). The JSON field `U` is \(V\) in those files, and `dynamics` is \(U\).

The first two sectors use \(O_s=E(p)c_{r s}\) and \(O_s^\dagger\) as column operators, with the spin trace of the outer product. In the last sector the first pair is external, \(T_{ab}=c^\dagger_{i a}E(p)c_{j b}\). The bilinear is twice the Hilbert–Schmidt pairing minus the trace pairing. On the diagonal it is
\(2T_{12}^\dagger T_{12}+2T_{21}^\dagger T_{21}+(T_{11}-T_{22})^\dagger(T_{11}-T_{22})\).
No projection onto a particular spin state is needed.

Let \(\rho\) range over the four real characters \(1,\det,\chi,\det\chi\) and the planar representation of \(D_4\), where \(\chi\) changes sign on interchanging axes. Write \(f(k)=\rho(k)_{11}\), \(d=\dim\rho\). Project a seed \(gX\) as \(\sum_k f(k)k(gX)\) and multiply its Gram form by \(d/8\). After point-group averaging, the coefficient of \(X^\dagger(qY)\) for column labels \(g,h\) is \(f(gqh^{-1})\), by \((d/8)\sum_k f(k)f(ka)=f(a)\). The verifier checks the convolution for every label and relative element. It takes one triangle of the real symmetric Gram and doubles off-diagonal terms in the Hermitian part. This operation would be wrong for an unsymmetrized complex functional. Here it represents \((A+A^\dagger)/2\), preserving positivity. Translation fixes an anchor, and all rotations, reflections and adjoints are identified with multiplicity retained. Each equivalent term has the same averaged image, irrespective of its stabilizer. The diameter bounds include opposite rotated seeds and a one-step halo for commutators.

For each block I assembled \(G=LL^T\) from signed hexadecimal entries, tested symmetry, and actually eliminated \(G\) (`indep_mott_verifier.py` lines 187–259). A positive pivot \(p\) subtracts \(zz^T/p\) from the trailing matrix. Exact division by \(\sqrt p\) on each leg is used only when that root and every quotient are integral. A negative pivot fails. A zero pivot is valid only if the residual column is zero. All pivots equaled the predicted \(L_{jj}^2>0\), including in the block of order 345. The smallest factor diagonal was 7,801,973. The factor argument in line 106 would itself suffice.

**The files do not directly give a zero-remainder identity at the printed bound.** In the averaged Hermitian quotient, write the verified relation as
\[
 S h_V=P+\sum_j w_j[H_U,E_j]+\lambda I+\mu n+\sum_p r_p E(p).
\]
Here \(P\) is the positive form, the Pauli identities have been removed, and the density residual is included after subtracting \(\mu\). The check starts with coefficients \(-4S\) on the hopping orbit and \(SV/2\) on the double pair, then subtracts all supplied terms. It also gets \(\lambda\) independently from the vacuum using only bare single-particle creation columns (`indep_mott_verifier.py` lines 272–332). With \(C=\sum_p2^{|p|}|r_p|\), the answer is \(B=(\lambda+\mu-C)/S\). Every \(C\) is nonzero. For example the \(U=8\) charge is \(75307330925572142/2^{80}\). Dropping it is unjustified.

This is convertible to the requested exact SOS identity modulo the density equation. In \(S(h_V-B)\) one retains \(\mu(n-I)\), the commutator and \(P\), and adds the positive remainder \(CI+\sum r_p E(p)\) after Hermitian averaging. For each spin word \(W=A_1\cdots A_m\), each \(A_i\) a single CAR letter, and sign \(\epsilon=\pm1\),
\[
 I+\epsilon\,\mathrm{Re}\,W
 =\tfrac12(I+\epsilon W)^\dagger(I+\epsilon W)+\tfrac12(I-W^\dagger W).
\]
The last difference telescopes as the sum of \(B_i^\dagger(I-A_i^\dagger A_i)B_i\) with \(B_i=A_{i+1}\cdots A_m\). Each middle factor is \(A_i A_i^\dagger\). Expanding \(E(p)\) has exactly \(2^{|p|}\) spin assignments including zero terms. This proves the remainder estimate and gives explicit additional squares with rational weights. A bare equality omitting both this correction and the density equation is a different assertion.

### Symmetry and stationarity, lines 54–57, 81–93, 149–151

A translation-invariant minimizer need not be pure, spin symmetric or PH invariant. The operators being bounded are spin scalars. Spin flip or Haar averaging over spin rotations preserves the kinetic energy, \(n\) and \(D=n(n-1)/2\). Point-group averaging preserves the directed-bond sum. On the bipartite plane let \(c_{x s}\mapsto(-1)^{x_1+x_2}c^\dagger_{x s}\). For a nearest neighbor the sublattice minus sign cancels the CAR minus sign and reverses the hop. This automorphism sends \(n\mapsto2-n\), \(D\mapsto1-n+D\) and preserves the centered interaction. At unit mean density it preserves both energy and mean \(D\). It commutes with translations up to parity, which is harmless after gauge averaging. One can thus average over gauge, spin, lattice point group and PH including its action on spin rotations, obtaining a symmetric state with identical target values. No PH symmetry on odd periodic squares is needed in the local checks. Likewise, taking weak limits of spatial averages preserves existing bulk averages but need not preserve a particular local expectation.

**Precise stationarity statement.** For a strongly continuous CAR dynamics generated on local observables by an even, uniformly bounded finite-range interaction, \(\delta X=i\sum_{Z\cap\operatorname{supp}X\ne\varnothing}[h_Z,X]\). This is a finite sum. A dynamical ground state satisfies \(-i\omega(A^\dagger\delta A)\ge0\) on the generator domain. Equivalently in the ground-state GNS formulation, the dynamics is implemented by a nonnegative generator with invariant cyclic vector of energy zero. Inserting \(A=I+zX\) in the inequality for arbitrary small complex \(z\) forces the linear term \(-iz\omega(\delta X)\) to vanish. Hence every such ground state is stationary for its own dynamics, without uniqueness, a gap, clustering, differentiability in \(U\), or translation invariance. The same local identity passes to interior limits of finite eigenstates. KMS states are invariant, but no finite-temperature KMS assumption is needed.

A minimum **energy density** without spatial invariance is insufficient. For \(H=\sum_i n_i\) the local superposition of vacuum and a pair at the origin, with equal real amplitudes and vacuum elsewhere, has zero limiting energy density but \(\langle[H,c^\dagger_{0\uparrow}c^\dagger_{0\downarrow}]\rangle=1\). Also, minimization at fixed density alone does not license the standard-Hamiltonian assertion for arbitrary charge-changing \(X\). For example a product of equal vacuum and pair amplitudes at every site minimizes \(\sum_i n_i\) at mean density one but has the same nonzero commutator. Chemical potential matters for these operators.

Line 151 cites [Bratteli, Kishimoto and Robinson, 1978](https://doi.org/10.1007/BF01940760), a spin-system theorem. Treating disjoint CAR algebras as commuting spin algebras would need justification. [Araki and Moriya](https://arxiv.org/abs/math-ph/0211016) discuss the CAR equilibrium framework. The following direct proof closes the precise gap for this submission.

* Given any translation-invariant trial state, gauge-average and mix it equally with its PH image. This preserves its PH energy and gives density one. Thus a translation-invariant density-one minimizer minimizes PH energy even without the density constraint.
* More directly, for a local self-adjoint number-conserving \(X\), place copies of \(\exp(itX)\) on a periodic array far enough apart that no interaction meets two supports. They are even and commute at disjoint supports. Their product defines an automorphism on local observables. Average the perturbed state over one period to recover translation invariance. The charge per cell is unchanged because each copy conserves the charge on its support.
* Its energy-density change is exactly the single-copy change of the sum of terms meeting the support, divided by the cell area. The derivative at zero of this two-sided variation is \(i\omega([H_U,X])\) divided by that area for the convention \(A\mapsto e^{-itX}Ae^{itX}\). It must vanish. Split a general number-conserving \(X\) into self-adjoint parts. Every \(E(p)\) in the data qualifies and commutes with \(\mathcal N\), so the PH correction drops out. This also proves the result without invoking the spin theorem or using PH.
* In the actual rows the verifier enumerates each touching bond once with both directions, and every interacting site once with coefficient \(U/2\) on the double pair. Disjoint even terms commute. It forms \(H_U X-XH_U\). Under Hermitian averaging this becomes \([H_U,(X-X^\dagger)/2]\). Using \(V\) in the dynamics would generally break the identity. No stationarity row contributes to any of the five energy files.

### Free endpoint, concavity and rounding, lines 19–50

For each fixed state the objective is \(K+UD\) on the same feasible set. At \((1-t)a+tb\), every objective is at least \((1-t)e(a)+te(b)\) for \(0\le t\le1\). Taking the infimum proves concavity on the whole half-line. Substituting both endpoint lower bounds preserves the inequality. The five exact chord slopes are positive, strictly decreasing and below \(1/4\). Their ordering is an additional check, unnecessary for the individual chord inequalities.

At zero coupling both spins occupy the negative half of the band \(\varepsilon=-2(\cos k_x+\cos k_y)\). Sublattice symmetry gives \(2\langle\varepsilon\,1_{\varepsilon<0}\rangle=-\langle|\varepsilon|\rangle\). The torus map \((a,b)\mapsto(a+b,a-b)\) preserves normalized Haar measure by pushforward, despite degree two. Now \(\varepsilon=-4\cos a\cos b\), giving \(-4(2/\pi)^2\). For Machin, \((5+i)^4=476+480i\), and multiplication by \(239-i\) gives equal positive real and imaginary parts. The argument is in the principal range since \(4\arctan(1/5)<4/5\) and exceeds \(\arctan(1/239)\). For \(A_m(b)=\sum_{j=0}^{m-1}(-1)^j/[(2j+1)b^{2j+1}]\),
\[
 \pi>16A_{16}(5)-4A_5(239)>3141592653589793/10^{15}.
\]
The function \(-16/p^2\) increases for \(p>0\), giving precisely the rational free bound in the counterexample above.

All ten downward-rounded line coefficients and all 25 half-step values agree with floors of the exact coefficients or exact interpolant, respectively. **Only the exact interpolant is continuous.** At 2 the left printed line gives −1.204774285, while the right gives −1.204774283. Both are safe since the displacement is nonnegative. Use the exact fractions to join the lines and to reproduce the sample grid. The two rounded formulae are not a single-valued definition on overlapping closed intervals.

### Trial energy and double occupancy, lines 52–93

For a minimizer at \(U\), the target at \(V\) has expectation \(e(U)+(V-U)D\). If \(e(U)\le E\), its certified lower bound \(L\) implies \(D\ge(L-E)/(V-U)\) for \(V>U\) and \(D\le(E-L)/(U-V)\) for \(V<U\). Use the maximum lower and minimum upper. This works through a kink for every minimizing state. A stationarity certificate controls this expectation at the specified dynamics only. An interpretation as a free-standing energy lower bound at \(V\) would be incorrect.

For a staggered field \(g>0\), in the folded momentum basis \(k,k+(\pi,\pi)\) the spin-\(\sigma=\pm1\) matrix has diagonal \((\varepsilon,-\varepsilon)\) and both off-diagonal entries \(-\sigma g\). Its square is \(w^2I\), \(w=\sqrt{\varepsilon^2+g^2}\). Fill the lower projector \((I-h_\sigma/w)/2\) for both spins. The two spins and half-zone normalization cancel. The kinetic trace per site is \(-\langle x/w\rangle\), \(x=\varepsilon^2\). Local spin densities are \(1/2\pm m\), interchanged on the two sublattices, with \(m=g\langle1/w\rangle/2\). Independent spin sectors give \(D=1/4-m^2\). The staggered field is absent from the physical trial energy. A one-site translation mixture restores invariance. This is an infinite-lattice projection state, or the limit of its even periodic approximants.

For \(q\) below set \(g=4/q-q/2,\ b=g+q\), so \(b^2=g^2+8\). Expand \(1/w\) around \(x=8\) as
\[
 T_n(x)=b^{-1}\sum_{j=0}^n \binom{2j}{j}\left(\frac{8-x}{4b^2}\right)^j .
\]
For odd \(n\) the next derivative is positive on \([0,16]\) and the Taylor remainder is nonnegative on both sides. Thus \(T_n\le1/w\) and \(xT_n\le x/w\). The rational magnetization lower bound was checked positive before squaring. Using \(x=16\cos^2 a\cos^2 b'\), the Haar moments are \(M_j=\binom{2j}{j}^2\) from the constant Fourier coefficient in each cosine power. The verifier builds \(j^2M_j=4(2j-1)^2M_{j-1}\) and applies the difference operator \(M_j\mapsto8M_j-M_{j+1}\) successively, then uses the nested binomial series. This gives an exact rational upper bound
\[
 E_{\rm AF}=-\langle xT_n\rangle+U(1/4-g^2\langle T_n\rangle^2/4).
\]

| U | q | n | \(E_{\rm AF}\) rounded up at 15 places | Unconditional stationary bracket | AFQMC-conditional stationary bracket |
|---:|---:|---:|---:|---:|---:|
| 2 | 2478/1000 | 401 | −1.138855080145054 | [0.140483, 0.241142] | [0.152831, 0.222620] |
| 4 | 1767/1000 | 101 | −0.797029049549677 | [0.086189, 0.199292] | [0.101907, 0.167856] |
| 6 | 1280/1000 | 101 | −0.592695420765923 | [0.056184, 0.149436] | [0.066768, 0.117684] |
| 8 | 986/1000 | 101 | −0.465877058301433 | [0.038289, 0.108441] | [0.045592, 0.081022] |
| 12 | 664/1000 | 61 | −0.322471250264924 | [0.021012, 0.054756] | [0.024881, 0.039280] |

All 20 printed brackets, including both concavity-only columns, and the active offsets are correct. Using the displayed nine-place energy uppers also preserves the six-place roundings. The AFQMC upper inputs are exactly central value plus two listed standard errors, so equality at the printed precision is appropriate. Bounds in the table use directed floors and ceilings. At 8 the unconditional upper end comes from the ordinary energy at 4. The input uncertainty divided by offset in line 79 is about 0.159 for the specified example. Wider offsets reduce that contribution but also change the secant, so no general optimality follows.

## Independent finite-space challenges, lines 125–145

`indep_ed_check.py` lines 17–193 builds the entire fixed-number sector, including all spin sectors. Each signed letter counts occupied lower modes before flipping a bit. The dimensions are 6 and 70. Both Hamiltonian conventions are compared on every diagonal entry with identical hopping. Exact Faddeev–LeVerrier recursion gives \(p(z)=\det(zI-H)\) and the polynomial \(\operatorname{tr}(D_{\rm tot}\operatorname{adj}(zI-H))\). The program verifies a dimer factor \(z^2-Uz-4\), or the plaquette factor
\[
 z^3-3Uz^2+(2U^2-16t_c^2)z+24Ut_c^2,\qquad t_c=1\text{ open},\quad t_c=2\text{ periodic}.
\]
Here \(z\) is total energy. After rational isolation, the signs of the coefficients of \(p(h-y)\) at the upper isolating endpoint give exactly one root below \(h\) counting multiplicity. This proves the ground level is simple. At that root the adjugate divided by \(p'\) is the exact ground projector. Polynomial reduction and interval evaluation give \(D\) to width below \(10^{-20}\). All 30 open intervals in lines 129–143 contain the corresponding eigenvalues per site. Printed ED numbers below are floors to ten decimal places, with comparisons performed before formatting.

| U | Open plaquette energy | Open D | Periodic energy | Periodic D | Periodic stationary bracket, conditional / unconditional |
|---:|---:|---:|---:|---:|---|
| 2 | −0.7071067812 | 0.1132704598 | −1.6704238087 | 0.1444967722 | below / inside |
| 4 | −0.5256871209 | 0.0718313431 | −1.4142135624 | 0.1132704598 | inside / inside |
| 6 | −0.4086507638 | 0.0473017511 | −1.2122144505 | 0.0897958462 | inside / inside |
| 8 | −0.3300587396 | 0.0324979729 | −1.0513742418 | 0.0718313431 | inside / inside |
| 12 | −0.2347661488 | 0.0173265600 | −0.8173015275 | 0.0473017511 | above / inside |

For the dimer and open plaquette all five energy and nine raw \(e_U+(V-U)D\) comparisons pass, while **all 14 fail** for the doubled periodic plaquette. The open plaquette misses all five unconditional stationary brackets on the low side. In particular \(D_{\rm open}(2)<0.113271<0.140483\). On the periodic plaquette \(D(12)>0.047301>0.039280\) and \(e(4)=-\sqrt2<-0.899639\). All four types of bracket, including the one-sided cases, are recorded in `ed.1.out` in conditional ordinary, conditional stationary, unconditional ordinary, unconditional stationary order. These discrepancies do not refute an infinite-lattice theorem. A finite cluster may have a different energy upper bound, may fail local stationarity across open cuts, and may identify sites the certificate treats as distinct. Line 145 correctly limits its periodic test. The independent \(L=21\) violation is the scope issue.

**Matrix test.** The 2-by-2 Hilbert space is embedded as a plaquette with vacuum outside in a \(10\times10\) torus for the \(U=8\) energy and \((U,V)=(4,2)\) offset identities. Both windows are 9. The check sums over all centers and symmetrizes, applies the raw seed operators to bitstrings, retains every intermediate state outside the tile and contracts matching outputs with the Gram coefficients. It evaluates \(\langle Hi|Xj\rangle-\langle X^\dagger i|Hj\rangle\) separately. The only exported input is the residual polynomial before its norm is taken, including its scalar and density. The target compresses to the open plaquette Hamiltonian. No subtraction of a guessed finite-size constant is used.

Both comparisons give zero in every one of 4,900 matrix entries, in the independent adjugate ground contractions, and on 12 seeded random integer kets each. The offset commutator has 1,686 nonzero entries, so this tests more than a zero expectation. The equality covers the entire half-filled plaquette space after compression. The check does not diagonalize the 100-site torus. The unrestricted local polynomial check is the separate CAR calculation.

As a negative control, identify all sites modulo two **before** multiplying operators. In units \(1/(16S)\) the integer right-minus-left defect on bitstring 15, entry \((0,0)\), is 33506452487482838033331072 for the offset and 24587239977455392217435424 for the energy. The ground-state defect numerator is coprime to the corresponding cubic in both cases. The periodic commutator still has zero ground trace. This locates the folding error independently of stationarity (`indep_ed_check.py` lines 434–496).

## Literature and priority

* `LITERATURE_BENCHMARKS.md` lines 3–16 agree with [Han v2, Tables 2 and 3](https://arxiv.org/pdf/2006.06002v2#page=5) including the quoted AFQMC, DMET, DMRG, fitted entries and uncertainties. The finite-cutoff relaxation has a rigorous direction, but its printed numerical optima do not supply machine-checked rational lower bounds. The extrapolations carry uncontrolled error. Against the displayed \(K=7\) energies of −1.221, −0.913, −0.705 and −0.565 the gains floor to 0.016225, 0.013361, 0.012424 and 0.011204. Each gain is larger than a last displayed unit. The gaps to the quoted AFQMC centers round upward as printed. This establishes strict improvement over the **tabulated** numbers. It does not certify the precision of another solver's optimum.
* [Han, section 3.2 and Table 3](https://arxiv.org/pdf/2006.06002v2#page=6) explicitly assumes energy uppers and uses the DMRG values. The four ranges [0.160, 0.224], [0.106, 0.169], [0.071, 0.117], [0.049, 0.079] were transcribed accurately. The submission's conditional upper ends improve the first two, neither end improves the last two, and no unconditional stationary endpoint beats the corresponding Han endpoint. The two studies use different energy inputs. The stated plus-two-error inputs are less restrictive than the quoted DMRG centers at all four couplings.
* Lines 25–36 match [LeBlanc et al., Tables II–III](https://arxiv.org/pdf/1505.02290#page=23) including all five AFQMC energies, occupancies, uncertainties and the two \(U=12\) DMET/DMRG comparisons. The broad phrase “agree within errors” should specify the convention. At 12 the AFQMC and DMRG energy intervals at one quoted error are [−0.3695, −0.3691] and [−0.3690, −0.3688], disjoint. Absence of the sign problem does not turn a finite-sample thermodynamic extrapolation into a rigorous one-sided bound.
* Lines 38–40 correctly reject [1605.05435](https://arxiv.org/abs/1605.05435). The missing reference is [Qin, Shi and Zhang, arXiv:1605.09421, p. 8](https://arxiv.org/pdf/1605.09421#page=8). Its energies at 2, 4, 6 and 8 are −1.1760(2), −0.8603(2), −0.6567(3), −0.5243(2). Its four double occupancies match the cited AFQMC values. It supplies no 12 datum. These results do not replace the expressly selected LeBlanc inputs. For instance at 8 Qin's central value is already the LeBlanc plus-two-error threshold.
* Lines 18–23 describe [Wang et al.](https://arxiv.org/abs/2310.05844) on Heisenberg examples, [Bootstrapping Quantum Hamiltonians with Symmetry](https://arxiv.org/abs/2410.00810) on 1D Hubbard, and [Grover](https://arxiv.org/abs/2612.19847) on the charge gap consistently with those papers' scopes. A targeted search for infinite square-lattice Hubbard bootstrap, semidefinite and cluster lower bounds did not establish any stronger competing rational result at these five couplings. It cannot prove a priority claim or exhaustive negative finding about the named authors. [Valentí, Stolze and Hirschfeld (1991)](https://doi.org/10.1103/PhysRevB.43.13743) already gave lower bounds at arbitrary filling and coupling. Even monotonicity transports a bound at 8 to 12. `REPORT.md` line 15 should say “no entry in Han Table 2”. Line 26 explicitly disclaims an independent search. A first directly optimized bootstrap certificate at 12 remains **unverified**. General priority, optimality, a charge gap, a phase transition and a sharp crossover location do not follow from these data.

## Reproduction and coverage, lines 3, 26, 95–123, 147–154

Run from this directory. The scripts have the staged read-only path as a constant. The ED run needs the two local remainder files generated by the verifier. The following three flag sets were used on both scripts with `CUDA_VISIBLE_DEVICES=""` and Python 3.14.8. All six exit codes were zero, all stderr files empty. Pairwise `cmp` against run 1 succeeded for each script.

| Flags after python3 | Verifier stdout SHA-256, 3354 bytes | ED stdout SHA-256, 1643 bytes |
|---|---|---|
| `-I -B` | `51b00224974ac7641230d00608b1c88ca9df8b95523d164f213d0c3af2666b9e` | `e07dc3dec2d556b2897d65e9f2b416dbe971c96aad3e222a125bb3e6964d4865` |
| `-I -O -B` | `51b00224974ac7641230d00608b1c88ca9df8b95523d164f213d0c3af2666b9e` | `e07dc3dec2d556b2897d65e9f2b416dbe971c96aad3e222a125bb3e6964d4865` |
| `-I -B -W error` | `51b00224974ac7641230d00608b1c88ca9df8b95523d164f213d0c3af2666b9e` | `e07dc3dec2d556b2897d65e9f2b416dbe971c96aad3e222a125bb3e6964d4865` |

```bash
export CUDA_VISIBLE_DEVICES=""
python3 -I -B indep_mott_verifier.py
python3 -I -B indep_ed_check.py
```

All 14 compressed input SHA-256 values match lines 110–123. The independent stdout digests are specific to these scripts. I did not certify the author's historical stdout, mutation tally, unprovided earlier file, search traces or Lean claims. The \(U=6\) target was missed by the submitted energy fraction as acknowledged. The other three stated numerical targets were met. The unstaged −0.692358 run receives no credit.

**Adversarial tests, 209 killed, 0 survived.** These are differential tests on decoded coefficients and operators, plus matrix and analytic tests (`indep_mott_verifier.py` lines 479–556). Linear changes are applied before the absolute-value charge, avoiding a second expansion of all unchanged terms. No input digest is used as a rejection criterion. An initial scalar-only test missed an orbit-weight error because the charge compensated the scalar. I retained that mutation and added the independent one-particle vacuum evaluation. The final harness rejects it on every file.

| Mutated quantity | Killed / tried |
|---|---:|
| Numerators and denominators, both signs on every claim | 56/56 |
| Negative pivots and coupled zero pivots on assembled matrices | 28/28 |
| Last factor diagonal, orbit coefficient and CAR exchange | 42/42 |
| Hopping, interaction and Pauli multiplier | 42/42 |
| PH shift in energy files | 5/5 |
| Commutator sign and dynamics coupling | 18/18 |
| False pi lower bound, even Taylor order, chord slope and trial energy | 16/16 |
| Negative and coupled null pivots after a Schur step | 2/2 |

Controls include a genuinely singular PSD matrix and a nonintegral positive Schur complement. A weaker bound may still be mathematically true. Changing its fraction is rejected because the task requires the exact reported result. The kill rate measures this finite suite only.

**Disposition.** Retain the numerical claims under the repaired hypotheses. Reject the unrestricted scope of line 149. The exact infinite-lattice conclusions and the local certificates at the five positive couplings remain usable independently of that correction.
