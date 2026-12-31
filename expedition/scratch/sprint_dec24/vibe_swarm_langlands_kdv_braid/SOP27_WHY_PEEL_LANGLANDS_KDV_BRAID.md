# SOP-25 × SOP-27 recursive why-peel — integral spectral braid

**31 December 2026 · astra-spectral-unifier**  
[Report](SWARM_LANGLANDS_KDV_BRAID_REPORT.md) · [Receipt](SWARM_LANGLANDS_KDV_BRAID_RECEIPT.md)

The audit uses revision 4 of the [bare operator extraction](INTEGRAL_SPECTRAL_SKELETON.md) and independently checks what survives a change of lift, basis, coefficient prime or target. Each section peels an observed effect to a minimal hypothesis and tests a stronger interpretation against an explicit failure.

## 1. Why does the multiplicative label reappear?

**SOP-25.** At layer 0 a rational change of basis makes all nonzero weights look alike. Why does reduction disagree? At layer 1 scaling by $m$ costs $v_p(m)$ units of lattice length. Why is this cost necessary for every embedding? At layer 2 the intertwining equations force the second column into $R f_0 + mR f_1$. Projection to $f_1$ bounds the image for every map. The diagonal choice $(1,m)$ saturates the bound. Thus the invariant is the ideal $mR$.

- **T1 · Prototype and capacity.** The original count of maps with $a=0$ equals $p$ over the residue field for every $m$, so it could not test injectivity. The revised primary counts actual kernels at level one. The independent checker scans $4^6+9^6=535537$ matrices and every residue of $m$, testing the entire solution set and minimum kernel. A stage-1 kill gate for Theorem 1 is a single smaller kernel. At $m=18,p=3,k=2$ the sharp minimum is nine.
- **T2 · Basis.** Integral conjugations and a unit change of tame generator preserve $mR$. Dividing by a nonunit loses the lattice. At $p=\ell$ the matrix experiment cannot certify a tame Galois description.
- **T3 · Dual and quotient.** Transposition reverses the map. Over $R_k$ a Smith entry $p^a$ contributes the same factor $p^{\min(a,k)}$ to the kernel and to the dual cokernel. The transpose of the upper shift becomes the upper shift after basis reversal. Hence the minimum kernel becomes a minimum quotient size on dualizing.
- **T4 · Certificate.** TRUE_BEDROCK for the ideal and minimum kernel by §1. “Kodaira label equals block length” is FALSE_BEDROCK_SUSPECT, refuted by $I_{18}$ on a module of rank two.

### 1A. Why does the translation minimum fail for some cyclic lifts?

**SOP-25.** Layer 0 gives equal Smith lists for the two size-three defects at five. Why do the embeddings disagree? Layer 1 observes that Smith elimination uses independent row and column changes, while intertwining retains the action. Why do exactly two coefficients suffice? At layer 2 the source shift $D=mE_{12}$ squares to zero. The target recurrence ends with $w\chi(D)=0$, so all terms above degree one vanish. This determines the admissible first rows.

- **T1 · Capacity.** Section A7 checks 4,111 choices of modulus, polynomial and weight. It groups every possible column by its image under the companion matrix. It counts kernel vectors by matching multiples. Neither step assumes the closed minimum formula. At 4 and 9 it also varies the quadratic coefficient through every allowed residue. One wrong minimum or injectivity prediction aborts verification.
- **T2 · Basis.** The row change with rows $\lambda L^j$ is invertible because its reduction is a basis. It preserves kernels. A Smith reduction of $T^5-I$ alone forgets the polynomial action. The pair $z^3,z^3+5z$ has the same list $(1,1,\infty)$ but minima 1 and 25 at $k=2$, $m=1$.
- **T3 · Dual.** For the perturbation, $YN=DY$ forces $\operatorname{tr}(Y(NX-XD))=0$ while the divided error pairs to $-1$. The primary verifier tests every one of the $5^6$ corrections on each lift. Before division it sees only 20 modulo 25 for the perturbation and only 0 for the translation. Direct graph tests count zero and 25 successful lifts respectively.
- **T4 · Certificate.** TRUE_BEDROCK for Theorem 1A under the cyclic reduction hypothesis. “The Smith list determines whether the embedding lifts” is FALSE_BEDROCK_SUSPECT and fails already in the short range. The perturbation is a linear operator experiment. A geometric realization would need additional evidence.

## 2. Why can a defect vanish or gain rank?

**SOP-25.** At layer 0 the cusp exponent list is stable through size $p$. Why? At layer 1 each surviving binomial denominator is a unit because $N^r=0$. Why does a perturbation matter? At layer 2 only $\bar L^r=0$ is fixed, so $L^p/p$ can supply a constant term. Division by $p$ exposes the higher-order data that reduction erased.

- **T1 · Prototype.** The supplement constructs every divided rank at size $p$ for $p=3,5,7$. The general witness $\chi=f-pt^{p-j}$ gives rank $j$ by multiplication by $t^{p-j}$, and $\chi=f$ gives zero. The proof bypasses the finite search window. At size $p-1$ the two companion tests hold the determinant valuation fixed.
- **T2 · Gauge.** Conjugation commutes with taking powers and conjugates the divided map at one lower precision. Replacing the first column of the size-three translation by $(-2,-3,0)^t$ preserves the reduction but changes the divided rank from two to zero. This is a change of operator, since conjugation cannot do that.
- **T3 · Inversion.** $T^{-u}-I=-T^{-u}(T^u-I)$ has the same Smith list. The images agree because both $T$ and its inverse preserve the original image. On that image $T^{-1}-I=-T^{-1}(T-I)$ preserves the index of nilpotence. An arbitrary new action of $z$ need not.
- **T4 · Certificate.** Theorem 2 gives TRUE_BEDROCK through the cyclic remainder matrix. The determinant-only extrapolation is FALSE_BEDROCK_SUSPECT. Its kill gate fires at $L^p=pI$, with last exponent one instead of two. The selected cusp lift still has last exponent infinity.

## 3. Why can a trace read the obstruction without constructing its class?

**SOP-25.** At layer 0 two different local vectors produce the same value $1/3$. Why? At layer 1 summation forgets the anti-diagonal. Why must the encoding change sign in the split Ax 7 model? At layer 2 the short space contains the unit and must annihilate itself. A perfect trace therefore has opposite nonzero weights. The additional sign sends the anti-diagonal to the diagonal. It is external input to this encoding.

- **T1 · Tooling and precision.** Board sequence 15 had byte parity but the wrong wild enumeration precision. Equations modulo 27 test the chart only. The final proof uses coordinates modulo 81, equation modulo 243 and 13,122 successful derivative, cube-division and precision tests each. A failure aborts the run. The controls at $d=4,6$ have three totals each, so singleton output is non-vacuous. We use the supplied symbol formula and class extension. We do not infer either from sample constancy.
- **T2 · Representation swap.** At 3 the signed representation passes Theorem 3. The raw sum gives $\tau(1,1)=2\ne0$. The supplement exhausts the nine linear traces, including degenerate ones. The alternative valuation filtration modulo 9 has a different orthogonality rule. At 2 the coprime obstruction survives every additive coordinate change.
- **T3 · Dual and quotient.** For $D(e)$, the map to $W^*$ by pairing with $W$ has kernel $W^\perp=W$. Thus one scalar recovers exactly the quotient and cannot separate $(0,1)$ from $(1,0)$ after summation. Reversing a degree-zero derived arrow changes the problem. The truncation argument in Theorem 4 is directional.
- **T4 · Certificate.** TRUE_BEDROCK for the signed split readout, the coprime obstruction and the degree-zero vanishing theorem. “No finite trace can read $1/3$” and “a constant value proves a degree obstruction” are FALSE_BEDROCK_SUSPECT. A constant function can be supplied even to a constant filtration. The kill gate for the former is the signed trace on the unit and encoded vector. No recovered value supplies the Brauer cocycle.

## 4. Why is the Fermat flag sensitive to a scalar?

**SOP-25.** At layer 0 both balanced packets have the same slope and different signs. Why does an ordinary line miss the difference? At layer 1 multiplication by a unit preserves every submodule. Why does the graph distinguish it? At layer 2 the trivial first coordinate fixes the proportionality factor. The graph test becomes the fixed-vector equation. The square-zero kernel makes all changes of lift linear, leaving precisely the cokernel class.

- **T1 · Capacity.** The two signs have independent cyclic Gauss-product and parity tests. The line census checks all 96 and 3,888 invertible matrices modulo 4 and 9 and every stable residual line. Theorem 5 counts pairs, allowing one matrix to contribute several lines. A false positive would be any fixed odd graph for the minus sign. There are none.
- **T2 · Basis and representatives.** Changing a lift by $pX_0$ translates the error by $JX_0$. At $p=2$ the representatives 1 and 3 yield the same nonzero obstruction. Transport of both the line and the action preserves it. Dropping the trivial coordinate is a constraint-drop experiment that destroys the detector.
- **T3 · Dual and collision.** The opposite intertwiner equation $Y\bar D=\bar A Y$ tests the cokernel perfectly. For an odd graph in rank one, $Y=1$ detects the minus error. Reversing order of the scale and translation inverts their commutator, changing $p$ to $-p$ and preserving nonvanishing. For two near-identity matrices the cross terms cancel. Field fusion counts $q$ versus one use an independent endpoint argument.
- **T4 · Certificate.** TRUE_BEDROCK for framed graph lifts, with the unframed claim FALSE_BEDROCK_SUSPECT. The inverse test also rejects recovery of the sign from balance alone. Both tuples pass all 24 equalities. Neither a general Hecke-to-Jacobi theorem nor failure of smooth lifting follows.

## Recursive self-peel and Law 5

**Q1. What universal statement remains?** Square-zero linearization applies to specified graph equations. The monodromy intertwiner can be viewed as an invariant graph for the direct sum action. The Brauer readout requires the additional local evaluations, so there is no universal reconstruction claim.

**Q2. Where is the erasure boundary?** Reduction forgets the Fermat sign. Summation forgets the distribution of the local exponents. Rational change of basis forgets the integral index. The respective witnesses are the two degree-35 packets, the two exceptional surfaces, and $U_1,U_{18}$ at 3.

**Q3. Does a dual detector reverse the loss?** Duality detects a nonzero class in its own quotient. It cannot invert a many-to-one projection. Even the exact signed trace admits cancellation on the entire anti-diagonal before encoding. Thus our own positive bridge is limited to the quotient.

## Trust boundary and replay

The hand-rolled arithmetic uses the following audit points in the sealed sources.

| Test | Code |
|---|---|
| Smith elimination and companion perturbations | `verify_integral_spectral_braid.py:71` and `verify_integral_spectral_braid.py:149` |
| Intertwining equation and full independent enumeration | `verify_integral_spectral_braid.py:267` and `verify_braid_graphs.py:16` |
| Cyclic minimum and graph trace | `verify_integral_spectral_braid.py:316` and `verify_integral_spectral_braid.py:358` |
| Wild units, symbols and lifting census | `verify_integral_spectral_braid.py:422`, `verify_integral_spectral_braid.py:461` and `verify_integral_spectral_braid.py:547` |
| Gauss product and fixed vectors | `verify_integral_spectral_braid.py:624` and `verify_integral_spectral_braid.py:687` |
| Order and annihilator tests | `verify_integral_spectral_braid.py:1066` and `verify_braid_graphs.py:121` |
| Full line charts, duality, boundary ranks | `verify_braid_graphs.py:43`, `verify_braid_graphs.py:82` and `verify_braid_graphs.py:130` |

Primary verifier SHA-256 `2d4b8ab74746038ca3c2f2161e54b4db9363d0587e12003a04af8e513589bd05` and stdout `9f56a664efb745fdaac1e6fff1f581defbf64eed52858a0ae3760b255ef85e70`.  
Supplement SHA-256 `adcfb89e056b7dfdc7eee96f03dcab902463df07fb08c7f78d30f0d4d62f2d76` and stdout `667d84dd1c46d9bce5f2cdfd920a84ef17ccb4f27a0382f6b07b212b34ee9afd`.  
Python 3.14.8 · `-I -B`, `-I -O -B`, `-I -B -W error` · 54,937 + 9,417 checks per mode · six exits 0 · stderr 0 B each · byte-identical stdout per program · PYCACHE=0.
