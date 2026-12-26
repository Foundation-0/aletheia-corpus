# SOP-27 Why-Peel · U-2 · Pythagorean Kerr thresholds

**Verdict.** Extremal isolation is false. In the integer window $1\le m\le n\le30$, over *all* rational $0<\chi<1$, 48 lower thresholds are quadratic units. Exactly 14 have norm $+1$ and 34 have norm $-1$. The next lower quadratic occurs at $n=70$. In the same window there are another 464 cubic triples. The counts are per label and spin. With $m<n$ they drop to 44 and 435. The latter cut permits an integer $\ell$ with $m\le\ell<n$. Neither cut makes the leading frequency an exact physical spectrum.

**Sources.** [Companion caustic](https://github.com/Foundation-0/fractals/pull/68) at e884cf35d9338bdbc856e576bc8192a76dca58d2, [new proof](https://github.com/Foundation-0/fractals/blob/e7eaf31359dcd8346e200e31f17125f48347fa9b/studies/kerr-subextremal-units/ANALYSIS.md), [PR](https://github.com/Foundation-0/fractals/pull/70), local [original rows](../wave3_unlocks/U1_U5_EXACT_VERDICTS.json), [interpretation](../wave3_unlocks/U1_U5_REPORT.md) and [replay](replay.json). The five prior probes and the preceding shipping and crosscheck scripts were inspected. The original Kerr program reproduced the recorded output hash. Its verdict already identifies both signed Pell equations. The extensions here are the field split at rational spin, the missing second Pell family, the absolute cubic test, rational label criteria, branch decisions and independent checks.

## L0 · What exactly failed?

At $(n,m,t,\chi)=(2,1,3/4,24/25)$ we have $s=7/25$, $P=(X+3)(X^2-3X+1)$. The lower root is the square of the golden unit at $(1,1,1,1)$. One coincidence suggests the stronger guess that all surviving subextremal examples are squares. A square of a unit in a real quadratic field has field norm $+1$. Already $(5,1,7/25,175/337)$ gives $(\sqrt{53}-7)/2$ of norm $-1$. It cannot be the square of a unit **in that field**. The golden case itself reappears at $(1,2,1/2,4/5)$ outside the census. Keeping the polynomial fixed, keeping the label domain fixed and keeping $t=1$ fixed are three separate restrictions.

## L1 · Why could the constant term move?

In geometric units the outer horizon radius is $1+s$ and $2\Omega_H=t=\chi/(1+s)$ with $s=\sqrt{1-\chi^2}$. The leading hydrogenic frequency in the simulator is $\alpha(1-\alpha^2/(2n^2))$. Growth requires this to be below $mt/2$. The equality is $P(X)=X^3-LX+Ct=0$ with $L=2n^2$ and $C=n^2m$. Thus the spin changes the constant term while leaving the two other nonleading coefficients fixed. For a Pythagorean spin $t=v/u$, $s=(u^2-v^2)/(u^2+v^2)$, $\chi=2uv/(u^2+v^2)$ with $0<v<u$. Every rational in the open interval is available as $t$. At extremality the freedom disappears.

The invariant under $X=ny$ is the shape $y^3-2y+h$ with $h=mt/n$. The unscaled root's minimal polynomial need not survive this change. In particular a rational rescaling changes an absolute degree-$d$ norm by a $d$th power. This is why the cubic classification must use the original variable.

## L2 · Why a Pell equation, and where is the sign?

Write the quadratic as $X^2-kX+e$ where $e=\pm1$ and $k$ is a signed trace. If $t$ is rational, the zero quadratic coefficient of $P$ forces the third root to be $-k$. The coefficient of $X$ forces $k^2-2n^2=e$ and the constant gives $Ct=ek>0$. Put $K=|k|$. Then $k=eK$, not always $+K$. Even for rational $n$, the denominator of $n$ has square dividing 2. It is one. The descent $(K,n)\mapsto(2n-K,K-n)$ stays positive until $(1,1)$, flips the sign and strictly decreases $n$. Therefore $K+n\sqrt2=(1+\sqrt2)^j$, $j\ge1$. All choices $m>K/n^2$ and $t=K/C$ work. At $t=1$, integral $m$ would imply $n^2\mid K$ whereas $\gcd(n,K)=1$. The failed extrapolation silently retained that divisibility after the spin moved.

The coefficient pairs $(K,n)$ through the cutoff are $(1,1),(3,2),(7,5),(17,12),(41,29)$. The first pair has no subextremal $m\le n$. The others allow every $1\le m\le n$. These are 48 triples but only four distinct lower quadratic values. The field generating the sequence of coefficients is fixed. The discriminant $K^2-4e$ of the root varies. A single sequence of powers of $\varphi$ would already miss the second field.

For degree three the original monic cubic has to be minimal. Its constant must be 1 since positive, so the norm is $-1$. Integrality forces integer $n$, and $n=1$ admits the root 1. Neither rational unit is a root for $n\ge2$. Hence $n\ge2$, $m>1/n^2$, $t=1/C$ is necessary and sufficient.

## L3 · Why does rational spin fail to fix the coefficient field?

The inverse map $\chi=2t/(1+t^2)$ identifies $t$ and $1/t$. A rational spin off the rational circle chart exchanges them under field conjugation. Since $t=(L\alpha-\alpha^3)/C$, a quadratic extension then sits inside every root field. Degree three is impossible. At degree two it is the entire root field. In particular conjugating a root now changes the equation, so the preceding rational factor argument would discard valid roots.

Reduce $Ct=A\alpha+ke$ with $A=L+e-k^2$. Its trace $T=k(A+2e)$ and norm $N=e((L+e)^2-Lk^2)$ must satisfy $\chi T=2C$ and $N=C^2$. With $D=k^2-4e>0$ nonsquare, $T^2-4N=A^2D$. Discard $A=0$. The smaller embedding $\alpha=(k-\operatorname{sgn}(A)\sqrt D)/2$ in the sense of **smaller target** gives $0<t<1$ and the other gives $1/t$. This proves sufficiency without squaring away a sign. The remaining tests are positivity and the derivative.

For integer labels the norm equation modulo $n^2$ is $0\equiv e$, hence $n=1$. Positive norm would give $m^2=9-2K^2<0$. Negative norm gives $m^2-2K^2=-1$, $k=-K$. Omit $(m,K)=(1,1)$. Every subsequent odd power of $1+\sqrt2$ gives $\chi=2m/(K(K^2+1))$. At $m=7,K=5$, $s=12\sqrt{29}/65$, $t=(65-12\sqrt{29})/7$. This first exception has a genuine lower root and violates $m\le n$. The statement that non-Pythagorean rational spins are obstructed is correct for the original integer window at degree two and false for unrestricted labels.

## L4 · Why are the two familiar half-angle constants absent?

The trace of $\sqrt2-1$ is $-2$. The trace of $2-\sqrt3$ is 4. Oddness of $K$ excludes both on the first chart, and the second integer family has only odd negative traces. The stronger rational-label question needs more. For negative norm, writing $n=a/b$ in lowest terms gives $(b^2C)^2=2K^2a^2b^2-(2a^2-b^2)^2$. An even $K$ gives 3 modulo 4 for odd $b$ and 12 modulo 16 otherwise. A multiple of three gives 2 modulo 3.

For either sign let $w=2n+1/n$, $z=2n-1/n$ and $y=nm$. The difference $w^2-z^2=8$ is fixed. The norm becomes $y^2=w^2-2K^2$ or $y^2=2K^2-z^2$. Thus two elliptic curves classify trace occurrence, with $X=w^2$ for positive norm or $X=-z^2$ for negative norm. On the first, doubling supplies three square differences and torsion cannot supply one because integral squares differing by 8 must be 9 and 1. On the second the class vector $(-1,-1,1)$ is required in factor order $X,X-8,X+2K^2$. Ordinary local solubility leaves a gap. The exact group criterion in the proof does not promise a uniform terminating generator algorithm.

For trace four the scaled first curve is $Y^2=X(X-2)(X-8)$. Descent with coefficients $(-10,16)$ and $(20,36)$ gives images $\{1,2\}$ and $\{1,-2\}$, so rank zero. The companion excludes $-6,-3,3,6$ mod 9 and $-1,2$ mod 16. All 672 primitive residue pairs across those six covers were checked. The descent theorem and torsion integrality are explicit mathematical inputs, [Lemmas 16.3–16.5 and 10.4](https://qk206.user.srcf.net/notes/elliptic_curves.pdf#page=60). At trace ten an even trace really does occur for rational labels, $(7,1/49,1/5)$ in $(n,m,\chi)$ gives the upper root $5+2\sqrt6$. Extending the integer parity exclusion to this domain would be false.

## L5 · Why is there no merger here?

The derivative is $3X^2-L$ and the discriminant is $4L^3-27C^2t^2$. A positive unit root has to be on one of the two sides of $n\sqrt{2/3}$. At equality the cut would be $t_*^2=32n^2/(27m^2)$ and $\chi_*=24\sqrt6\,nm/(27m^2+32n^2)$. This is irrational for rational positive labels. Moreover the inverse formula describes the outer horizon cut only if $t_*<1$. At $m\le n$ the cut is beyond the chart. At $(1,7)$ it is accessible, but $7/65$ is below it. A fold predicate and a unit predicate answer different questions. An endpoint returned after clipping can fail even to be a zero.

## L6 · Bedrock stop

The physical input stops at the Kerr outer horizon and the leading bound-state approximation used in [the repository](https://github.com/Foundation-0/fractals/blob/2d2836d2f902908e34cf9d825072ef0d4e71e827/gravitational-atom/atom.js) and described by [Baumann, Chia and Porto](https://arxiv.org/abs/1804.03208). Changing the frequency expansion changes the polynomial. No numerical comparison here supplies the missing error control. Mathematically the two sheets follow from the rational circle parametrisation, the root degrees from the tower law, the two integer families from monicity, trace, norm and explicit descent, and the rational extension from the elliptic group law and isogeny descent. The familiar quadratic fields in other problems do not imply a shared dynamical law. Stop here. No discovery or priority claim about the underlying theorems.

### Adversarial accounting

* 6,702 verifier predicates, 42,168 independent checks and 18 algebraic changes killed at their designated checks. The latter run with no reference certificate. Four altered certificate files were also rejected. [Audit](audit.txt) and [mode hashes](parity.json).
* The direct oracle uses two-component arithmetic on $2\alpha$ and the sign of the derivative. No verifier imports. It scans both signs of every possible trace using a bound implied by the target norm, checks each original field and tests both sheets of the irrational examples. The 96 perturbed spins and 96 perturbed rational parameters are matched to the same labels. The scripts also reject endpoint and reciprocal chart inputs.
* A separate [local grid](rational_grid.json) compares the two routines at rational $n=a/b$ with $1\le a\le15$, $1\le b\le10$, $|k|\le36$. It derives $C$ by multiplying the targets in both embeddings. Fourteen matching cases include negative, lower and upper roots. This extra comparison reuses the programs, and is excluded from the independent count.
* The public proof also separates degree one, four and six in the integer window. At $(1,1)$ every $\chi=2/j$ with integer $j\ge3$ gives sextic units. Thus even the bounded label window has infinitely many units if all degrees are pooled. Neither 48 nor 512 counts that larger set.

## LPI-95 · Five neighbour gates

The following are proposed tests. The calibration examples above are available now. No success is assigned to a future gate.

### U-1 · Same polynomial, new observable — collisions of spins

For integer $m\le n$ write each quadratic spin as the reduced ratio $K/(n^2m)$ before the inverse map. Test whether different Pell levels can produce the same spin. Start with the first 12 nontrivial levels. For a pair solve $K_i n_j^2m_j=K_j n_i^2m_i$ by reducing the ratio and testing its primitive positive pair against the two bounds. Match against a brute enumeration through $n=70$. Kill injectivity with one collision, retaining both labels and checking the two actual lower roots. If no collision appears, bound the common divisors of distinct Pell denominators before inferring anything universal.

### U-2 · Same boundary, new physical approximation — first frequency correction

For the four low levels and $m\le\ell<n$ substitute the documented next-order frequency at the *same* spin and root. Reduce the residual in the minimal quadratic field after clearing denominators. Use the leading expression as zero control and change the hyperfine sign as a matched mutant. A single nonzero residual kills persistence at unchanged parameters. Only a new equation and a branch proof could certify retuning. This is a question about a truncated series, with no implied statement about exact modes.

### U-3 · Same valuation, different sequence — Pell denominator transfer

At $m=1$ the chart denominator is $n_j^2$ because $K_j$ and $n_j$ are coprime. Test the odd-index 5-adic pattern against the prior physics0 defect for $j=3\cdot5^a$, $0\le a\le10$ using modular powering. The target is $v_5(t)=-2(a+1)$. Match with odd indices prime to 3 and record $v_5(\chi)$ separately because $1+t^2$ changes valuation. One contrary valuation kills the transfer in that coordinate. Never transport a slope through the inverse spin formula without testing its denominator.

### U-4 · Same field constraint, new group — rational-label trace spectrum

For $3\le K\le20$ on the positive curve compare explicit non-torsion points with two-isogeny upper bounds. For $1\le K\le19$ odd and prime to 3 on the negative curve test the required square class using certified generators where available. Calibrate with $K=4$ and the rational-label witnesses at 5 and 10. A local point without a global certificate remains undecided. One certified rank-zero positive curve carrying an admissible unit, or a negative unit outside the computed image, kills the implementation. An unproved rank bound cannot classify an absent trace.

### U-5 · Same chart, new degree — chord iteration and sextic units

Start at $n=m=1$, $\chi=2/j$, $3\le j\le50$. Build the sextic by eliminating the reciprocal parameter and independently factor it over the horizon field. Then apply the acute half-angle map once more and test whether the field degree doubles. Use $t$ and $1/t$ as a pair to verify which root survives. A reducible first sextic contradicts the field argument and stops the test. A single square $1+t^2$ in the first field kills automatic doubling at the next step. The chord analogy supplies the map only.
