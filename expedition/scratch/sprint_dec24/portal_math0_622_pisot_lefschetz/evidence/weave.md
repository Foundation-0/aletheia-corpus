## Law 5. Exact transfers and obstructions

The comparisons below are mathematical derivations from local sources. They do not import earlier Lean modules. Source paths in this section start at `scratch/sprint_dec24/` under the expedition root unless specified otherwise.

### Stage A. Remove the labels

Keep three distinct inputs.

1. An integral linear map $M$ and the homomorphism $M^n-I$ on a free module give a content, a cokernel order and a cokernel exponent.
2. For $A,B\in\mathbb Z[z]$ with $A(0)=B(0)=1$, the quotient $Z=A/B$ gives a signed sequence by $zZ'/Z=\sum_{n\ge1} E(n)z^n$.
3. A surjection $\pi:S\to C$ of finite sets intertwines permutations $U,V$. Its fibres need not have equal sizes. The difference between two permutation traces can have either sign.

The links between these inputs require proofs. In #622 the first two meet through Theorems 1 and 2. For a unit and a fixed modulus, the third uses the periodic states, all residue classes and Theorem 4.1. To identify its trace difference with the second input at age $n$, Theorem 4.3 supplies the sufficient condition $q\in(\beta^n-1)R$.

### Stage B. Recover the operators

#### EIM-1. Content, exponent and a change of generator

Sources are `cartography/crystals/coordinator_crystal.md` at the expedition root, lines 2-6, `retro_eim1/clock.part.md` lines 3-12 and 75-99, and `retro_eim1/queue.part.md` lines 13-23 and 39. The archived Stage 1B oracle output has SHA-256 prefix `61ac08089101`, matching its receipt.

**PASS for Q2.** For $M=\left(\begin{smallmatrix}0&1\\1&m\end{smallmatrix}\right)$, $m\ge1$, let $U_0=0,U_1=1,U_{n+2}=mU_{n+1}+U_n$. Multiplication gives
$$
 M^n-I=\begin{pmatrix} U_{n-1}-1&U_n\\ U_n&U_{n+1}-1\end{pmatrix},\qquad n\ge1.
$$
Its first Smith factor is $g_n=\gcd(U_n,|U_{n-1}-1|)$. At $n=1$ the signed entry is $-1$. A reduced rational class $p/q$ returns precisely when $q\mid g_n$, by the first column. The Q2 conjugate argument supplies the separate assertion that this rational representative itself returns, giving spacing $1/g_n$. The least saturated modulus is the **last** Smith factor $e_n=|\det(M^n-I)|/g_n$, since an integer annihilates the cokernel precisely when it is divisible by the exponent. For $m=1,n=24$, the entries are $28656,46368,46368,75024$, hence $g_n=144, e_n=720$ and the order is $103680$. The Smith count at $q=144$ is $144^2$, strictly below the full count.

**TIGHTENING for Q1.** The Tribonacci threshold for return to a letter boundary satisfies
$$
 96159173517946807642/10^{20}<\gamma_3<
 96159173517946807643/10^{20}<26/27 .
$$
The first failing denominator is 27. The recorded $x=26/27$ has modular order 117 and $T^{117}x-x=\beta^2-\beta-2\in R\setminus\{0\}$. An independent replay used the update $(a,b,c)\mapsto(c-qd,a+c,b+c)$ on numerator coordinates, with $d=[c+(a+c)\beta+(b+c)\beta^2\ge q]$. Bisection of $X^3-X^2-X-1$ on $[1,2]$ for 640 steps and rational interval bounds resolved every comparison. From $(26,0,0)$ the vector at 117 is $(-28,-27,27)$ and the first repeated vector occurs at age 125, matching age 8. Each smaller reduced denominator returned to its initial vector. The letter boundary and the bound on $\gamma_3$ use the archived argument. This exhibits loss of information under projection for a particular initial point. A transient point contributes nothing to $m_c$. Conversely #622 already finds $\Delta(2)=2$ when every reduced rational of denominator 2 passes the Q1 test.

**PASS for the matrix identity, obstruction for transferring exactness.** At capacity 2 the queue growth matrix is $I+2M=M^2$ for $m=2$, giving $R_2=\log_2(3+2\sqrt2)$. Set $b=1+\sqrt2$ and $u=b^2$. The generator $u$ solves $u^2-6u+1=0$ and $\mathbb Z[u]$ has index 2 in $\mathbb Z[b]$ since $u=1+2b$. Since $u^n=b^{2n}$, the traces of the powers and the absolute norms after subtracting 1 agree, yet #622 gives $a_n(u)=a_{2n}(b)+1$. Changing the greedy generator changes the boundary contribution.

#### definition#75 and definition#76. A signed walk and a recurrence

See `lpi476_stepanov_shtuka_skolem_motives/StepanovShtukaSkolemMotivesBridge.lean`, lines 19-27, 209-224, 494-545, 704-741 and 1043-1064, and `buckmaster_nye_strike5_carbon_unification/DilationDefectCoercivityUnification.lean`, lines 288-317 and 918-946.

**PASS for the closed walk.** For a state fixed by the $n$th iterate let $v_i$ be the coefficient vector of $qT^i x$, so $v_{i+1}=Mv_i-qd_{i+1}e_0$. Each coordinate $c_i$ of $v_i-v_0$ has $c_0=c_n=0$. The operator in `legDegreeSum_telescope` gives
$$
 (M-I)\sum_{i=0}^{n-1}v_i=q\left(\sum_{i=1}^{n}d_i\right)e_0 .
$$
Each scalar difference admits a `JetGrid` realization. Translate the finite list of $c_i$ by one common constant so that its entries $h_i$ are nonnegative. Choose a depth larger than their maximum. At each leg take $d(a,b)=[a\le h_i][b\le h_{i+1}]$. The rectangle inequality follows from multiplying the two nonnegative differences of indicators. The two degrees are $h_i,h_{i+1}$ and the shift is their difference. Thus `DegreeWalk.cancellation` applies whenever a positive shift occurs. A nonzero return error such as Tribonacci $E(1)=-1$ cannot itself be the sum of these closed differences. A quadratic trapping claim from #76 would also require a supplied nonlinear estimate and discriminant bound. Neither follows from this identity.

**PASS for recurrence transfer, PARTIAL for zero search.** With $H=AB$ the identity $H\sum E(n)z^n=z(A'B-AB')$ supplies an integral companion recurrence for coefficients beyond $\deg H$. For Tribonacci the characteristic polynomial
$$
 (X^3-1)(X^3+X^2+X-1)=X^6+X^5+X^4-2X^3-X^2-X+1
$$
gives the `LinearRecurrence` initial vector `[-1,-1,2,-5,-1,8]` and oldest-first coefficients `[-1,1,1,2,-1,-1]` for $j\mapsto E(j+1)$. Its next value is $-15$. On a nonempty list of signed exponential terms, `primitive_subsum_of_zero` extracts a minimal cancellation at a given zero. Neither the recurrence nor a finite window supplies the effective cutoff required by `skolem_decidable_of_effective_bound` or all residue certificates for `periodic_tail`. The variable here is age. The modulus sequence $\Delta(q)$ has a different index.

#### math0#624. A finite test for vanishing at every age

See `wave3_stepanov_over_weil_astra/StepanovOverWeilEngine.lean`, `RatPoly.forceConst` at line 491, `Linear.spectralUnion` and `Linear.coerciveTrap` at lines 820 and 882, and `RatPoly.Jets.ceiling`, `coupledCriterion` and `separation` at lines 1115, 1190 and 1212.

**PASS.** Once Theorem 2 has furnished the exact $A,B$, put $D=\max(\deg A,\deg B)$. Then
$$
 E\equiv0\quad\Longleftrightarrow\quad E(1)=\cdots=E(D)=0 .
$$
Indeed, if $A-B$ first differs from zero at degree $k$, the logarithmic derivative gives $E(k)=k(A_k-B_k)\ne0$ in characteristic zero. Thus the proposed zeros force $A-B$ to vanish to multiplicity $D+1$ at 0. Apply `ceiling` to the singleton site 0. No nonzero polynomial of degree at most $D$ satisfies those conditions. This bound is sharp for general normalized quotients, as $A=1+z^D,B=1,D\ge1$ shows. The plastic example has $A=1-z^5,B=1+z^4-z^5$, so the first discrepancy is $-4$ at age 4. After coprime reduction one can also apply `forceConst` in both directions to the vanishing Wronskian.

**Obstruction.** The multiplicity test couples all coefficients of one polynomial. The diagonal spectral test needs a common positive lower bound on local eigenvalues in its ordered field. Signed differences of complex power sums need not satisfy such a bound. The nonnegative comparison that actually transfers is on the finite fibres below.

#### math0#619, definition#73 and math0#624. Exactly what the quotient forgets

See `vibe_swarm_ultra_headliner_ns_motives_bridge/MotivicCoercivityRealizationBridge.lean` lines 13-77, `p1_p2_p4_master_engine_neon_swarm/P124MasterEngine.lean` lines 247-360 and #624 lines 850-893.

**PASS for the quotient, obstruction for recovery.** On $S=\mathrm{Per}_q$ take $\mathrm{obs}_j(x)=\pi(T^jx)$ for all $j\ge0$. Agreement is exactly equality of initial classes, since $\pi T=M\pi$ and $j=0$ is observed. The family is closed under the successor shift, so `transition_descent` applies. By `factor_iff` the identity on $S$ factors through this observation if and only if every fibre is a singleton. For $\beta^3=3\beta^2-1$ at $q=1$, both $0$ and $y=(\beta-1)^{-1}=\beta^2-2\beta-2$ are fixed. Indeed $\beta>2$, $0<y<1$ and $\beta y=1+y$. All observations agree while the first digits differ. This instantiates `comparison_defect` even for a single-digit readout.

**PASS for the finite coercivity estimate.** For each class let $h_c$ indicate whether $V^n c=c$ and $f_c$ count the states in that fibre fixed by $U^n$. A singleton fibre has $f_c=h_c$. Otherwise $0\le f_c\le m_c$ and $f_c=0$ if $h_c=0$. Thus
$$
 |F_q(n)-K(q,n)|\le\sum_c|f_c-h_c|\le\sum_c(m_c-1)=P_\beta(q)-q^d .
$$
These are the rows of `Linear.sumFloor` and `defectBudget` with mass $|f_c-h_c|$, defect $m_c-1$, constant 1, degree $P_\beta(q)$ and yield $q^d$. When $P_\beta(q)\le q^d$, any positive total mass contradicts `coerciveTrap`. For #73, inside one fibre take distance $[x\ne y]$, observation $m_c-1$, budget $\Delta(q)$ and $(\omega,\gamma,\varepsilon)=(1,1,0)$ at every scale. P1 detects every distinct pair, P2 holds because such a pair forces $m_c\ge2$, and P4's upper estimate follows by summing nonnegative surpluses. The strict budget $\Delta(q)<1$ gives `finite_scale_quantum_collapse` with quantum 1. Replacing that budget by a single $|F-K|$ can fail. The plastic counterexample in this audit at $q=23$ has zero trace difference at age 11 while a nontrivial fibre exists.

**A stronger identity at fixed modulus.** Linearize $\pi$ by $e_x\mapsto e_{\pi x}$ over $\mathbb Q$. Its kernel $W$ is the direct sum of the zero-sum subspaces of the fibres. It is $U$-invariant and has dimension $\Delta(q)$. Trace additivity on this exact sequence gives
$$
 F_q(n)-K(q,n)=\operatorname{tr}(U^n|_W),\qquad
 \Delta(q)=\max_{n\ge1}|F_q(n)-K(q,n)|.
$$
Take $L$ equal to the order of the finite permutation $U$. Surjectivity implies $V^L=I$, so $F_q(L)=P_\beta(q)$ and $K(q,L)=q^d$. Attainment of the bound directly proves the equivalence of conditions 2 and 3 of Theorem 5 at each $q$ without using the quadratic input. In fact $U|_W$ has finite order and is diagonalizable over $\mathbb C$ with eigenvalues on the unit circle. For $\Delta(q)>0$, the absolute trace equals the dimension exactly when $U^n|_W=I$ or $-I$. On each nonsingleton fibre the vectors $e_x-e_y$ show exactly what this means. The positive case fixes every such state. The negative case fixes each such class and swaps the two elements of each such fibre. A triple cannot satisfy that requirement for every pair. At saturation this is a criterion for $\Delta(q)=|E(n)|$. Taking the permutation order for a fixed $q$ need not give a saturated pair.

#### Herbert, Zenodo 25838980 and math0#623. What survives the determinant comparison

See `herbert_bsd_zenodo_25838980/HerbertBSDBenchmarkE5.lean` lines 807-832, 2386-2447 and 2456-2503, with its `CONVERGENCE_WHYPEEL_RECEIPT.md` lines 32-34.

**PASS for local algebra.** In `Herbert.Spectral.trace_roots` set the two variables to the quadratic conjugates. Its trace recurrence has parameters $(a,p)=(m,N)$, initial values $2,m$ and update $t_{n+2}=m t_{n+1}-N t_n$. The symbol $p$ here is a ring element. This permits $N=-1$. The identity `even_factor` sends the trace and determinant parameters to $(m^2-2N,N^2)$ for the squared operator, recovering $(6,1)$ above. For any finite matrix $X$ the formal identity $-\log\det(I-zX)=\sum_{n\ge1}\operatorname{tr}(X^n)z^n/n$ applies block by block. A quotient of such determinants accounts for signed trace differences.

**Obstruction at the infinite direct sum.** For the specified normal good-prime blocks with Frobenius eigenvalues of modulus $\sqrt p$ scaled by $p^{-s}$, the Schatten sum is $2\sum_p p^{-r(\operatorname{Re}s-1/2)}$. At $s=1$ it diverges for $r=1,2$ and converges for $r=3$. The operator norm is at most $1/\sqrt2$. Hence there is no fixed vector, an ordinary trace-class determinant is unavailable and the third regularized determinant is nonzero. In the cited Lean file `schatten_iff`, `no_fixed_vector` and `det_three_nonzero` take the analytic inputs from `PrimeBlocks`. The elimination in `fredholmCriterion` also assumes its trace-class factorization. A finite formal logarithm provides none of these analytic inputs. This obstruction applies to the specified blocks. BSD and globally coupled operators remain outside its scope.
