# Definition convergence and its limits

## A guide from first principles

These proofs and calculations ask what a short description of a mathematical object can tell us about the object itself. Dividing by the golden ratio can be undone using the same kind of numbers. Taking the square root of five as a divisor gives a genuine test at five. Recording a matrix by its size and determinant can hide how many inputs it sends to zero.

Think of keeping only the parity of a whole number. All even numbers have the same record. If a question has different answers for two even numbers, no rule that sees just the record can answer it correctly in both cases. A record that throws information away can still alternate between two values. To rule out a return, we need a score that never falls and that rises at least once.

The third example compares two lines with the plane they span. Both lines can look the same at the precision we choose. Counting what disappears on each line and then adding can count the same loss twice. That is how a negative gap can arise, even when the underlying sizes of the lattices balance.

## Terms used in the repository

| Term | Meaning here |
|---|---|
| Root isolation | [The root isolation note](../../../../definition/ROOT_ISOLATION.md) traces the two calls to `AdelicModel.nonempty` in `lsernau/abc-lean` at `6b1a33c`. These are `src/New/Zeta/CastelnuovoSeveri.lean:122` and `src/New/WittVanishing/DigitHeight/Scales.lean:82`. “Root” refers to the shared proof dependency. Polynomial root isolation finds intervals that each contain one zero. |
| Layer 3’s $\pi$ | This is the uniformizer in [the place lattice rules](../../../../definition/lean/Definition/PlaceLattices.lean). Each multiplication shrinks the base lattice $o$, and the normalized value of $\pi^s o$ is $-s$. Its role is to step through a scale at a prime. In real geometry the same symbol names the circle constant. |
| The golden ratio $\varphi$ | Its inverse belongs to the same ring. Hence $\varphi o=o$ in the example, while a uniformizer must shrink $o$ strictly. `rescale_slope_iff` in [PiBase](../../../../definition/lean/Definition/PiBase.lean) concerns positive rational rescaling of a slope comparison. |

## T1. Arithmetic at five and two finite groups

### The step at the prime above five

Work in $A=\mathbb Z[\varphi]$ with $\varphi=(1+\sqrt{5})/2$. The relation $\varphi^2=\varphi+1$ lets us represent $a+b\varphi$ by $(a,b)$. The norm is $a^2+ab-b^2$. Since $\varphi(\varphi-1)=1$ and its norm is $-1$, multiplication by $\varphi$ is onto $A$ and has valuation zero at every finite prime.

Put $\varpi=2\varphi-1=\sqrt{5}$. Then $\varpi^2=5$ and its norm is $-5$. The map $a+b\varphi\mapsto a+3b\bmod 5$ is onto $\mathbb F_5$ and respects addition and multiplication because $3^2=3+1\bmod 5$.

Multiplication by $\varpi$ sends $(c,d)$ to $(-c+2d,2c+d)$. Solving for $(c,d)$ gives $((-a+2b)/5,(2a+b)/5)$. Both coordinates are integral exactly when $a+3b=0\bmod 5$. The kernel is therefore $(\varpi)$, a proper prime ideal, and $A/(\varpi)\cong\mathbb F_5$.

The identity $(5)=(\varpi)^2$ gives one prime above five with ramification index two. In the local ring and its completion, $\varpi$ is a uniformizer, meaning a generator of the maximal ideal. Normalize $v_\varpi(\varpi)=1$. Then $v_\varpi(5)=2$ and $v_\varpi(\varphi)=0$. The Lean proof checks $5\notin(\varpi^3)$ explicitly.

The proofs also show that multiplying by $\varpi^n$ is injective and that $\varpi^{n+1}A\subsetneq\varpi^n A$ for every $n$. The element $\varpi^n$ witnesses strictness. Passing from depth $n$ to depth $n+2$ is multiplication by five.

### The quotient and the limit on characters

The binary icosahedral group $2I$ is represented by 120 unit quaternions. The certificate stores twice each quaternion in $A^4$, so a raw product of two stored values must equal twice the stored value of their group product. The table stores each result in seven bits. The label 119 is $1$ and label 0 is $-1$.

The two right generators have labels 1 and 6. The certificate checks the step for each generator and records a word for each of the 120 labels. Induction on those words gives associativity, agreement of the table with quaternion multiplication, and the action law on cosets. The table also gives closure, inverses, distinct coordinates and norm one.

A commutator is the product $aba^{-1}b^{-1}$. The Lean certificate gives every element of $2I$ as a single commutator. Thus $[2I,2I]=2I$, the property called perfection. Any map that sends every commutator to the value of the identity is constant. Every homomorphism to an abelian group has this property.

The 24 elements with rational coordinates form the Hurwitz unit subgroup $2T$. Taking the subgroup of commutators at each step gives $2T\supset Q_8\supset\{\pm1\}\supset\{1\}$, with orders $24,8,2,1$. This terminating series is solvability. The map with kernel $Q_8$ onto $\mathbb Z/3$ gives the abelianization of $2T$ and cannot extend to an abelian character of $2I$.

The action on the five left cosets of $2T$ has 60 distinct even permutations and kernel $\{\pm1\}$. Hence $2I/\{\pm1\}\cong A_5$. The stabilizer of the first coset is $2T$, whose image is the alternating group $A_4$ on the remaining four cosets. Perfection permits this nonabelian quotient and precludes a nontrivial abelian quotient.

The separate finite verifier computes that $-1$ is the sole element of order two in $2I$. A splitting would embed $A_5$, which already has 15 elements of order two. This rules out splitting the central extension.

### The separate rank calculation modulo two

For each quotient by sign, the verifier forms the indicator vectors of left cosets of subgroups of order three. An indicator has value one on a coset and zero elsewhere. The verifier computes their rank over $\mathbb F_2$ and compares their orthogonal complement with coordinates in an integral basis of the corresponding quaternion ring.

| Quotient | Subgroups of order three | Cosets | Indicator rank | Complement dimension | Integral coordinate rank | Raw doubled coordinate rank |
|---|---:|---:|---:|---:|---:|---:|
| $A_4$ | 4 | 16 | 8 | 4 | 4 | 1 |
| $A_5$ | 10 | 200 | 52 | 8 | 8 | 4 |

The integral coordinate rows descend through sign and are orthogonal to all indicator rows. The ranks give equality with the orthogonal complement in both examples. This is a finite calculation modulo two. The prime above five enters through the arithmetic of $A$ and the lattice refinement below.

## T2. When a record gives an arrow

### A summary can lose information

Let $q:X\to Y$ be a record of a state and $f:X\to A$ the quantity to recover. A fibre is the set of states with the same record. If $q(u)=q(v)$ and $f(u)\ne f(v)$, any decoder $d:Y\to A$ gives the same answer for both and therefore fails on at least one.

For integer-valued $f,d$, the triangle inequality gives $2\max(|d(q(u))-f(u)|,|d(q(v))-f(v)|)\ge |f(u)-f(v)|$. The bound also has the usual real or rational version. An integer decoder must round a fractional lower bound up.

For example, $f(x)=(x-2)(x-3)$ and $g(x)=(1-2x)(x-3)$ share the autocorrelation coefficients $[6,-35,62,-35,6]$. Their values at two are zero and three. Any estimate from those coefficients has worst-case absolute error at least $3/2$, or at least two if the estimate is an integer. The verifier computes the coefficients using exact arithmetic.

### A strict step rules out a return

Take a transition relation $R$ on $X$ and a score $\Phi(q(x))$ in a preorder, where comparisons are reflexive and transitive. Assume every step $x\to y$ gives $\Phi(q(x))\le\Phi(q(y))$. A finite walk preserves that comparison from start to finish. If one step has $\Phi(q(y))\not\le\Phi(q(x))$, returning to the starting record would give the forbidden reverse comparison.

When comparisons are also antisymmetric, every cycle stays at the same score throughout. This permits cycles at a fixed score. For a counterexample to an arrow from information loss alone, drop the second bit and flip the first. The record forgets one bit and still alternates in a two-cycle. The depth index in T3 gives a different walk with a strict rise from depth one to two.

A bijection of a finite state set that sends each fibre into a fibre induces a surjection on the records, hence a bijection there. If the map sends some fibre into several fibres, a record can have multiple successors. The finite verifier checks 504 cases with well-defined quotient actions and 1,440 without. Its separate walk test checks 1,044 monotone closed walks for constant score.

### Obstructions O1, O2 and O3

| Obstruction | What the example establishes |
|---|---|
| O1 | Cone addition $\dotplus$ fails cancellation and associativity. On the tripod, adding the unit point of branch zero to either of the other two unit points gives the apex. This blocks general subtraction while permitting separate reversible isometries. The repo proves both failures in `Witnesses.Tripod`. |
| O2 | The rank function `dim` satisfies a lattice balance identity. A countably additive probability measure or a physical interpretation would require further structure. The order proofs use a transition relation and a preorder. They have no assumptions about physical time, a Hamiltonian or a symplectic form. |
| O3 | Rotation equivariance constrains how the objects transform, and the exponential tail bound is an explicit inequality. A Gaussian distribution or exact Gaussian moments beyond the stated orthogonality and tail control would need a separate argument. |

The obstruction labels follow the repository’s [summary of the model’s limits](../../../../definition/PEELING_AND_FRONTIERS.md). The arrow is algebraic. It concerns a directed choice of steps with a monotone score.

## T3. Rank two over the 5-adic integers

### Two equal matrix summaries

In $L=\mathbb Z_5^2$, take $A=5I_2$ and $B=\begin{pmatrix}3&-4\\4&3\end{pmatrix}$. Each has Gram matrix $25I_2$ and determinant $25$. In fact $B=A(B/5)$ and $B/5$ is orthogonal over the rationals. The reductions modulo five have kernel sizes 25 and 5. Modulo 25, both kernels have size 25.

The Smith exponents, meaning the powers of five on a diagonal after invertible integral changes of basis, are $(1,1)$ and $(0,2)$. With depth $n$, the plane index is the base-five logarithm of the kernel size,
$I_n(t,W)=\min(e_1,n)+\min(e_2,n)$ for exponents $e_1,e_2$. The two depth sequences from zero are $(0,2,2,\ldots)$ and $(0,1,2,2,\ldots)$.

The Gram matrix and determinant therefore miss the depth-one kernel. A decoder using both summaries has worst-case error at least ten in kernel cardinality, or $1/2$ in index units. [CoreBridge](../../../../definition/explorations/lean/Explorations/CoreBridge.lean) models the truncated indices and proves separation and saturation. The new Lean module counts the finite kernels directly.

### The assigned comparison and the computed comparison

For presentations $P,Q,Z,V$ under the hypotheses of the core `presentation_gap` identity, put $J(P)=pP+\mathrm{index}(P)$, with $pP$ the pairing contribution. The corrected output degree minus the input degree is $J(Z)+J(V)-J(P)-J(Q)$. This relation uses the source, kernel, denominator and dimension conditions in [AdelicSlope](../../../../definition/lean/Definition/AdelicSlope.lean).

`AdelicAlignment.badLocalIndexModel` and `CoreBridge.adelicAlignment_negative_gap_in_core` assign the four indices $(1,1,0,0)$ to $P,Q,Z,V$ and give zero pairing terms in the example. They exhibit an assigned gap of $-2$ in the toy height model. The finite lattice example below uses the tuple $(2,2,0,2)$.

Let $W=\mathbb Q_5^2$ and put $B_n=5^nL$. For a subspace $S$, set $\mathrm{lat}(S,n)=(S\cap L)+B_n$. With $\mathrm{val}$ the negative base-five log of the lattice index in $L$, the truncated index is
$\mathrm{val}(\mathrm{lat}(tS,n))-\mathrm{val}(t\,\mathrm{lat}(S,n)+B_n)$. For a line with primitive generator $v$, the index is $\min(n,v_5(\gcd((tv)_1,(tv)_2)))$.

Take $S$ generated by $(-7,1)$ and $U$ by $(18,1)$. The determinant of the two generators is $-25$, so the lines are distinct, span $W$ and have intersection zero. Their reductions modulo 25 coincide. The matrix $B$ sends the generators to $(-25,-25)$ and $(50,75)$.

At depth two, each line has kernel cardinality 25 on its cyclic parameter, and the whole plane also has kernel cardinality 25. In length units this gives

$$
\Delta=I_2(B,0)+I_2(B,W)-I_2(B,S)-I_2(B,U)=0+2-2-2=-2.
$$

The four ray volumes themselves have gap zero, because a line has value $-2$ at depth two, the plane has value zero, and the zero subspace has value $-4$. Thus the index gap and the ray volume gap measure different things. In Smith coordinates for $B$, the coordinate lines give index gap zero, while the line generated by $(25,1)$ gives a second maximal-loss line.

If a pairing adds terms in the same length units, the computed gap becomes nonnegative exactly when the sum of pairing terms on the outputs exceeds the sum on the inputs by at least two. This is the conditional `correction_threshold` identity. Constructing a Rees pairing, the local correction built from the filtration across depths, is a separate step.

### Ramified depth and finite lattice tests

After extending scalars from $\mathbb Z_5$ to $\mathbb Z_5[\varpi]$, five becomes two steps deep. At matched depths $n$ and $2n$, both Smith exponents and lengths double, so $\Delta=-2$ becomes $-4$ with the same sign. The refined sequences for depths one through four are $(2,4,4,4)$ for $A$ and $(1,2,3,4)$ for $B$.

There is also a distinct calculation over $\mathbb Z_5$ in the basis $(1,\varphi)$ of the quadratic ring. The matrix $M=\begin{pmatrix}-1&2\\2&1\end{pmatrix}$ represents multiplication by $\varpi$. It has determinant $-5$ and Smith exponents $(0,1)$. This rank-two description over the base ring differs from scalar multiplication in the extended ring.

Modulo five, $M$ has kernel size five and kills the primitive generators $(2,1)$ and $(7,1)$, giving a line gap of $-1$. The products $BM$ and $MB$ have the same determinant valuation three. Their Smith exponents are $(0,3)$ and $(1,2)$ respectively, so the order of composition affects the profile.

The finite verifier represents lattices by Hermite normal form, which records an integral basis in triangular form. It checks the modular balance $\mathrm{val}(tA+B)+\mathrm{val}(A\cap t^{-1}B)=\mathrm{val}(A)+\mathrm{val}(B)$ in 25,947 cases over a box of 93 lattices and three maps. Of the 93, 45 are between $25L$ and $L$.

The same verifier checks 2,457 instances of the `IsRay` shift identity $(L\cap 5^{-k}\mathrm{lat}(S,k+n+l))+B_n=\mathrm{lat}(S,n)$. It also compares the ray lattice, kernel count and content formula for line indices. Across depths one through three and the seven tested matrices, the smallest sampled gap is $\min(e_1,n)-\min(e_2,n)$.

For the linear examples the shift checks have a direct explanation. A primitive generator extends to an integral basis of $L$. In that basis the ray is the direct sum of a fixed line and a second coordinate multiplied by $5^n$. Shifting down by $k$, intersecting with $L$, and adding $B_n$ restores that ray for any $k,n,l\ge0$.

The finite checks and the direct linear calculation give evidence about these lattice examples. A proof involving the full model still needs a Rees pairing with the required comparison in the same units, together with the other hypotheses of the slope inequality.

## Lean declaration index

[DefinitionPhiQuotient.lean](DefinitionPhiQuotient.lean) contains 77 theorem declarations. Its axiom union is `propext` and `Quot.sound`. The [Lean audit](DEFINITION_PHI_QUOTIENT_LEAN_AUDIT.txt) records the dependency list for each theorem. The [independent verifier](verify_definition_convergence.py) runs 95 checks using integer and exact fraction arithmetic.

### Theorems

| Declarations | What they prove |
|---|---|
| `phi_unit`, `phi_whole` | $\varphi$ is a norm $-1$ unit and its multiples fill the ring. |
| `ramified`, `valuation_five` | $\varpi^2=5$, its norm is $-5$, and five is outside the third power. |
| `ideal_kernel`, `strict_ideal`, `residue_onto` | The image ideal is the residue kernel. It omits one and $\varphi$, and every residue occurs. |
| `residue_add`, `residue_mul`, `residue_domain`, `prime_ideal` | The residue respects ring arithmetic, has no zero divisors and detects primality. |
| `ico_ext`, `zm`, `za`, `zs` | Coordinate equality determines a quaternion. Ring notation unfolds to the pair operations. |
| `zassoc`, `zadd_mul`, `zmul_add`, `zsub_mul`, `zmul_sub` | Multiplication in the pair ring is associative and distributes over sums and differences. |
| `raw_assoc`, `twice_left`, `twice_right`, `twice_inj` | Raw quaternion products associate. Doubling commutes with either input and is injective. |
| `readAll`, `group_checks`, `closed`, `identity_inv` | Extract a checked predicate at a label. The table has closure, identity and inverses. |
| `generator_assoc_checks`, `gen_assoc`, `word_checks`, `by_words`, `group_assoc` | Check associativity for the two generators and extend along a checked word for every label. |
| `check_sound`, `generator_products`, `gen_exact`, `raw_one`, `table_exact` | The coordinate comparison is sound. Products with the generators and the identity give exact products for the full table. |
| `unit_checks`, `norm_one`, `distinct` | The inverse is the conjugate. Each quaternion has norm one in undoubled coordinates, and the labels are distinct. |
| `commutator_checks`, `perfect`, `perfection_wall` | Verify the witnesses, obtain a single commutator for each element and force abelian characters to be trivial. |
| `hurwitz_subgroup`, `solvable`, `abelianization`, `no_character_extension` | Identify the rational subgroup, its derived series, its order-three character and the obstruction to extension. |
| `index_five`, `alternating_quotient`, `action_checks`, `action_hom` | Verify five cosets, even image of size 60, central kernel, the first stabilizer and the action law. |
| `fiber_obstruction`, `fiber_floor` | A shared record and different targets rule out exact recovery and bound the worst error. |
| `walk_mono`, `no_return`, `cycle_level`, `strict_index_no_cycle`, `lossy_cycle` | Compare walks, exclude a return after a strict step and exhibit a lossy observation that still cycles. |
| `gram_fiber`, `no_kernel_decoder`, `kernel_floor` | Equal summaries hide unequal depth-one counts and force error of at least ten for one of the matrices. |
| `presentation_gap`, `line_witness`, `line_gap`, `correction_threshold` | Evaluate the assigned tuple, exhibit the two lines, compute their gap and give the conditional pairing threshold. |
| `index_mono`, `depth_split`, `rot_no_return` | The depth index is monotone. The two profiles split and then merge, and the strict depth rise has no return. |
| `doubled_index`, `doubled_gap`, `refinement` | Matching ramified depths doubles lengths and gaps and gives the two refined profiles. |
| `ram_matrix`, `ram_drop` | Identify multiplication by $\varpi$, calculate its kernel and line gap, and show it fails to commute with the rotation matrix. |
| `layer_injective`, `filtration_strict`, `filtration_double` | Each power of $\varpi$ is injective, every step shrinks the ideal, and two steps multiply by five. |

### Data and definitions

| Declarations | Role in the proof |
|---|---|
| `ZPhi`, `ZPhi.add`, `ZPhi.sub`, `ZPhi.mul`, `Add`, `Sub`, `Mul` | Integer pairs, their three operations, and the corresponding anonymous notation instances. |
| `phi`, `one`, `varpi`, `norm`, `residue`, `multiple`, `layer` | Ring elements, norm, residue, divisibility and iterated multiplication by $\varpi$. |
| `Ico`, `qraw`, `twice`, `conj`, `sameZ`, `sameI` | Doubled quaternion coordinates, raw product, doubling, conjugation and equality tests. |
| `icoList`, `rows`, `inverses`, `ids`, `atOr`, `field7`, `mul`, `inv`, `ico` | The 120 labels, stored coordinates, packed tables and lookups with defaults. |
| `zDbl`, `matchesProduct`, `stepOK`, `evalWord`, `words` | Coordinate and generator checks and the words used by induction. |
| `unitId`, `signIds`, `comm`, `commCerts`, `pairFor` | Identity and signs, commutator operation and the checked witness pairs. |
| `idx2T`, `idxQ8`, `subgroup`, `derived`, `rationalPart`, `chi` | Subgroup lists, closure and commutator checks, rational coordinates and the order-three character. |
| `cosetReps`, `cosetCerts`, `five`, `rep`, `coset`, `factor`, `act`, `perm`, `inversions`, `evenPerm` | Representatives and factors, the action on five cosets, and the permutation parity test. |
| `magnitude`, `Walk` | Absolute value on integers and finite walks in a relation. |
| `Matrix`, `scalar5`, `rot`, `ram`, `applyM`, `det`, `summary` | The three integer matrices, their action, determinant and Gram summary. |
| `zeroMod`, `kerSize`, `gap`, `lineKer`, `S`, `U`, `indexAt` | Kernel counts, the two primitive generators, the four-term gap and the depth profile. |

## Law 5 convergence record

The three tests close the comparison in the [working notes](WEAVER_LPI359_DEFINITION_CONVERGENCE.md). T1 provides a common arithmetic setting at five and a finite group quotient, with a precise obstruction to extending the abelian character. T2 identifies the condition that makes a quotient walk irreversible. T3 computes a negative gap on actual line lattices and gives the necessary pairing threshold.

The strict-rise hypothesis in T2 narrows the working notes' claim about projecting reversible orbits. That projection can preserve a cycle, as the two-bit example shows. T3 settles the unpaired comparison on the exhibited lines. The sign of a corrected comparison still depends on a constructed Rees pairing.

The supplied pure-`Init` build used Lean 4.36.0 and treated warnings as errors. Its fresh kernel replay exited zero in 48.2 seconds. The three isolated verifier runs reproduce the [certificate](DEFINITION_CONVERGENCE_CERT.json) byte for byte, with 95 checks and empty standard error.
