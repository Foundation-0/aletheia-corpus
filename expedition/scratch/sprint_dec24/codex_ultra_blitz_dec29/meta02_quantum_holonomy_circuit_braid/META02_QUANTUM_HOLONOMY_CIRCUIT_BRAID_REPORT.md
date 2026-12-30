# When syndrome extraction preserves quantum distance

## Results and scope

A connected cyclic product **`[[1638,16,13]]` has circuit distance 13 in each sector, five CNOT layers and graph thickness exactly two**. Both its row weight and combined data degree are five. A smaller **`[[672,12,12]]`** meets the four requested cutoffs in six layers. They use the same direct circuit model as the Gross control. The space cost is substantial. Gross has 144 data qubits, and thickness two is a tie by construction. None of these examples establishes strict improvement on every metric or a lower measured failure rate.

Three calculations distinguish the different reasons a schedule can fail.

* **Ideal transfer** is a parity test on time-ordered two-edge paths, resolved by group displacement. The selected schedules pass.
* **Distance** is a test on products of fault signatures with a cost for each occupied physical location. In both selected schedules with boundary obstructions, *every check end in both sectors* admits an undetected one-hook completion on at least one supplied logical support. This is a stronger diagnostic for those schedules than finding one bad end.
* **Reliability** is a property of the noise model and decoder. The 106-fold block comparison uses a single failed trial in the denominator. At the same physical error probability the mean number of locations producing genuine hooks falls from 1.152 to 0.704 per shot. No identity converts these two means or the distance gap into a factor of 106.

The [exact replay](verify_meta02_exact.py) covers the selected memory circuits, three unrestricted scheduling refutations, five explicit product instances, reversible parity sharing and [172 cost calculations](costs.csv). The [alignment calculation](alignment.py) gives explicit boundary witnesses. [Kernel proofs](QuantumHolonomyCircuitLaw.lean) separate the general algebra from these finite calculations. No priority claim is made for hypergraph products, the schedules as general methods, or the underlying codes and synthesis benchmarks.

## 1. Reading the memory comparison

### What was measured

Each cycle starts on a clean codespace state, prepares every check ancilla, performs $D$ CNOT matchings and measures the ancillas. Unused wires idle even at the two boundaries. An ideal closing syndrome is available. A bad preparation or readout flips its basis value. A bad idle or CNOT has a uniform nonidentity Pauli on its one or two wires. A CNOT costs one fault even when both wires are affected. The block fails when correction leaves a logical error in either sector. The matched experiment uses layered normalized min-sum belief propagation with up to 12 passes and order-zero ordered-statistics fallback. Its priors approximate different detector columns as independent.

The denominator in every cell is 131,072. These are the supplied sample counts. The independent calculation checks the grid and count identities, propagates the supplied audit faults through the circuit and tests the recorded corrections. It does not rerun the full random experiment or fit a new decoder.

| Memory | Failures at 0.001 | 0.002 | 0.003 | 0.005 | X, Z, both at 0.005 | Equivalent ppm at 0.005 |
|---|---:|---:|---:|---:|---:|---:|
| Gross `[[144,12,12]]` | 1 | 1 | 5 | 106 | 52, 54, 0 | 67.42 |
| `[[132,2,14]]` | 0 | 0 | 0 | 1 | 1, 0, 0 | 3.815 |
| `[[144,18,10]]` | 0 | 7 | 31 | 351 | 181, 176, 6 | 149.0 |
| `[[160,32,10]]` | 1 | 17 | 151 | 1,797 | 898, 954, 55 | 431.3 |
| `[[150,30,11]]` | 1 | 19 | 161 | 2,678 | 1,427, 1,376, 125 | 687.9 |

**Why 106 and 17.7?** Equal denominators give the block ratio $106/1$. For block fraction $f$ the equivalent independent-qubit rate is $g_k(f)=1-(1-f)^{1/k}$. Integer power comparisons bracket $g_{12}(106/131072)/g_2(1/131072)$ strictly between 17.67 and 17.68. Logical correlations can make actual marginals different. Dividing the counts by $k$ instead gives a first-order approximation of $53/3$. The supplied pointwise Wilson 95% block intervals in ppm are [668.8, 977.9] and [1.347, 43.22]. The small count makes the ratio uncertain. The cells at 0.001 do not resolve a ranking.

**Why might a block fail less often?** The 132 block encodes one sixth as many qubits. There are also fewer opportunities to insert faults. With $V$ physical wires and $E$ CNOTs, the location count is $V(D+2)-E$. Each CNOT consumes two wire slots at one location. A depth reduction can reduce idles even when gates are removed.

| Memory | Prep + read | Idles | CNOTs | Locations | Mean faults at $1/200$ | Mean genuine hooks |
|---|---:|---:|---:|---:|---:|---:|
| Gross | 288 | 576 | 864 | 1,728 | 8.64 | $144/125$ |
| 132,2,14 | 264 | 264 | 660 | 1,188 | 5.94 | $88/125$ |
| 144,18,10 | 256 | 384 | 768 | 1,408 | 7.04 | $128/125$ |
| 160,32,10 | 256 | 544 | 896 | 1,696 | 8.48 | $512/375$ |

A **genuine hook** here is a single fault whose data action in some sector cannot be represented by zero or one site modulo stabilizers. The projection test in §4 verifies that the closing syndrome determines the elementary data class. The [event census](alignment.txt) tests membership in the zero and singleton classes directly. For these four orders each row of weight $w$ has two gates where 4 of 15 outcomes give a genuine hook and $w-4$ gates where 8 do. Each internal cut after gates $2,\ldots,w-2$ can arise on either neighboring gate according to the data component of the Pauli. No idle contributes here. The expectation is $8p(w-3)/15$ per row. The ratio of expected hook counts is $18/11$, and the ratio of total exposures is $16/11$. These are counts of elementary opportunities before cancellations.

**Why does timing matter after counting hooks?** At 132 the data distance is 14. Keeping only the final syndrome lowers the minimum to 10. Enforcing the measured readouts brings it back to 12 in both sectors. Gross goes from 12 to 9 and 8, then to 10 in both. An ideal minimum-location decoder can guarantee correction through five faults at distance 12 versus four at 10. Two indistinguishable errors of those respective sizes would multiply to a forbidden undetected logical. The measured decoder need not attain that guarantee. Indeed the 132 circuit used fallback more frequently at 0.005, with 5,331 and 4,980 fallback calls versus 2,013 and 1,971. Its one recorded block failure, shot 4,656 with 14 faulty locations, failed in X. Fewer fallback calls cannot explain the win.

All of block size, rate, detector geometry, malignant-set multiplicities and the decoder input distributions change together. The data support plausible mechanisms and a matched single-cycle observation. They do not identify separate causal percentages, a threshold, a repeated-cycle advantage, or an asymptotic error exponent.

## 2. The algebra of extraction and of faults

### Check polynomials and ordered commutators

Represent each group-ring entry by its binary translation matrix. With $T_g$ denoting the row shift from $u$ to $ug$, transpose uses the inverse shift. Write $*$ for transpose including inversion. In the scalar two-block convention
$$
 H_X=[A\mid B],\qquad H_Z=[B^*\mid A^*],\qquad
 H_XH_Z^T=AB+BA.
$$
All products in this equation are expanded operators. In a nonabelian group the two actions may instead be taken on opposite sides, which makes them commute. If both use the same side, commutation has to be checked. For matrix lifts the correct general identity is $H_XH_Z^*=0$ over the ring before binary expansion, with compatible left or right conventions.

This distinction matters here. Gross uses $C_{12}\times C_6$, $A=x^3+y+y^2$, $B=y^3+x+x^2$. The 132 code uses a **matrix** over $C_{22}$,
$$
 A=\begin{pmatrix}1&1&1\\1+x^4&0&x^2\\0&1+x^8&x^{12}\end{pmatrix},
 \quad B=1+x,\quad H_X=[A\mid B^*I_3],\quad H_Z=[BI_3\mid A^*].
$$
The 144 code with $k=18$ uses two $8\times18$ arrays of monomials or zeros over $C_8$. Its 128 checks on 144 data sites already rule out treating the supplied matrices as a scalar two-block pair with one X and one Z row per group element. The full arrays can be read from [the expanded record](evidence/144-18-10.json) by taking every eighth row starting at zero and writing column $8c+s$ as $x^s$ in block $c$. This also specifies the exact row order used by the proof.

Let $X_t,Z_t$ be incidence matrices restricted to tick $t$, with unchanged dimensions. Require a matching on the *combined* graph at each tick and one use of each edge. In the X propagation matrix a CNOT is $I+E_{target,control}$. On the path $i\to q\to j$ the group commutator of the two transvections is $I+E_{ji}$. There is no longer propagation path in this direct circuit. Hence the exact ideal transfer obstruction is
$$
 K_\pi=\sum_{t<u} X_t Z_u^T.
$$
The X-ancilla to Z-ancilla block is $K_\pi^T$. Reversing the inequality gives the complementary parity, equal under CSS orthogonality. Given CSS orthogonality and matching, extraction is correct exactly when $K_\pi=0$.

For a pulled-back voltage schedule each coefficient at displacement $g$ counts paths with $v(e)v(f)^{-1}=g$, restricted to $\pi(e)<\pi(f)$ for the ordered test. Both unrestricted and ordered coefficients must vanish modulo two. This is the ideal-transfer criterion in [QldpcHolonomy, PR 448](https://github.com/Foundation-0/math0/pull/448), inspected from its local package and shipping receipt at head `72bb3512b02ad3293e3c0fbddc6e0d8d24cdd06b`. For scalar abelian blocks the ordered coefficient matrix is
$$
 \sum_{i,j} \big([\alpha_i<\gamma_j]+[\beta_j<\delta_i]\big)T_{a_i b_j}.
$$
Here $\alpha,\beta$ schedule the X terms of $A,B$, and $\gamma,\delta$ the Z terms of $B^*,A^*$. Equal products are collected over the binary field. The expanded test applies unchanged when translations are broken. Paths with a different displacement cannot repair an odd coefficient.

### A cut changes what the commutator measures

Fix X errors. Put $H=H_Z$, $S=\operatorname{row}H_X$ and choose a linear map $P$ with kernel $S$, for example echelon reduction. Swap X and Z throughout for the other sector. Write $e$ for final data and $m$ for the noisy opposite readout. The detector $(m,m+He)$ is equivalent to $(m,He)$. A data fault on $q$ just after tick $t$ contributes
$$
 (e,m)=(e_q,M_q(t)),\qquad M_q(t)=\sum_{u>t}Z_u[:,q].
$$
For a propagating ancilla error after tick $c$ on row $i$,
$$
 e=\sum_{t>c}X_t[i,:]^T,\qquad m=\left(\sum_{c<t<u}X_t Z_u^T\right)[i,:]^T .
$$
A joint fault can add the current site and its readout column. The opposite ancilla component can instead give a readout flip. The same cut formulas follow by conjugating each fault through the remaining transvections. Thus the hook response consists of a **suffix and a truncated ordered path sum**. Replacing the suffix by the complementary prefix adds a stabilizer and a row of $K_\pi$, which changes neither the class nor the readout in a valid circuit. The full commutator can vanish with many nonzero cut responses.

### Necessary and sufficient distance and wiring test

For each physical location $\ell$ form the alphabet of its allowed Pauli responses $c_{\ell a}=(m,He,Pe)$. The last coordinates are equivalently Pauli commutation bits against a spanning set of $S^\perp$. A failed word has zero detector bits and at least one anticommuting test. In the group algebra of this binary signature space **with nonnegative integer coefficients** form
$$
 \mathcal F_\pi(z)=\prod_{\ell}\left([0]+z\sum_{a\ne I}[c_{\ell a}]\right),
 \qquad [u][v]=[u\oplus v].
$$
Using binary coefficients for the multiplicities would lose even numbers of witnesses. One factor per location enforces compatibility. For a fixed data distance $d$, both sectors have distance at least $d$ **if and only if**
$$
 [z^r(0,0,L)]\mathcal F_\pi=0\qquad(0\le r<d,\ L\ne0)
$$
in each sector. Final data idles realize a minimum data logical at cost $d$ in a minimizing sector, giving equality for the block. Apply the test with the respective sector data distances for preservation of both. Projecting any mixed Pauli failure to a failing CSS component gives a legal pure failure of no greater cost. The converse inclusion holds as well.

Equivalently split the physical locations into any two disjoint banks. For any words of total cost below $d$ in the two banks, equal detector coordinates must imply equal class coordinates. This follows by multiplying the two words. The converse splits any failing choice across the banks. This is an exact algebraic test, generally exponential. Checking only minimum data supports, only one hook, only $K_\pi$, or only a spectral gap would omit terms of the product.

To require exact thickness two as well, demand a partition into two edge sets with spherical rotation systems and exclude a spherical rotation of the full graph. Concretely reverse each directed edge and then rotate at its endpoint. Count the cycles of that permutation as faces, giving one face to an isolated vertex. On **each** component require $V-E+F=2$. The rotations construct oriented surfaces by gluing disks, and planar embeddings give such rotations, so this is an equivalence. In the examples $E>2V-4$ excludes one plane by the simple bipartite bound. In general this inequality is only sufficient for the exclusion. Together with the required tick budget, matching and transfer identities and the coefficient test, these conditions are necessary and sufficient in this model. The edge partition is independent of time. No common straight-line layout, coupling radius, via budget or routing noise follows.

## 3. Boundary obstruction, from one pair to all schedules

### Exact condition for one hook and the remaining singletons

Take a logical support $F$ of weight $d$ of the row's type. Let $a,b$ be the outer and next inner sites of a saturated check, both in $F$. A fault after gate two represents the first two sites modulo that check. For the last pair, a fault after gate $w-2$ gives the pair directly. Complete the support with one fault on each remaining site. This costs at most $d-1$. For the prefix, start the other faults at the initial boundary. For the suffix, put them at the end. The final syndrome already vanishes. Only $b$ can disagree with this boundary convention, because no opposite gate is farther out than $a$ and at most one is farther out than $b$. Write $J$ for this empty or singleton discrepancy.

For $q\in F\setminus\{a,b\}$ order its opposite interactions from the relevant boundary inward. Let $C_q$ consist of zero and the XORs of all initial segments of that list of check unit vectors. The necessary and sufficient condition for a detector-free completion **within this timing model** is
$$
 \mathbf 1_J \in \bigoplus_{q\in F\setminus\{a,b\}} C_q.
$$
This is a sum of sets with one choice per site. Replacing a set by its linear span would permit unattainable timings. Passing an interaction changes exactly its readout. Each segment can be implemented by a fault immediately after the last crossed gate for a prefix, or immediately before it for a suffix. A preceding idle or post-gate Pauli implements the latter. Coincident faults multiply at cost at most one. This proves both directions for the specified hook and residual sites. A negative result leaves other hook combinations open.

The [timing program](alignment.py) starts at the discrepancy, XORs every allowed prefix in turn, retains the minimum number of relocated singletons per residual word and drops a word only if a set bit has no remaining incident site. It builds and propagates a physical witness for **every** successful incidence. An incidence here is a triple of row, end and listed logical. The two sectors give the same histogram within each code. The log labels a negative result as impossible only for that fixed pair, support and timing model.

| Selected code, per sector | Ends with a listed pair | Ends with a completion | Incidences | Feasible | Infeasible in this model | Zero moves | One move | Most moves needed |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 144,18,10 | 128/128 | 128 | 976 | 736 | 240 | 328 | 224 | 8 |
| 132,2,14 | 132/132 | 132 | 2,772 | 1,870 | 902 | 0 | 440 | 12 |

The $2(736+1870)=5{,}212$ successful constructions count incidences, without deduplicating fault sets. Examples use zero-based data and concatenated X then Z check indices, with CNOT ticks starting at one.

* For 144, X row 0 starts with 64, 48. The listed logical is $\{2,3,27,36,48,58,59,64,99,122\}$. Apply X at the initial idles of its other eight sites and X on ancilla 144 just after its tick-two gate to 48. No readout repair is needed.
* For 132, X row 22 ends with 88, 46. On $\{5,6,7,8,45,46,53,54,55,56,66,74,88,110\}$ the discrepancy is check 70. Apply X to ancilla 154 after tick three and X on data 5 after its tick-three gate with 159. Put the other eleven singletons at final idles. This changes just the needed readout.
* On the other end of that same row, $\{4,5,44,45,52,53,62,63,75,83,93,105,109,119\}$ contains 4, 109. All twelve remaining sites must move for this completion. See the entry headed `verified 12 22 start` in [the witness log](alignment.txt).

### Unrestricted exclusions

An observation for a selected order would leave a scheduling loophole. The following refutations close it for the stated widths. Every logical in the two supplied lists is checked for weight, zero opposite syndrome, and nonmembership in the own stabilizer span. Completeness is unnecessary.

1. Give every incidence one Boolean variable per possible tick. Enforce exactly one tick, matching at every vertex, and occupancy at every saturated wire. Shared X/Z pairs have either zero or two sites. Force the same comparison order on both sites of each pair.
2. To retain distance, a listed dangerous end must be blocked by an opposite row $j$ at $b$ in the outer tick. Otherwise $J$ is empty. Every eligible partner $q\in F\cap j$ must see another opposite row farther out than $j$, or moving $q$ alone cancels $J$. If $q$ is on the next inner tick of $j$, that other row has to use the outer tick. A dangerous end $(b,q)$ in $j$ would then require an incompatible check type on the same wire and tick.
3. For the five-tick case also forbid whenever one site can cross $\{j\}\cup R$ first and distinct other sites can each cross just one $r\in R$ first. All choices must belong to the same $F$. These are sufficient ways to satisfy the set equation, so avoiding each is necessary for preservation. This small subset of the timing test already yields contradictions.

| Code | Width excluded or constrained | Supports per sector | Variables | Base clauses | Checked derivation | Conclusion |
|---|---:|---:|---:|---:|---:|---|
| 144,18,10 | 6 | 560 | 6,288 | 184,624 | 15,992 unit-propagation lemmas | $\min d_{\rm circ}\le9$ |
| 132,2,14 | 5 | 1,144 | 4,620 | 183,920 | 784 unit-propagation lemmas | $\min d_{\rm circ}\le13$ |
| 113,10,9 | 6 | — | 3,946 | 45,219 | 332,714 chains and 20,316,774 resolutions | no valid six-tick schedule |

The checker regenerates the formulas without imposing translation symmetry. For the first two it negates each proposed consequence and follows unit hints to a conflict. For the third it uses the reversal symmetry of the six ticks to put the first incidence in the first three, then checks one complementary pivot per resolution. All three end in the empty clause. The third is a **depth obstruction**. Only the first two exclude distance preservation at an attainable depth. The bounds apply to one ancilla per supplied row and one CNOT per incidence. The best block distances over all such minimum-depth orders remain in $[8,9]$ and $[12,13]$. The derivations do not settle extra ticks, alternative generators or flags.

## 4. Independent replay of the supplied point set

Every row below has equal input X and Z distances. Projected minima retain only the final data syndrome. The last column gives the proven thickness or its remaining interval.

| $n,k,d$ | CNOT depth | Projected X, Z | Circuit X, Z | Planes |
|---|---:|---:|---:|---:|
| 63,13,8 | 8 | 5,3 | 5,4 | [2,3] |
| 78,2,10 | 5 | 8,8 | 8,8 | 2 |
| 79,17,7 | 7 | 4,4 | 5,5 | 2 |
| 90,2,11 | 5 | 7,7 | 9,9 | 2 |
| 113,10,9 | 7 | 5,5 | 6,6 | 2 |
| 118,10,11 | 7 | 7,7 | 8,8 | [2,3] |
| 120,2,13 | 5 | 10,10 | 11,11 | 2 |
| 122,6,9 | 5 | 7,7 | 8,7 | 2 |
| 128,32,8 | 7 | 6,6 | 6,6 | 2 |
| 132,2,14 | 5 | 10,10 | 12,12 | 2 |
| 136,14,11 | 7 | 7,7 | 8,8 | [2,3] |
| 140,20,9 | 6 | 6,6 | 7,7 | 2 |
| Gross 144,12,12 | 7 | 9,8 | 10,10 | 2 |
| 144,18,10 | 6 | 7,7 | 8,8 | 2 |
| 150,30,11 | 8 | 8,8 | 9,9 | [2,3] |
| 160,32,10 | 7 | 6,7 | 8,8 | 2 |

The verifier uses a reverse sweep of future X and Z wire images. At a CNOT it XORs the target image into the X control image and the control image into the Z target image. In a single sector there are exactly three possible nonzero projected gate injections. Their union over both sectors suffices by the pure-sector reduction. All upper witnesses must be physical, use distinct locations, have zero detector words and a nonzero class.

For lower bounds the verifier first checks that each projected elementary syndrome $s=He$ has one class $Pe$, with class zero at $s=0$. It keeps **all** measured readout choices $M_s$. In these instances $M_0$ contains only words of weight at most one. Any failing multiset contains a minimal nonempty zero-syndrome submultiset with nonzero class, by splitting at proper zero sums. It contains neither a repeated column pair nor a zero column. Write $r$ for the least projected cost and $W$ for the upper witness. Since $W-r\le2$, a cheaper failure can have at most one fault outside that minimal part. Its projected syndrome must vanish. Thus a part of size $b<W$ must admit a sum of its readout choices of weight at most $W-1-b\in\{0,1\}$. Two sets of partial XORs test exactly this condition. Allowing incompatible choices here only weakens the lower bound.

The search chooses an unsatisfied check, branches on one available incident column and excludes earlier siblings. Every completion has a first such column. Disjoint available neighborhoods give a lower bound on the number still needed. Exact singleton and pair tails terminate the search. A binary linear projection into 29 bits marks all possible tails of at most three columns for larger searches. A negative mark is conclusive and a positive one continues exact search. Layer-preserving translations are verified before reducing the first occupied orbit. An ordinary data-column search with the same branching proves the input lower bounds. No distance-search executable or floating-point solver is called.

Earlier flagged memories such as `[[76,13,5]]` and `[[111,6,8]]` motivate retaining the flag bits in the detector. Those studies used repeated, basis-specific experiments. Here the sector minima are for a single cycle with ideal closure. Similarly, stabilizer shadow-enumerator bounds constrain data distance through weight distributions. They have no time order, cut map or readout field, so they cannot certify this circuit distance.

## 5. Connected products with zero distance loss

### Explicit cyclic instances

Use $G=C_m\times C_n$, $A=\sum_{s\in S}x^s$, $B=\sum_{t\in T}y^t$. In this section $m,n$ are factor lengths. The quantum block has $N=2mn$ data and $V=4mn$ total wires. Both support sets contain 0 and 1, so differences generate both cyclic axes. The Tanner graph is connected. Here are the inputs to the construction, including the binary kernel parameters of the second circulant. The values in the distance column are equal in both sectors, for both data and circuits.

| $m,n$ | $S$ | $T$ | Kernel of $B$ | $N,k$ | Distance | Weight, depth | Planes | $V$ | CNOTs |
|---|---|---|---|---|---:|---|---:|---:|---:|
| 12,28 | 0,1 | 0,1,2,11 | [28,6,12] | 672,12 | 12 | 6,6 | 2 | 1,344 | 4,032 |
| 14,30 | 0,1 | 0,1,2,7 | [30,6,14] | 840,12 | 14 | 6,6 | 2 | 1,680 | 5,040 |
| 13,42 | 0,1 | 0,1,3,8 | [42,8,16] | 1,092,16 | 13 | 6,6 | 2 | 2,184 | 6,552 |
| 13,63 | 0,1 | 0,1,8 | [63,8,26] | 1,638,16 | 13 | 5,5 | 2 | 3,276 | 8,190 |
| 21,21 | 0,1,3 | 0,1,3 | [21,3,12] | 882,18 | 12 | 6,7 | 2 | 1,764 | 5,292 |

For $S=\{0,1\}$ the first factor is the repetition code $[m,1,m]$. Varying $m\ge12$ with any of the first four second factors gives a family. The last row extends to lengths $7r,7s$ using the same trinomials. The recurrence from $1+x+x^3$ repeats every seven positions, as $1+x+x^3$ divides $1+x^7$. All seven nonzero seeds have weight four per period by direct enumeration. This gives $[[98rs,18,4\min(r,s)]]$ for $r,s\ge3$. The five displayed cases have direct expanded-matrix checks.

Number the data halves $L,R$, each indexed by $(i,j)$. At X check $(i,j)$ use $L_{i+s,j}$ and $R_{i,j+t}$. At Z check $(i,j)$ use $L_{i,j-t}$ and $R_{i-s,j}$, all indices cyclic. X controls its CNOTs and Z is a target. With $|S|=2$, set $D=2+|T|$, $\alpha=(1,D)$ and $\beta=(2,\ldots,D-1)$. In the $3+3$ case use $D=7$, $\alpha=(1,4,7)$ and $\beta=(2,3,6)$. In both cases take $\gamma_j=D+1-\beta_j$ and $\delta_i=D+1-\alpha_i$ termwise. The two time sets at each check or data site are disjoint. Both order tests reduce to $\alpha_i+\beta_j<D+1$. Each paired path therefore cancels.

Degree proves minimum depth in the first four cases. For the $21\times21$ case six ticks would fully occupy every vertex. At a data site with three X times $t_i$ the number of X-before-Z comparisons is $15-\sum_i t_i$. Summing over data and then X checks gives $30mn-21mn=9mn$, odd here. Each check pair would have to contribute an even count. Thus depth seven is minimum even without translation symmetry in this instance.

### Why a hook cannot save a fault

Put $U=\mathbb F_2^m$, $W=\mathbb F_2^n$, $P=A^T\otimes I$ and $Q=I\otimes B^T$ with $A,B$ now the individual circulants. An X data error $(l,r)$ is closed if $Ql+Pr=0$. The X stabilizers are exactly $(Pa,Qa)$. The redundancy of each check family is $\dim\ker A\,\dim\ker B$ by the intersection of the two tensor kernels. Hence $k=2\dim\ker A\,\dim\ker B$.

Contract $l$ against every basis element of $\ker A$ on its first axis. The resulting vectors belong to $\ker B^T$ by closure. Contract $r$ against $\ker B$ on its second axis to get vectors in $\ker A^T$. All contractions vanish on the stabilizers. They separate the logical classes as well. If all vanish then $l=Pa$ and $r\in\operatorname{im}Q$. Subtract the check $(Pa,Qa)$. The remaining second half belongs to
$$
 \ker P\cap\operatorname{im}Q=\ker A^T\otimes\operatorname{im}B^T=Q(\ker P).
$$
It can therefore be subtracted by a second stabilizer with first half zero. The same argument for Z exchanges halves and transposes both factors.

Every own-row hook, including the possible current-site component at a joint fault, lies in **one column of the first half and one row of the second**. Other data faults are singletons, and passive ancilla errors give no additional data. In a single contraction at most one output coordinate changes per fault, however many sites of that row spread. Any closed nontrivial class has some nonzero contraction, so its fault cost is at least the smaller classical distance. Conversely, tensor a minimum classical word with a coordinate vector seen by a nonzero functional on the other factor. This gives a closed logical of that weight, realizable at final idles. Inverting cyclic indices makes the transpose distances identical. Consequently
$$
 d_X=d_Z=d_X^{\rm circ}=d_Z^{\rm circ}=\min(d(\ker A),d(\ker B)).
$$
This sufficient mechanism applies to every valid direct order of these products. A generic two-block code with both polynomials acting on the same axes need not have the contractions. The necessary and sufficient signature test of §2 remains applicable.

The replay enumerates at most 256 words per classical kernel. It checks the rank of the expanded checks, annihilation of stabilizers by each contraction, the factor parity equations in the check span, separation by the rank of the stacked maps and a nontrivial upper witness. It also propagates every sector injection and tests confinement to the required fibres. This avoids searching a fault ball on thousands of wires.

### Why the wiring has exactly two planes

A term and its transposed partner form a perfect matching on the combined graph. In the $2+4$ case give each plane one A matching and two B matchings. In $2+3$ use one A and two B on the first plane, then one of each. In $3+3$ use two A and one B, then one A and two B. The Cartesian product has one coordinate independent of the other. Two matchings of the same type form disjoint even cycles. A matching of the other type sends each such cycle to a distinct copy and joins corresponding vertices. Each component is a prism. A plane with two matchings instead consists of cycles.

A prism over a cycle of length $b$ has $2b$ vertices, $3b$ edges, $b$ quadrilateral faces and two rims. Reverse the orientation on one rim. The rotation checker explicitly walks both planes. Their component counts in table order are $(12,12),(14,70),(13,13),(13,819),(21,21)$. The unsplit bipartite graph has $E=Vw/2>2V-4$. This proves equality of graph thickness with two. The partition leaves the original time matching unchanged.

### What expansion does and does not certify

The cyclic factor Tanner graph is a bipartite Cayley graph on a dihedral group, with the indicated shifts labeling reflections. Its adjacency has off-diagonal blocks $B,B^T$. For degree $b=|T|$ the nontrivial squared eigenvalues are those of $BB^T$ off the constant vector. An exact strict Ramanujan test for these connected factors is positive definiteness of
$$
 4(b-1)I-BB^T+\mathbf 1\mathbf 1^T .
$$
The constant mode is positive here. The verifier uses fraction-free elimination on the integer matrix, checking divisibility at each step. Positive leading principal minors prove strict interior. A negative principal minor excludes even the non-strict bound. A zero pivot alone would not settle the endpoint.

* The 30-site factor has all positive leading minors and determinant $49\,626\,836\,076\,371\,308\,168\,347\,648$. The 63- and 21-site factors also pass, with determinants $12\,269\,645\,622\,783\,573\,986\,766\,319\,850\,786\,127\,872$ and $28\,587\,274\,272\,000$.
* The 28-site factor has a negative leading minor at order 26. The 42-site factor has one at 31. Their products preserve distance just as exactly.
* The whole product graph is **not Ramanujan** in these examples. For the repetition factor its Tanner cycle has eigenvalue $2\cos(\pi/m)>1.9$ for $m\ge12$. Adding the other factor's trivial eigenvalue gives a nontrivial product eigenvalue greater than $2\sqrt{w-1}$. For the two 21-site factors take the frequency-one mode with modulus $|1+\exp(2\pi i/21)+\exp(6\pi i/21)|$. Its real part exceeds two, so adding three again violates the bound.

The supplied graph study verifies 38 Ramanujan cases among 51 spectra, using undirected projections for directed records. Those spectral checks and small directed diameter describe different operators from the binary syndrome map. Here the factor test selects an expanding example while the contraction, cut and rotation tests certify the quantum properties.

## 6. Reversible sharing with a flag

### Model and cost theorem

The addition-circuit study preserves signed ternary forms, allows free fanout, and reports 307 to 305 and 487 to 486 additions in two examples. Here reduction modulo two identifies both signs. The operation being transferred is reuse of an intermediate form in a linear directed acyclic graph. Coherent copying, erasing a mask and exposing faults have explicit costs.

Consider a single Z round with $t\ge2$ fixed output rows $S_i=C\sqcup U_i$, $|C|=r$. Each $U_i$ avoids $C$. Prepare the $t$ outputs in zero and one flag $f$ in plus. An X round is obtained by basis duality. Use the following tree.

1. Apply $f\to s_1$, then all $q\to s_1$ for $q\in C$.
2. Copy the root parity to the other syndrome outputs by $t-1$ CNOTs on a rooted tree, one incoming edge per nonroot, parent before child.
3. Apply $q\to s_i$ for $q\in U_i$, then $f\to s_i$ once per output. Measure the flag in X and the syndromes in Z.

The flag's coherent bit is added to every row and then removed. The ideal map keeps the input data, produces exactly the specified parities and returns the flag to plus. In particular the shared core is never measured on its own. Let $u=\sum_i |U_i|$. The direct incidence count is $rt+u$, the protected tree costs $r+2t+u$, and the saving is
$$
 (r-2)(t-1)-2.
$$

**Single-fault proof.** Only a Z component on a syndrome target propagates back onto data. A Z on one output during its private data interactions is caught by the last flag coupling, even if the same faulty gate hits the data. An error inside core accumulation is caught at the root. At a copy fault an odd number of endpoint Z components flips the flag. Two components leave $U_i+U_j=S_i+S_j$, a stabilizer. Subsequent outgoing copies preserve a Z on their control. An idle error on a child before its incoming copy can also reach its parent, giving exactly this two-endpoint case. A fault at the opening flag CNOT can leave a whole root stabilizer and one at a closing flag CNOT has no remaining data spread on that output. X components on these ancillary wires change readouts but do not spread to data. Data Pauli components remain at their own sites, and a data component together with a propagating syndrome Z cannot touch the flag in the same data gate. This exhausts the single-fault cuts. Here safety means data weight at most one modulo measured stabilizers whenever the flag is clear. It makes no multiple-fault or repeated-cycle guarantee.

**Sharp cost lower bound for this architecture.** Keep one output per specified row, compute the core once at the root, use the indicated one-incoming-edge copy tree before private gates, and allow arbitrary insertions of flag-to-syndrome CNOTs with one plus flag. Assume the core has reduced weight at least two modulo the full same-type stabilizer space. At each vertex take a single Z fault just after its last incident copy. It reaches all of $U_i$, equivalent to $C$. It must encounter odd remaining flag parity, forcing at least one later flag coupling per output. At the root the total flag parity must be even for correct extraction, because it has no incoming copy. This forces at least one additional coupling. Thus $t+1$ flag CNOTs are necessary and the tree attains the bound. This argument also explains why the reduced-weight premise matters. It does not bound unrestricted Clifford networks, changed check generators, correlated flags across different trees or prepared cat states.

### What happens on actual checks

The exact census enumerates all subsets of same-type row intersections of size at least two, and counts their consumers. Fourteen of the sixteen memories, including all four main comparisons, have **no** such core. For the 63-site Z matrix there are 41 size-two cores used twice, one size-two core used three times, and eight size-three cores used twice. For the 79-site X matrix there are twelve size-two cores used twice. Every such core has reduced weight at least two by elimination against zero and all unit vectors. The saving is nonpositive for every choice of consumers. A cancellation-free XOR circuit on these fixed outputs cannot share a multi-input form if pair intersections have size at most one, since the support of a live intermediate would be contained in each consuming row. Cancellation-based resynthesis requires a separate analysis.

**Positive control.** Take four common data sites and two distinct private sites for each of four outputs. There are 12 data qubits. The protected star uses 20 CNOTs versus 24 direct. The verifier checks every Pauli at every location including idles, preparations and measurements. Of 976 choices, 198 flip the flag and 52 have larger unflagged data support, all exactly stabilizers. No unflagged weight-two hook survives. The corresponding unprotected star fails the test.

For the exhibited star, one opening coupling, four core gates, three copies, two parallel private layers and four closing couplings give depth 14 with 17 wires. There are 252 noisy locations. A direct six-layer schedule exists by rotating the four common inputs across the four outputs and appending two private matchings. Its 16 wires and 24 CNOTs give 104 locations. The CNOT saving here comes with **more fault locations**. The direct comparison is a resource baseline without an equal safety claim.

## 7. Accounting for logical computation

### Explicit resource models

The original-width synthesis inputs and outputs were recounted from the primitive gate files. The [43 unambiguous entries](evidence/synthesis.json) include widths, raw and optimized T counts, optimized T-depth, CNOT and H counts, and both file digests. The two repeated-operand cases were excluded. For instance the earlier 36-wire adder had 79 T and 232 CNOTs. The chosen listing still uses 79 T, with depth 15 and 1,028 CNOTs. The 26-wire modular circuit improves from 187 to 155 T. Full-space equivalence is inherited from the supplied unitary certificates. The present checks recount resources and compare digests.

Standard synthesis here means seven T or adjoint T per ternary phase or Toffoli, plus the explicit T gates. This fixes an auditable baseline. For an operator using $w$ original wires, allocate whole blocks, with all those wires live for the entire computation. Let
$$
 B_i=\lceil w/k_i\rceil,\qquad Q_i=V_i B_i,\qquad
 C_i=Q_i(D_i+2),\qquad
 R_i=\frac{C_i T}{288\lceil w/12\rceil\,9\,T_0}.
$$
$R_i$ is the qubit-tick multiplier for one serialized T injection per memory cycle, with Clifford time omitted. $T_0$ is the raw count and $T$ the optimized count. Physical qubits alone scale by $Q_i/(288\lceil w/12\rceil)$. Qubit-ticks already include physical width once. The [complete table](costs.csv) also reports $C_i$ times the optimized T-depth for an ideal parallel supply, as an absolute volume. That column has no raw depth baseline.

| Memory | Physical qubits per logical at full occupancy | Cycle ticks | Qubit-ticks per logical | Pooled multiplier before $T/T_0$ |
|---|---:|---:|---:|---:|
| Gross | 24 | 9 | 216 | 1 |
| 132,2,14 | 132 | 7 | 924 | $77/18$ |
| 144,18,10 | $136/9$ | 8 | $1088/9$ | $136/243$ |
| 160,32,10 | 9 | 9 | 81 | $3/8$ |

The pooled limit assumes perfect packing across work. The next table uses whole blocks. All entries compare against Gross with raw synthesis, including the Gross column itself.

| Operator | Width | Raw → optimized T | Gross | 132,2,14 | 144,18,10 | 160,32,10 |
|---|---:|---:|---:|---:|---:|---:|
| adder_8 | 24 | 399 → 79 | $79/399$ | $869/1026$ | $5372/32319$ | $79/798$ |
| qcla_adder_10 | 36 | 238 → 79 | $79/238$ | $869/612$ | $316/1701$ | $79/357$ |
| qcla_mod_7 | 26 | 413 → 155 | $155/413$ | $22165/19116$ | $21080/100359$ | $155/1239$ |
| ham15-med | 17 | 574 → 153 | $153/574$ | $561/656$ | $289/2583$ | $153/1148$ |

For the 26-wire modular circuit the raw Gross baseline is $864\times9\times413=3{,}211{,}488$ qubit-ticks. The 160 block needs 288 physical qubits and 401,760 qubit-ticks. The 132 memory needs 13 blocks, 3,432 physical qubits and 3,723,720 qubit-ticks. For the 17-wire operator both higher-rate candidates fit in one block, so the smaller 144 block with eight ticks wins on serialized volume despite fewer logical slots.

**Sensitivity to Clifford work.** A second fully specified model charges one memory cycle per serialized primitive. Decompose $4abc$ modulo eight into the three singleton parities minus the three pair parities plus the triple parity. Computing and uncomputing each nonsingleton separately costs ten CNOTs plus seven T gates in total, with two more H gates for a Toffoli. All other listed primitives count once. This gives [the step counts](evidence/steps.json). The optimized 36-wire adder takes 1,127 steps against 657 raw. Its 160-block multiplier becomes $2254/1971>1$, reversing the T-only conclusion. For the 26-wire modular circuit the same multiplier is $83/210$.

These are exact costs under the stated models. A hardware end-to-end multiplier at matched success probability cannot be identified. No factory throughput or footprint, logical Clifford implementation, injection protocol, block connectivity, transport schedule, multi-round decoder performance or target failure budget is supplied. For a machine with constant factory footprint $F_i$, elapsed memory cycles $s_i$ and additional routed qubit-ticks $W_i$, the accounting becomes $(Q_i+F_i)(D_i+2)s_i+W_i$. The data do not fix these inputs. Multiplying the observed one-cycle failure rates across a computation would assume a reset and independence model absent from the evidence.

## 8. Proof and reproduction guide

### Evidence and conventions

[Source fingerprints](sources.tsv) identify the nine local studies and the local holonomy package materials. The [evidence directory](evidence/) contains normalized integer data, measured sample counters with the supplied audit traces, the two logical support lists and losslessly compressed refutations. Each memory file includes source matrix and ordering digests. The large 113-site resolution proof is a single compressed concatenation of the ordered parts. The replay imports no generator or solver from the input studies. The counters are experimental inputs. Circuit minima, boundary contradictions, plane walks, algebraic product checks, single-fault tests and cost fractions are independently recomputed.

[Expanded products](products/) contain both check lists, all directed CNOT layers, cyclic neighbor orders and one minimum logical per sector. All indices start at zero. The first $N$ wires are data, the next $N/2$ are X ancillas and the rest are Z ancillas. Site $(i,j)$ has number $i n+j$ in each half. A rotation is a list indexed by wire, with one list of neighbors in cyclic order per wire. The logical lists give upper witnesses by inserting the named Pauli at final data idles. In the spectral field a pair gives the order and value of the first nonpositive leading minor, or the last order and determinant when all are positive.

### Scope of the machine proofs

The [formalization](QuantumHolonomyCircuitLaw.lean) imports only `Init`. It uses Boolean functions as binary words. A bank is a list of physical locations, each carrying a list of eligible signatures. The inductive relation skips a location or takes exactly one allowed image. This records costs without assuming different Pauli outcomes of one gate can coexist.

| Result | Formal content |
|---|---|
| commutator, cutParity, flatCut | The path transvection identity, parity split and equality of complementary cuts under zero full parity |
| join, split, collision, hookHolonomyDistance | Exact split of physical choices and equivalence of preservation to absence of short conflicting detector matches, given the upper witness |
| prefixEqualsSuffix, repairIff, boundaryObstruction, exactBoundaryTest | Prefix substitution, one legal displacement per site, and the shorter witness when those moves can be realized |
| triangle, compression, distanceByContractions | Additive Hamming bound and preservation from a separating contraction with unit single-fault weight |
| factorCover, bilayerEdgeColoring, bilayerPrisms, Triple and Rim lemmas | Partition of matching labels, restriction of proper times, two copies of a degree-two base, reversal of darts, the two rim directions, square-face coverage and Euler arithmetic |
| flaggedCopy, privateSafety, forcedFlag, flagLower, noFreeLunch, treeSafety, treeMinimum | Cancellation of a shared core at even endpoint parity, private-site safety, the flag parity bound and exact cost comparison |

The kernel statements operate on specified transfer signatures, contractions and matching maps. The interpretation of these objects from CSS matrices, physical placement of boundary moves, classification of planar surfaces, and the exhaustive numerical checks are separate mathematical and computational steps. The proof logs, the decoder and the full finite matrices are outside the kernel proof.

### Reproduction

Use a single CPU with one OpenMP thread and an empty visible-device list. All inputs needed for the primary replays are local. The standard-library scripts use integer masks and rational arithmetic. The isolated runs disable bytecode writes.

1. Run [run_r4.py](run_r4.py) with the system Python interpreter. It launches [verify_meta02_exact.py](verify_meta02_exact.py) serially with isolation, then isolation plus optimization, then isolation with warnings fatal. It checks the source syntax for bare assertions and floating-point literals, requires success with empty diagnostics, and compares the actual output bytes. The [receipt](R4.txt) includes the output hash and the maximum child resident size. The full replay is CPU intensive, especially the 113-site resolution proof and the 150-site lower bound.
2. Run [check_supplement.py](check_supplement.py) with the argument `--manifest`. It separately repeats the [timing calculation](alignment.py) and [expanded product checks](products.py) in all three modes, validates the stored witnesses and checks [SHA256SUMS](SHA256SUMS). [Supplementary hashes](supplement.txt) are included. The product writer is optional. Its default mode compares existing files byte for byte.
3. The accounting replay reads the integer scorecard and primitive step counts. To repeat the original gate recount, supply `--audit-listings` and the original synthesis root to the main verifier. It expects the subdirectories `reference/qc` and `circuits`. The original third-party listings are not redistributed.
4. The [compilation receipt](lean_check.txt) binds the formal source and version. The checked configuration uses the guarded proof pool, 8 GiB minimum available host memory, 600 seconds maximum per invocation, one worker, a 1500 MiB compiler option and warnings as errors. The compiler option is distinct from measured resident memory.

Each run tests 248 deliberate corruptions. Cases include changing the CSS dimension and supports, breaking orthogonality or ordered parity while keeping time matchings, giving a layer positive genus or omitting edges, using a detected or trivial logical witness, forging proof hints, permitting an impossible short projection, stripping flags, changing the product factor or distance, and mispricing the computation. File digests protect the supplied data and receipts. A digest alone is never used as the mathematical proof of a minimum.

All three full runs agreed byte for byte with empty diagnostic streams. The common output digest was `10a34783de5083d8ce4b9d93557a21a6f3a46e51d62b261cc9ec3d81a84820a0`. Maximum child resident size for the three runs was 641,352 KiB. The supplementary timing and product replays independently agreed three ways.

The 40 theorems in the final source compiled under Lean 4.37.1 with warnings fatal. The guarded check recorded a maximum child resident size of 371,424 KiB. No proof holes, new axioms, native decision procedures or unsafe declarations occur in that file.
