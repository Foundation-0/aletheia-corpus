# Exact collision counts and obstructions to sign lifting

## Two different unsigned counts

Write R = ℤ[β], T(x) = βx − floor(βx), Hₙ = (βⁿ−1)⁻¹R/R. For c in Hₙ let m be the total number of purely periodic lifts in [0,1), f the number fixed by Tⁿ. Define E = Σ(f−1), D = Σ(m−1), U = Σ|f−1|. In the earlier notes U denoted D. Every class has a periodic lift. Start with any representative in the interval. At fixed denominator the orbit is bounded in every embedding by contraction and bounded digits, hence eventually periodic by discreteness. The unit β permutes the classes, so the cycle meets the starting class. Periodic points form a permutation under T. They have bounded contracting embeddings from the infinite past digit expansion, hence only finitely many occur over a finite module.

| Plastic n | order of Hₙ | f=0 | f=1 | f=2 | E | U=D |
|---:|---:|---:|---:|---:|---:|---:|
|30|4697|90|4607|0|−90|90|
|31|5953|0|5798|155|155|155|
|32|8245|160|8081|4|−156|164|
|33|10649|33|10517|99|66|132|
|34|14111|34|13958|119|85|153|
|35|19048|245|18803|0|−245|245|

The independent bucket computation in [astra_graph.py](astra_graph.py) sums digit weights modulo the determinant using cofactors of the row multiplication matrix J of βⁿ−1. Two rows v give the same bucket iff their difference times J⁻¹ is integral. It enumerates closed digit-memory walks and removes the maximal orbit. The [log](astra_graph.log) includes comparisons through 35, 16, 15 for Plastic, Tribonacci, Tetranacci respectively.

## A transfer matrix for all three clocks

Use β³=β+1, β³=β²+β+1 or β⁴=β³+β²+β+1. The binary digit rule is a cooldown of four zeros after a one for Plastic, or no d consecutive ones for the other two. In the latter case the memory is the preceding run length. These restrictions follow by summing the forbidden digits, using β⁵=β⁴+1 for Plastic. In any allowed stream each block of length p=5,3,4 respectively has value bounded by the maximal block 10000, 110, 1110. Repeating that block gives 1. Thus all suffix values are below 1 except when a suffix repeats the maximal block. For cyclic streams remove precisely the rotations of this endpoint. The recurrence then enforces greediness. The cubic polynomials are irreducible by the rational root test. For the multinacci polynomials the identity xᵈ(2−x)=1 and Rouché on circles just larger than 1 give only one root outside the unit circle, and equality on the circle forces the extraneous root 1. This also proves irreducibility since an integral monic factor with only contracting roots cannot have nonzero integer constant term. Plastic has one real root and two complex conjugates of modulus β⁻¹ᐟ².

**Exhaustion.** A pair tracks δ=x−y in R with 0<|δ|<1 and both memories. The digit edge u,v takes δ to βδ−u+v. Let βᵈ=Σ fᵢβⁱ and write δ=a+Σ bᵢβⁱ with column b indexed 1 through d−1. The next nonconstant column is Bb+e₁δ. Row 1 of B is −(β,…,βᵈ⁻¹)+f₁eᵀ_{d−1}, and row i>1 is eᵀ_{i−1}+fᵢeᵀ_{d−1}. Taking a periodic maximum gives

    max ||b||∞ ≤ ||Σ_{j=0}^{k−1} |Bʲe₁| ||∞ / (1−||Bᵏ||∞).

The script brackets β by adjacent multiples of 10⁻⁶⁰ and rounds every matrix product outwards. For k=36,19,34 the integer bounds are 7,6,7. Each nonzero b fixes one possible a for a positive gap. Endpoint distances are checked against the root enclosure, and negatives are included. Retain only edges on directed cycles. To check exclusions, restrict strand one to the maximal cycle by always taking its largest allowed digit. The resulting recurrent ordered graphs have 20,6,12 states respectively and every recurrent edge also forces strand two maximal. Hence no mixed endpoint pair survives.

**Higher multiplicities.** For each r form all cliques of r points in descending order whose pairwise gaps and memories occur in the recurrent pair graph. Store gaps gᵢ from the top, including g₁=0. Choose allowed digits uᵢ, sort βgᵢ+uᵢ in increasing order, subtract their minimum, and retain the edge if it lands in the clique set. Record its reordering permutation. Keep recurrent edges. All true periodic sets occur. Conversely, repeat a closed path until its permutation is trivial. Its digits now define streams with unique values, and the gaps agree since a periodic solution of z′=βz vanishes. The cyclic memories are unique. An n-step closed path with marked start therefore counts one invariant unordered set in a returning class, before endpoint subtraction. For each r subtract the n-invariant subsets of the excluded p-cycle with their induced permutations.

| r | Plastic vertices/edges | Tribonacci | Tetranacci |
|---:|---:|---:|---:|
|2|13/14|7/9|26/38|
|3|10/10|2/2|30/34|
|4|5/5|0|17/17|
|5|1/1|0|6/6|
|6|0|0|1/1|
|7|0|0|0|

The matrix entry from W to V is the sum of edge permutations in the group algebra of Sᵣ. Take the trace of its nth power and apply the following linear weights to each product π, including in endpoint subtraction. Put e=(−1)ʳ sgn(π).

| Quantity | Weight for r≥2 |
|---|---|
| E | e |
| D | e+r[π consists of one cycle] |
| U | 2(−1)ʳ[π=id]−e |

Indeed the alternating signed sum on all invariant subsets of a fibre is det(I−P)=0 for its nonempty permutation matrix P. Removing the empty set and singletons leaves f−1. The additional single-cycle weight sums the lengths of all nonsingleton cycles, giving m−f. The identity-permutation subsets contribute Σ_{r≥2}(−1)ʳ binom(f,r)=max(f−1,0), proving the last weight. This is an all-age finite formula even for Tetranacci. Each permutation coefficient can equivalently be obtained by adjoining a finite permutation register.

**Cubic reductions.** Let Lₙ(F)=[zⁿ](−zF′/F). The Plastic triples are exhausted by the ten subsets of three endpoint phases, distinguished by their memories. Thus no f≥3 occurs, at any age. In the unordered pair graph the branch (β²−β,0,2) has first returns (0100,0000) and (10000,00100) with order signs −,+. There is a disjoint endpoint 5-cycle, and the pure 5-return also consists of endpoint pairs. On the main component the disjoint-cycle determinant expansion gives det(I−zA)=1−z⁴−z⁵ and replacing swaps by minus signs gives 1+z⁴−z⁵. The logarithmic derivative counts marked walks. After ignoring the separate cycle, subtract the remaining five endpoint pairs when 5 divides n. Hence

    U = D = Lₙ(1−z⁴−z⁵) − 5[5|n].
    E = Lₙ(1+z⁴−z⁵) − 5[5|n].

Tribonacci has exactly two triple loops. One is the maximal endpoint, the other cycles the three phases of 100. Its class is invariant and the first f=3 occurs at n=3. The pair branch (2−β,0,1) has returns (010,001), (110,101), (1001,0110) with signs +,+,−. Remove the three endpoint pairs at multiples of three. The valid triple yields three invariant pairs at those ages and zero otherwise, but contributes 2 to D at every age. Its E contribution is 3[3|n]−1. Thus

    D = Lₙ(1−2z³−z⁴) + 2 − 6[3|n].
    U = D − [3∤n].
    E = Lₙ(1−2z³+z⁴) − 1 − 3[3|n].

Tetranacci first has f≥3 at n=4, where the three classes have f=1,4,6. The empty seven-point graph proves the sharp global cap six. At n=1 the distinction is already D=8 versus U=2.

## The scalar bound and the four-dimensional mesh

Let A be the recurrent unordered pair adjacency matrix and v=A⁴⁵1. The exact maxima of (Av)ᵢ/vᵢ are 279/235, 861505/615769, 1723383959/1056328023. Each ratio ρ satisfies ρᵈ<βᵈ⁻¹ by integer comparison. Since v is strictly positive, the number of length-k paths is O(ρᵏ). An ordered lift of a path needs just the initial order. Distinct periodic points on the q-grid agreeing on k digits have difference z with |z|<β⁻ᵏ and bounded contracting embeddings, whereas |N(z)|≥q⁻ᵈ since qz is a nonzero algebraic integer. Taking k=⌈d log_β q⌉+O(1) makes each prefix unique. Every surplus is bounded by the number of pairs, each determined by such a path. Therefore Δ(q)=O(q^(d log_β ρ)) and ω<d−1 for each of these three bases. This addresses the upper-bound part of math0 #622 Q1 for these clocks. The exact scalar limsup and a universal result remain open.

For actual Tetranacci mesh enumeration, the single power of β can indeed require more than 4h digits. Use also η=1+β, a unit since the minimal polynomial at −1 equals 1. The negative root t is between −0.78 and −0.77, β between 1.927 and 1.928. Thus 0<1+t<1 and (1+β)(1+t)<1, so |1+α|>1 at the complex place by the norm. The log vectors of β and η at t and α are independent, with signs (−,−) and (−,+). Round the two coordinates of (−log q,−log q) in this basis to integers k,l. Then u=βᵏηˡ has contracting magnitudes within constant factors of 1/q and real magnitude comparable to q³ by the norm. For h=⌈log_β q⌉ and a 4h-digit prefix, z=qux belongs to R, has bounded contracting coordinates and lies in a known real interval of length O(q⁴β⁻⁴ʰ)=O(1). The fixed embedding lattice gives O(1) candidates per prefix, recoverable by inverse linear transformation and bounded integer enumeration. A bounded rounding error suffices. This argument is independent of the path-count proof.

## Sign lifts and unrestricted carries

For each tensor cell c of binary target T let S be its supporting products, and ℓᵣ the XOR of the three factor sign variables there. With signs (−1)ˣ, the mod-4 condition is Σ ℓᵣ=(|S|−T)/2 over F₂. Fix the first active sign in each of the first two factors per product by gauge. Check parity before solving. Inconsistency means there are no sign lifts.

**Exact criterion.** Parametrize the consistent signs x=x₀+Ny. For each cell and each frequency h group terms with Nᵀℓᵣ=h, weighting them by (−1)^(ℓᵣ·x₀). There are zero ghosts iff the group sum is T at zero and zero at every other frequency, for every cell. Indeed the integer residual has these Walsh coefficients after subtracting T at zero. Character orthogonality is both necessary and sufficient. Equivalently, one can pair off opposite signs of identical frequency with exactly T constant positive terms left over. This includes every multiplicity, irrespective of adjacency. Only observed frequencies need storage. A nonzero residual polynomial yields a witness by restricting one bit at a time to keep some coefficient nonzero. For fixed signs, writing w for the number of negative contributions and b=(|S|−T)/2, mod 8 requires w≡b mod 4. After mod 4 this checks the next bit, binom(w,2)≡binom(b,2) mod 2, a quadratic Boolean equation.

| Support | Gauge variables | Rank | Nullity | Cells permitting a ghost |
|---|---:|---:|---:|---:|
| Strassen 7 |22|19|3|0|
| Laderman 23 |107|95|12|0|
| AlphaTensor 3×3 rank 23 |121|112|9|0|
| Strassen squared 49 |334|289|45|144|
| AlphaTensor 4×4 rank 47 |356|347|9|inconsistent|

The rank-49 [witness](astra_rank49_ghost.json) has 4092 exact entries, two errors +4 and two −4. The error at zero-based row-major cell (0,0,15) is +4. This particular signing does extend with unrestricted multiples of four, as [astra_check.py](astra_check.py) verifies.

**Minimality.** No cell with ≤2 products can err by four with the correct parity. The length-two dot product (−a+c)b + a(−b−d) + (−a−c)(b−d) equals −3ab+cd, which agrees with ab+cd mod 4. Replacing −a+c by a+c and −b−d by b−d gives the exact target. The three supports are independent by the cd entry and then the cb and ad entries. This attains the absolute minimum among rectangular multiplication decompositions. [astra_ghost.py](astra_ghost.py) proves and attains the minimum four products when optimal tensor rank is also required, and verifies a 3×3 rank-26 embedding with 32 ghosts among 128 gauge-fixed mod-4 solutions.

**Unrestricted lifting.** For integer factors F solving the tensor equation modulo 2ˢ, the correction F+2ˢY must solve JY=(T−tensor(F))/2ˢ mod 2, where J is the derivative evaluated on the original binary factors. All products of two corrections vanish at this step. This includes zero entries and permits all even changes, with no gauge fixing. A failed step excludes lifts of that particular residue. A failed first step excludes every integer lift reducing to the given binary decomposition.

The [AlphaTensor binary archive](https://raw.githubusercontent.com/google-deepmind/alphatensor/main/algorithms/factorizations_f2.npz) is stored as astra_f2.npz, SHA-256 70f09f349d8d2874ef0e0e089459c7320f5aa3eef277df5ffa67f573709db2da. The third factor is transposed to row-major output. At rank 47 the full derivative has 2256 variables and rank 2117. The [500-row certificate](astra_alpha4_full_4.cert) sums to zero on every column and has RHS sum 107 before reduction. The [sign certificate](astra_alpha4_sign_4.cert) uses 20 rows and RHS sum 25. Cell number 256a+16b+c is zero-based. Both certificates are directly contracted in astra_check.py independently of elimination. This conclusion is specific to the supplied decomposition. At 3×3 rank 23 the full derivative has rank 532 on 621 variables. The selected mod-4 lift has three errors of magnitude four, all corrected to exact integer equality at the next step. See [astra_walsh.py](astra_walsh.py) and [results](astra_lifts.log). No 3×3 rank-22 input was present in this archive.

[astra_carry.py](astra_carry.py) samples consistent mod-4 solutions and independently verifies any saved obstruction by multiplying out the factors and contracting the selected cells against every derivative column. The following rows list support, product count, derivative rank, zero-based sample, certificate length and witness file. An empty search result for a support carries no impossibility claim.

~~~
alpha3 23 532 0 3 astra_carry_alpha3.json
strassen2 49 2101 0 1 astra_carry_strassen2.json
ghost26 26 515 0 1 astra_carry_ghost26.json
~~~
