# Two-block search, order selection and bilayer construction

## Selected constructions

The support columns give exponent indices. In a cyclic row, the label is the residue itself. In a semidirect row, the encoding below distinguishes the action parameters 4 and 11. All six constructions have exact thickness two.

| Code | Action | A | B | X times | Z times | Projected X/Z | One-cycle X/Z |
|---|---|---|---|---|---|---|---|
| [[126,12,10]] | cyclic | 0,1,6 | 0,11,25 | 147532 | 741256 | 8/8 | 10/10 |
| [[154,6,11]] | cyclic | 0,7 | 0,2,17 | 034516 | 043152 | 10/10 | 10/10 |
| [[168,4,14]] | cyclic | 0,3 | 0,2,34 | 034516 | 043152 | 12/12 | 13/13 |
| [[180,4,14]] | cyclic | 0,3 | 0,2,37 | 015324 | 051342 | 12/12 | 14/14 |
| [[180,12,12]] | semidirect 4 | 0,16,62 | 0,2,61 | 126354 | 671534 | 10/10 | 11/11 |
| [[180,12,12]] | semidirect 11 | 0,1,38 | 0,19,48 | 126345 | 671345 | 10/10 | 12/12 |

## A length-126 distinction

At length 126 the matrices with exponents \(A=(0,1,6)\) and \(B=(0,11,25)\) have **378 minimum X logical supports**. The [Challenge entry](https://github.com/unitaryfoundation/qldpc-challenge/blob/e6df43ff23432d046ead4f560df51ca49fac7a0e/notes/126-12-10.md) attributes its construction to [Wang and Mueller](https://arxiv.org/abs/2408.10001) and specifies \((0,1,58),(0,13,41)\). Its exponent sets become \((0,1,6),(0,13,35)\) under \(a\mapsto 1-a\) and \(b\mapsto13-b\) modulo 63. Common inversion and separate translations of the supports give fibre permutations. The latter code has **882 minimum X logical supports**. Exchanging the two data blocks and inverting all indices maps X to Z in each code. These totals rule out equivalence by a data permutation, even allowing a global X/Z swap. The parameters coincide, so this comparison gives no new static Pareto point. [Lin, Liu, Lim and Pryadko, Table IV](https://arxiv.org/pdf/2502.19406#page=12) already list the first matrix. The contribution here is the timed construction and exact certificate.

[The counting program](sweep/count126.py) independently enumerates supports satisfying the opposite syndrome and outside the same-type row span. It branches on an unsatisfied row through weight ten. At the first zero syndrome a minimum logical must be complete, since removing a proper syndrome-free part or keeping it would give a shorter logical. The program fixes one site in the first occupied block by cyclic translation, expands all 63 translates of each hit and deduplicates full supports. [The histogram](results/sweep/supports126.csv) counts supports including stabilizer-equivalent representatives. The ratio \(378/882=3/7\) compares cardinalities only.

On these matrices the search retained 1,808 and 522 of the 4,956 depth-seven orders after requiring both projected distances at least eight. Testing noisy readouts through cost eight retained 1,359 and 458 respectively. Testing through cost nine left [77 orders](results/sweep/detected126.csv), all for \((0,11,25)\). The archive uses the first survivor. These are screening results. The full event replay and circuit upper witnesses apply to the selected schedule. The screen omits orders with projected distance below eight, even if their true timed distance might be larger.

### A nine-gate obstruction for an earlier order

[Lin et al., Table I](https://arxiv.org/pdf/2502.19406#page=7) give a tentative circuit value of ten with a statistical caveat. Their Table I uses different exponents from the selected code, namely \((0,7,8),(0,37,43)\). Swapping the blocks and applying \(b\mapsto41(b-43)\), \(a\mapsto41a\) gives the second polynomial pair above. Reading the address rows in printed monomial order gives X times \((2,6,1,5,4,3)\) and Z times \((7,2,6,4,5,3)\).

For this interpretation, [two witnesses](results/sweep/prior126.json) establish \(d_X^{\rm circ},d_Z^{\rm circ}\le 9\) in the present fault model. Both use only faulty CNOTs. For X, check 12 first touches 20 and 12. A propagating ancilla fault just after the second interaction realizes these two sites modulo its row. Eight more sites complete a weight-ten logical. A joint XX after the first Z interaction of each additional site has the same effect as a data X just before it. For Z, the last two sites of check 27 are 82 and 90. Inject a Z on that ancilla after tick five and a Z on each remaining data site just after its last X interaction. The [replay](sweep/prior126.py) checks time collisions, extraction transfer, both detector components and a nonzero stabilizer coset. These upper bounds concern the stated address convention and do not establish minima for that order.

## Search space and counts

Write \(g=\ell m\) and label \(y^v x^u\) by \(um+v\). The laws are \(x^\ell=y^t\), \(y^m=1\), \(xyx^{-1}=y^r\). The product has exponent pair

\[
 ((u+u')\bmod\ell,\ (v+r^u v'+t\lfloor(u+u')/\ell\rfloor)\bmod m).
\]

For all 43 even lengths from 96 to 180, [the search](sweep/search.cpp) tests some or all of the following presentations. The last three columns count pairs of support sets after the individual support filters. They include equivalent presentations.

| Family | Presentations | Support pairs | Distance tests | Both static distances at least 10 |
|---|---:|---:|---:|---:|
| [Cyclic and direct products](results/sweep/coverage0.csv), \(r=1,t=0,\ell\mid m\) | 68 | 314,208 | 54,245 | 7,199 |
| [Twists](results/sweep/coverage1.csv), \(r=1,1<\ell\le m,t\in\{1,2\},t<m\) | 154 | 281,518 | 93,402 | 16,968 |
| [Split metacyclic groups](results/sweep/coverage2.csv), \(t=0,\ell\le m,1<r<m,r^\ell=1\bmod m\) | 143 | 409,657 | 31,019 | 4,846 |
| Total | 365 | 1,005,383 | 178,666 | 29,013 |

The last family includes the dihedral case \(\ell=2,r=m-1\). Supports can mix both coordinates. For a row \(h\), write \(X_h=(A h\mid h B)\) and \(Z_h=(hB^{-1}\mid A^{-1}h)\). The X and Z blocks commute as required because left and right actions commute. Here inverse means termwise group inversion. Only 2+3 and 3+3 supports were tested. All rows and combined columns have the indicated weight. The length-180, dimension-12 selection uses \(\ell=6,m=15,r=4,t=0\). Its nonidentity A terms are 16 and 62. The corresponding B terms are 2 and 61.

Individual supports contain the identity and are minimized under recentering. The A catalogue also filters by scalar units for abelian groups and conjugation otherwise. For nonabelian groups the B catalogue uses a further conjugation filter. For a weight-five or weight-six trial the X dependency threshold is 2 or 6 respectively. Dependencies of the concatenation are intersections of the individual left null spaces, computed by binary elimination. A graph search removes disconnected actions. In abelian cases the two deficiencies agree. Otherwise the code separately computes the deficiency of the transposed concatenation and requires total dimension at least 4 or 12. At most 1,024 connected, dimension-qualified pairs per split and nonabelian presentation reach the distance test after deterministic shuffling. This X dependency threshold can exclude asymmetric cases. No claim of family exhaustion follows.

The [refinement](sweep/refine.cpp) compares rooted action tables up to term reordering, recentering and, for equal block sizes, block exchange with inversion. Equal strings identify a common relabeling of the normalized actions. Different strings can still describe equivalent matrices. The [943 retained records](results/sweep/filtered.csv) include 873 at weight five and 70 at weight six. The field `d` gives the smaller static distance returned by the bounded search. These exploratory records have no individual witness archives. Only [the initial selections](results/sweep/selected.csv) and [the second metacyclic selection](results/sweep/extra.csv) were promoted to full circuit evaluation.

## Order constraints and search proof

The six time digits are indexed by \((A_0,A_1,A_2,B_0,B_1,B_2)\) in **both** sectors. For weight five, \(A_0=-1\) denotes absence and time zero skips that term. Let \(X_i,Z_i\) be the times of term \(i\). [Order generation](sweep/orders.py) requires all times distinct within an ancilla row. For \(i\) in A and \(j\) in B, it also requires
\[
 X_i\ne Z_j,\quad X_j\ne Z_i,\quad [X_i<Z_j]=[X_j<Z_i].
\]
The inequalities prevent data collisions. Each matched pair of paths contributes twice or zero times to ancilla transfer. Time reversal preserves the constraints. The screen keeps orders whose first present A term on X lies in the first half, including the middle tick if present. Thus ties can retain a reverse pair. The [order table](results/sweep/orders.csv) contains 42 five-tick and 1,104 six-tick assignments for weight five, and 4,956 seven-tick assignments for weight six. The depth parameter counts available times and can include empty ticks.

The [projection screen](sweep/hooks.cpp) adds the first two and last two data sites of each scheduled check as two candidate fault columns. At weight six it adds one half of the row as a third column. These are representatives of all nontrivial suffixes modulo the check. Binary elimination tests any closed support against the stabilizer span. To find a minimum nontrivial syndrome dependence, branch on an odd row, and exclude earlier siblings once considered. Any intended completion hits that row. A proper closed subset of a minimum nontrivial dependence is impossible, by the same splitting argument as for static logicals. A packing of odd rows with disjoint supports lower-bounds the remaining cost. Bit tables for tails through two or three columns prune only on absence. The search fixes a root in the earliest occupied orbit under simultaneous translations. For a nonabelian group, permutations \(h\mapsto u h v\) are used only for \(u\) commuting with every A term and \(v\) commuting with every B term. Each selected metacyclic action has two orbits on each group fibre.

[The timing stage](sweep/timed.cpp) XORs readouts on hooks and visits possible cuts in each single data site's ordered opposite-type interactions. Bits outside the union of remaining readout positions cannot change. When the projected minimum is \(p\), the cost cap must be at most \(p+1\). A projected elementary part of a silent failure leaves at most one additional fault, with zero projected syndrome, capable of repairing at most one readout bit in these circuits. This stage allows location conflicts, so a compatible readout is a reason to skip an order. Independent event enumeration checks the projection assumptions and physical witnesses for promoted schedules. On the first selected metacyclic code 616 orders met the two projected lower bounds of ten. The order \(126354,671534\) passed the readout test through ten.

### Full distance at length 180

The second metacyclic candidate uses the action \(r=11\) with \((\ell,m,t)=(6,15,0)\), \(A=(0,1,38)\), \(B=(0,19,48)\). Among 1,202 orders meeting the projected threshold of ten, the first, \((126345,671345)\), also passed timed enumeration through **eleven** in both sectors. Depth is seven. The two explicit static logicals

- X on \(0,5,10,47,52,57,61,66,71,137,142,147\)
- Z on \(0,1,8,68,70,97,108,117,122,131,139,179\)

give upper witnesses by placing twelve faults on the corresponding data idles in the closing tick. Each of the 450 projected columns per sector has a distinct nonzero closing syndrome. The independent replay of the full detector model is tracked separately in the main report. The two dimension-12 selections at length 180 also differ intrinsically. [Independent static enumeration](sweep/count180.py) confirms the minimum of twelve in both sectors of each code. It finds [495 minimum pure supports per sector](results/sweep/supports180.csv) for \(r=4\) versus **120** for \(r=11\). This rules out equivalence by a data permutation, with or without a global X/Z swap. The enumeration checks the permutation group and stabilizer rows, anchors the first occupied orbit, branches on a violated check until two places remain, uses an exact table for that suffix and expands all translates. It counts supports before quotienting by stabilizers. A benchmark on either code provides no measured rate for the other.

### Independent four-column pruning

[The second metacyclic replay](verify_metacyclic.py) rebuilds the physical event classes using the independent verifier. It verifies that each ordinary singleton has a possible zero readout. A smaller static logical would therefore give a smaller silent circuit failure by injecting data faults on the final idle tick. The single lower-bound computation excludes both.

Enumerating all completions with four columns on every branch would be costly. The verifier first checks 45 permutations preserving every circuit tick, partitions projected columns into orbits and checks invariance of each orbit. The syndrome action factors as \(C_3\times C_3\times C_5\). A 36-bit binary linear image uses nine four-bit blocks. For block \((a,b)\) and group coordinates \((i,j,k)\), the action is multiplication by \(t^{5(ai+bj)+3k}\) modulo \(t^4+t+1\). The verifier checks the 15-step period and equivariance on every unit syndrome, which by linearity checks every syndrome.

When a unique group element minimizes the high twelve bits of the image, apply it to the remaining bits too. This representative is invariant under translation, since translating merely permutes the set of group elements in the minimization. All ties map to an always-permitted bucket. To build the four-column filter, anchor the first occupied orbit at its representative and choose at most three further columns after that representative. Every completion of size at most four translates to such a set. The shorter-tail filter directly records a linear projection of each completion through three columns. Both filters prune only on absence. Collisions preserve the path to every true solution. The last two positions use an exact table, including singletons. Every surviving nontrivial support is passed to the readout test and recorded as a list of original syndrome integers.

## Planar construction

[The exporter](sweep/export.py) uses layer one for \(A_1,A_2,B_0\) and layer two for \(B_1,B_2,A_0\), omitting the absent term at weight five. The two A terms in layer one give a cycle cover on X and left data and a second on Z and right data. The \(B_0\) edges give a perfect matching between the two covers. Every termwise commuting square identifies adjacent vertices with adjacent matched vertices. Thus each matched component is a cycle prism. Reverse the cyclic order around the far polygon to obtain a sphere embedding. In layer two, exchange A and B. If the matching is absent, the uncovered polygons are themselves planar components. The expanded rotation systems give a direct check independent of the construction. The full graph has \(4g\) vertices and \(2gw>8g-4\) edges, so bipartite planarity excludes one layer. The adjacency-preserving matching is essential to this argument.

## Reproduction

From the project root run `python3 -I -B -W error sweep/replay.py` with a C++17 compiler supporting unsigned 128-bit integers. The replay builds temporary executables under the source directory, regenerates the coverage and candidate tables, checks the support histogram, reconstructs all six selected matrices, schedules, permutations and rotations, and compares the projected counts and the length-126 surviving order table. The primary circuit verification is separate from this search replay.
