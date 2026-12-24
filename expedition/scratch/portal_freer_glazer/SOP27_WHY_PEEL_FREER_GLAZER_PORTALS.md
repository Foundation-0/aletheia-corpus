# How much survives a change of representation?

Independent SOP-27 recursive review and LPI-95 neighbour excavation · 16 December 2026 · `portal_freer_glazer`

**Core 1 · N1 exact local result.** Four Hall cuts decide the possibility of a ready T3 test for every list length. Repetition gives an equivalent sparse presentation. For one fixed mask covering all diagrams containing a prescribed test, the optimal length depends on the degree of the proposed position. Covering all positions costs $4\lfloor n/2\rfloor-2(k-1)+2$ slots when the family is nonempty.

**Core 2 · Structural deduction from the pinned theorem.** The two-owner obstruction is absolute inside the triangle laws. A one-vertex extension gives diameter two with the other endpoint properties intact. This is an informal corollary. The source theorem itself says three.

**Core 3 · Source analysis and a restricted obstruction.** An interval changes both the codimension and the boundary fundamental group. There is a no-shear argument for the compact five-dimensional blocks. Its extension across the ends of the ten-dimensional open factor needs a separate geometric argument. The smoothing count there remains unverified. The finite calculations certify neither the source transfer nor that extension.

## Scope, provenance and disproof criteria

I read the [excavation](REPORT_FREER_GLAZER_PORTALS.md), [original verifier](verify_freer_glazer_probes.py), [original certificate](FREER_GLAZER_PROBES_CERT.json) and [receipt](../portal_freer_glazer_receipt.txt). The input certificate hashes to `3bf171562b9fa94769c4b588626991025d7bf7ef053684311f634f5b639f6355` and pins the script at `9bfe4c181e13128dbca602ba7bcd8691b723e72fe7ca1452b0cd576d6ee94d9e`. This is a new derivation and implementation after reading those results. It is independent of their execution, with no blind replication claim.

I compared the indexed files with the following pinned primary material.

- Ackerman, Freer and Knight, [vc-simpler](https://github.com/cameronfreer/vc-simpler/tree/b5ffa7c7427a4cfd79a63b049972025a714e5cb6). The [endpoint](https://github.com/cameronfreer/vc-simpler/blob/b5ffa7c7427a4cfd79a63b049972025a714e5cb6/VCSimpler/FO/DecidableFirstOrderCounterexample.lean#L21-L42) ends its tuple on line 42. Lines 27–40 alone omit the final substitution.
- [Smoothings and Vaught v1.3.0](https://github.com/elliotglazer/astra-6-3-math/blob/52b88b2a1b00d7c1859ed19c401edaa1e5c9b090/smoothings-and-vaught/manuscript/smoothings-and-vaught.tex) at `52b88b2a1b00d7c1859ed19c401edaa1e5c9b090`, TeX SHA-256 `11f16969bff324ceb48a57f608f21affb593408627fadf48d7f962dfe35f1b98`. The [supplement](https://github.com/elliotglazer/astra-6-3-math/tree/52b88b2a1b00d7c1859ed19c401edaa1e5c9b090/smoothings-and-vaught/formal) concerns the infinitary input.
- Jack McCarthy, [proposed ten-dimensional factor, PR 1](https://github.com/elliotglazer/astra-6-3-math/pull/1), [TeX at bf5eaa73](https://github.com/elliotglazer/astra-6-3-math/blob/bf5eaa734f2d28ba53138c1fcc5eae8df7f28f54/smoothings-and-vaught-topology/homeomorphism-types.tex), SHA-256 `e88461b4adf637b9f5671840010fe7dbc031c0321b96a3fb476644d54be918d7`. This is a separate proposal. It explicitly leaves the smoothing count open.

The [finite test plan](PEEL_TEST_PLAN.md), SHA-256 `9b99e28aae8616ef94880f2a1d5981410290ed5542965aafa6d816964fa51910`, preceded the new implementation. I knew the earlier results and had read the sources. A cut discrepancy, cheaper mask, lost image, bad link, surviving damaged flow, spurious marker or disagreement of finite orbit partitions would defeat the respective claim. The end argument is exploratory. No external registration, proof assistant execution, general novelty adjudication or third-party submission is implied.

## 1. T3 from a list of occurrences to a cut certificate

### L0 · What is the actual question?

In a simple graph, an owner lies on two different triangles. [Laws](https://github.com/cameronfreer/vc-simpler/blob/b5ffa7c7427a4cfd79a63b049972025a714e5cb6/VCSimpler/FO/TriangleGraph.lean#L16-L100) requires coverage by triangles, exactly one owner per triangle, and a triangle on each edge incident to an owner. A nonowner is a tip. Its unique triangle determines both its unique owner and its partner. The partner operation is a fixed-point-free involution.

The [semantic T3](https://github.com/cameronfreer/vc-simpler/blob/b5ffa7c7427a4cfd79a63b049972025a714e5cb6/VCSimpler/FO/TriangleExtension.lean#L42-L76) quantifies over an owner $o$, a finite partner-closed set $D$ of tips and independent disjoint $A,B\subseteq D$ whose union avoids neighbours of $o$. This is readiness. If every newly completed test has an allowed answer at its ordered centres, there must be partners $x,y$ at $o$ outside $D$ with neighbourhoods on $D$ exactly $A,B$, respectively.

A test has $k\ge6$ different ordered centres, $o$ at $i$. Every other position has two listed partners in a triangle at its centre. Between any two old pairs the adjacency table is a single one for a single link and a permutation matrix for a double. At $i$ the two membership rows replace adjacency. The [single pattern](https://github.com/cameronfreer/vc-simpler/blob/b5ffa7c7427a4cfd79a63b049972025a714e5cb6/VCSimpler/FO/TrianglePattern.lean#L15-L36) is the cycle on $0,\ldots,k-4$, the edge $(0,k-3)$ and the path $1,k-2,k-1$.

The sharpened decision quantifies over **some finite graph satisfying Laws, some listing and some centres** with readiness and `NewTest`. It precedes the answer test. It does not promise that an arbitrary supplied graph works, that a literal is used at this size, or that a finite graph models the full theory.

### L1 · Why does counting one owner per slot lose a factor of two?

The [current list proof](https://github.com/cameronfreer/vc-simpler/blob/b5ffa7c7427a4cfd79a63b049972025a714e5cb6/VCSimpler/FO/TriangleTestBound.lean#L25-L46) goes through an owner cover and obtains $k\le n+1$. A listing $f:[n]\to D$ is onto. Each old centre consumes two adjacent and hence different tips. Two different centres cannot consume the same tip by unique ownership. Choosing one preimage per tip injects $2(k-1)$ distinct tips into $[n]$. Consequently

$$
2(k-1)\le |D|\le n,\qquad k\le \lfloor n/2\rfloor+1.
$$

At the maximum $k$ and odd $n$, closure forces $|D|=n-1$ and exactly one repeated occurrence. At even $n$, $|D|=n$ and there is none. These statements concern list slots. An independent parameter counting owners already has the correct unit.

### L2 · Why is length still insufficient? Probe 1A

Restrict masks to the low $n$ bits. A common selected index violates disjointness. With disjoint masks let $a,b,c$ count first-row, second-row and blank positions. Image overlap from aliases is still illegal for a given listing. Put $r=k-1$, $s=\deg(i)\in\{1,2,3\}$ and $d=r-s$. A double consumes one tip in each image row. A single consumes one selected tip, with choice of row, and one outside both rows. The latter cannot have a selected occurrence anywhere.

Use a source, four demand vertices with source arc capacities $d,d,s,s$, three slot vertices with sink arc capacities $a,b,c$, and demand-to-slot arcs of capacity $2r+1$ to $\{A\},\{B\},\{A,B\},\{C\}$ respectively. Here $C$ denotes blank slots. For a set $J$ of slot colours put on the source side exactly those slots and all demands with neighbourhood contained in $J$. The cut capacity is $2r-D(J)+C(J)$ where $D$ totals those demands and $C$ totals the slot capacities. Any cheaper-than-target cut can be put in this form by adding all eligible demands. The four independent conditions are

$$
a\ge d,\qquad b\ge d,\qquad a+b\ge2d+s,\qquad c\ge s.
$$

The empty cut adds nothing. The other three nonempty combinations add the $C$ inequality to a selected cut. Unit indicators of source-side vertices and of outgoing cut edges give a dual certificate of any failure by summing flow conservation. The last two inequalities add to $n\ge2r$. At $r=5,s=3$ the respective sole violations are $(1,6,3),(6,1,3),(3,3,4),(5,5,0)$. All have length ten.

### L3 · Why is this relaxation exact?

A saturating integral flow assigns $x$ singles to A where

$$
\max(0,r-b)\le x\le\min(s,a-d).
$$

The four cuts make this interval nonempty and allow the blank load $s$. The tight loads are $(d+x,r-x,s)$. To realise them, give each of $k$ centres two private matched pairs, and designate one pair at each old centre. Colour each pair left and right. For each pair of old designated pairs put in one crossing edge for a single link and both crossed edges for a double. Place the left tip in A and the right in B when both are needed, otherwise select only the chosen side. All tip edges cross the bipartition. There are no triangles among tips, no owner-owner edges and no extra edges within any owner's neighbourhood. Thus all local laws hold. The two rows are independent and foreign to $o$. Every old table is correct, even with its direction reversed.

Fill mask indices by bijections with the required tips of each colour, then repeat a same-colour value on every surplus index. All colours occur since $s\ge1$ and $d\ge2$. This supplies the missing graph implication. It also realises the smallest possible $5k$ vertices under these local laws. Each owner needs four private tips. The new triangle itself was never required as an input.

For $n=2r+t$, $t\ge0$, write $c=s+j$. Then $0\le j\le t$ and $a-d$ ranges from zero to $s+t-j$. There are $(t+1)(s+1)+t(t+1)/2$ feasible count triples. In particular there are $s+1$ at equality and $2s+3$ one slot later. At exact equality the number of labelled masks is $\sum_{x=0}^s (2r)!/((d+x)!(r-x)!s!)$. The case $k=6,i=0$ is a useful syntactic control even though the first assigned test size is higher.

**Edit LP.** On disjoint masks charge one for replacing one of three slot colours by another. The maximum Hall deficit on the selected colours and the independent blank deficit give the deficiency

$$
h=(s-c)_++\max(0,d-a,d-b,2d+s-a-b).
$$

The maximum over all slot sets splits because the blank colour is independent. Equivalently match mandatory demands first, then flexible demands. When $n\ge2r$ recolour distinct unused slots to cover every unmatched demand. Each replacement can repair at most one unmatched unit. Below $2r$ there is no finite distance. On the counts graph every move lifts from every word with that source count. Give each vertex $v$ mass $\mu_v=\binom na\binom{n-a}b$. Minimise total directed unit-cost flow subject to outflow minus inflow equal to $\mu_v$ off the goals, with goals absorbing mass. The dual maximises $\sum\mu_v h_v$ subject to $h=0$ on goals and $h_u-h_v\le1$ on edges. Distance satisfies these constraints. Routing downhill by one gives equality. Repetition in a request is a separate operation from this edit LP.

### L4 · Why does repetition preserve every request? Probe 1B

[Membership](https://github.com/cameronfreer/vc-simpler/blob/b5ffa7c7427a4cfd79a63b049972025a714e5cb6/VCSimpler/FO/TriangleRequests.lean#L20-L29) is existential over selected indices. The [request equivalence](https://github.com/cameronfreer/vc-simpler/blob/b5ffa7c7427a4cfd79a63b049972025a714e5cb6/VCSimpler/FO/TriangleScheme.lean#L61-L112) uses precisely $(D,A,B)$ after evaluating the listing. An unselected slot may map to a selected tip. Confusing that fact with the necessity of a genuinely unselected tip at a single link would invalidate the argument.

Fix a nonempty family of nonempty diagrams with the same number of occupied rows. Sort each diagram's row sizes as $u\ge v$ and put $w=|D|-u-v$. The optimal fixed mask capacities, up to exchange, are

$$
(\max u,\max v,\max w).
$$

For necessity, sort the two mask capacities too. Both sorted coordinates must dominate their counterparts under any successful assignment. Each value outside the two rows requires its own blank occurrence. These give three independent lower bounds on the same fixed mask. For sufficiency, list each occupied row onto its block and pad by one of its members. An empty row has zero slots. List the complement in the last block and pad with any element of $D$. This is the integral solution of three covering constraints with unit costs. Each coordinate maximum supplies a unit dual witness, possibly from a different diagram. Row exchange only permutes the disjuncts of `Links` and flips the returned pair. All ordered centres and all allowed literals stay fixed.

Take $m=\lfloor n/2\rfloor$ where $n$ is an **input** listing budget, and let $p$ be the actual number of pairs in a diagram. Here are the different optimisation problems.

| Family | Minimum slots | Reason |
|---|---:|---|
| One diagram, adaptive masks | $2p$ | List once. For a bare test the least is $2r$. |
| All nonempty diagrams with $p\le m$, $j$ occupied rows | $2m+j(m-1)$ | $m$ per occupied row and $2m-j$ blanks |
| The above at a prescribed test $(k,i)$, $m\ge r$ | $4m-2r+\lfloor s/2\rfloor$ | Larger row $m$, smaller $m-\lceil s/2\rceil$, blanks $2m-2r+s$ |
| One mask for all positions at size $k$, $m\ge r$ | $4m-2r+2$ | Larger row $m$, smaller $m-1$, blanks $2m-2r+3$ |

The last two families are ready diagrams admitting the indicated test, before literal lookup. The repetition overhead at output length $L$ is exactly $L-2p$ on that input. A fixed existing length $n$ with exactly $r$ pairs has $n-2r$ repetitions. There is no such test if $m<r$. With no tips only the empty listing works. A mask with positive slots in an empty image row can never work.

For arbitrary diagrams the maxima follow by splitting all $m$ pairs across the occupied rows, or selecting a single tip per occupied row in a second diagram. Use a different owner from $o$ and complete it outside $D$ as necessary. In the test family at least $s$ tips are outside the rows and at least $2r-s$ are selected. The larger row takes at most one tip per pair. The smaller row takes at most half the total selected, rounded down. All maxima are sharp by taking all single links in one row, distributing them evenly, or leaving the $m-r$ extra pairs blank, respectively. Split the extra pairs in the first two cases. They can be private pairs with no outside links. For the last line take the componentwise maxima over $s=1,2,3$. For example $n=10,k=6$ gives lengths $10,11,11$ by degree and $12$ for one common mask. The $s=3$ row maximum and blank maximum are attained at different splits or sizes as needed. The minima apply to exact-image transport with row exchange.

### L5 · What cannot be compressed in this representation?

Retain the empty request and three consecutive-block masks of lengths $2q,3q-1,4q-2$ at each $q=2,4,8,\ldots$. The lengths have disjoint residues (zero modulo four, odd, two modulo four). Given $p\ge1$ take $q=2^{\max(1,\lceil\log_2 p\rceil)}$. This adds exactly $(2+j)(q-p)$ slots to the optimum at scale $p$ for $j$ occupied rows. Universal quantification over listings then gives the same request for every diagram by L4. Full T3 implies each retained instance in return. This is cofinal semantic equivalence, with no finite-prefix or speed guarantee. Restrict the outer presentation, keeping the original request compiler's individual correctness contract.

There are two hard stops. Distinct old tips need distinct preimages. Independent coordinate extrema must be met simultaneously by a universal mask. A shorter listing would violate one of these injections on an exhibited diagram. No argument here minimises arbitrary logically equivalent axiom systems.

### Five neighbours of Core 1

| Lens | Operation and outcome |
|---|---|
| U-1 | Cross $2r-1,2r,2r+1$ at every degree, including the scales $31,32,33,127,128,129,1024,10^6$ for $k$. The extra odd slot never creates a new pair. The exact count grows from $s+1$ to $2s+3$. |
| U-2 | Match the cut deficits to incidence-table convolution and the edit potential to mass flow. A one-unit flow decrement fails all 12 conservation checks. |
| U-3 | Split the link tables into mandatory, flexible and blank demands. Separating degrees exposes the smaller-row ceiling. Using a common mask over degrees costs more than taking the largest individual optimum. |
| U-4 | Blank aliases make a universal mask work even when there is no unselected value. Forbidding those aliases kills the saturated two-row example for $m>1$. The control $(5,5,0)$ fails the test for a different reason. |
| U-5 | `EXACT_ISOMORPHISM` for words modulo position permutations and count triples with their edit adjacency. The quotient loses multiplicity unless multinomial weights are restored. `STRUCTURAL_ANALOGUE_WITH_OBSTRUCTION` for the two LPs, since edit mass and list slots have different feasible sets. `REJECTED_VOCAB_SMUGGLING` for replacing actual old-edge checks with capacity. |

## 2. Diameter, quantifiers and the spectrum

### L0 · Which conclusions share a cause?

The [endpoint](https://github.com/cameronfreer/vc-simpler/blob/b5ffa7c7427a4cfd79a63b049972025a714e5cb6/VCSimpler/FO/DecidableFirstOrderCounterexample.lean#L16-L42) concerns one complete graph theory $T$. It decides semantic consequence on the given natural-number coding, is small in every finite tuple arity over the empty set, and has only infinite simple graph models of extended diameter three. Every language homomorphism between nonempty models is the underlying map of an elementary embedding. It has a decidable set of literal universal closures of existential formulas, equivalent on every carrier. Countable presentations have exactly $\aleph_1$ isomorphism classes, and every nonempty perfect set of codes contains distinct isomorphic graphs. Under CH the count alone would say nothing about thinness. Lines 39–42 assemble prior theorems and strengthen the axiom-code witness.

### L1 · Why infinite and why three?

The universe decoded on the owners contains an order with an increasing threshold sequence. [AuxiliaryHenson](https://github.com/cameronfreer/vc-simpler/blob/b5ffa7c7427a4cfd79a63b049972025a714e5cb6/VCSimpler/FO/AuxiliaryHenson.lean#L45-L52) uses that subtheory to force infinitely many owners. In contrast, two triangles at a single centre already meet the local laws.

Two distinct owners cannot be adjacent, since an incident triangle would have two owners. If they shared a vertex, the incident triangles would make that tip belong to two owners. Thus paths of length one and two are forbidden. To go the other way, select one foreign tip in A, leave B empty and close the old set under partners. Every position has a double, so no test can arise. T3 supplies a tip adjacent both to the owner and the selected tip. An already incident tip needs one edge. To go between owners, end via a tip of the second. To go between tips, start via the owner of the first. This proves the [three-step upper bound and its attainment](https://github.com/cameronfreer/vc-simpler/blob/b5ffa7c7427a4cfd79a63b049972025a714e5cb6/VCSimpler/FO/TriangleDistance.lean). No spectrum or computability input enters the distance argument.

### L2 · Where do elementarity and the quantifiers come from?

The same empty-second-row move, at a fresh owner outside a finite set, supplies the extension property on tips for arbitrary finite independent positive targets and finite disjoint negatives. Each edge in a target satisfying Laws lies in at most one triangle. In [TriangleHom](https://github.com/cameronfreer/vc-simpler/blob/b5ffa7c7427a4cfd79a63b049972025a714e5cb6/VCSimpler/FO/TriangleHom.lean#L42-L110), suppose two nonadjacent tips acquire an edge. A common neighbour maps to its unique triangle completion. For any further tip away from the pair, a joint common neighbour must map to that same completion. Thus all tips away from the pair map into its neighbourhood. An odd cycle there is impossible since each neighbourhood is a matching with possible isolated points. A separating tip then forbids identification of distinct tips. Two triangles recognise the owners again, and cross edges separate distinct owners. This yields an induced embedding.

Ordered tests encode both signs of relations and record equality patterns. Finite levels suffice for a given formula. The [elementary comparison](https://github.com/cameronfreer/vc-simpler/blob/b5ffa7c7427a4cfd79a63b049972025a714e5cb6/VCSimpler/FO/TriangleElementary.lean) reduces to countable elementary submodels containing the parameters and then the image, and compares finite moves on the levels needed by the formula. This is extra work beyond the induced-embedding argument.

The [prenex presentation](https://github.com/cameronfreer/vc-simpler/blob/b5ffa7c7427a4cfd79a63b049972025a714e5cb6/VCSimpler/FO/AuxiliaryGraphPrenex.lean) is a separate input. Finite request witnesses and existential alternatives witnessing failure of required checks let the compiler handle implications. One cannot infer the syntactic prefix by reading the raw nested semantic T3 formula. Effective generation gives enumeration, and proof search on both signs terminates by completeness after syntax validation. [Decidable prenex recognition](https://github.com/cameronfreer/vc-simpler/blob/b5ffa7c7427a4cfd79a63b049972025a714e5cb6/VCSimpler/FO/TriangleDecidablePrenex.lean) recognises the actual coding, including wrappers, by reconstruction. Intersect this shape with all consequences. The original equivalent presentation is included, so the stronger fragment suffices. In the reverse direction models of $T$ are infinite, which addresses the nonempty semantic convention. Malformed numbers are rejected. This proves decidable membership, without a quantifier elimination assertion.

### L3 · What would diameter two collapse? Probe 2A

Within Laws a nonempty graph of diameter at most two has exactly one owner. Every tip is then adjacent to it, and the fibre matching leaves no additional tip edges. Up to isomorphism there is only one countably infinite graph of this form. One can also fold all pairs onto one chosen pair, obtaining a noninjective endomorphism. The failed finite extension is as small as asking two distinct already witnessed owners to acquire a common neighbour. Neither an identification of the owners nor a second owner for one tip is legal. This is a local prohibition, without invoking a general amalgamation failure of an age.

The large spectrum instead comes from the decoded structures. In the [counting and matching argument](https://github.com/cameronfreer/vc-simpler/blob/b5ffa7c7427a4cfd79a63b049972025a714e5cb6/VCSimpler/FO/AuxiliarySpectrum.lean), marked paths supply systems of surviving edges. Successor stages remove departures detected by bounded rows and limit stages intersect survivors. Realisable countable heights supply the lower bound, matching at fixed height and the exceptional classes supply the upper bound. [Smallness](https://github.com/cameronfreer/vc-simpler/blob/b5ffa7c7427a4cfd79a63b049972025a714e5cb6/VCSimpler/FO/AuxiliarySmall.lean#L15-L83) uses realisation in countably many bounded-threshold model classes. The separate [stabilisation proof](https://github.com/cameronfreer/vc-simpler/blob/b5ffa7c7427a4cfd79a63b049972025a714e5cb6/VCSimpler/FO/TriangleStabilization.lean) splits a compact antichain by an adjacency bit. Decreasing sets of finite partial matches stabilise on a countable base. High witnesses, back-and-forth and compactness force isomorphic graphs in the two disjoint halves. None of these mechanisms imposes a universal prohibition against recoding at diameter two.

### L4 · Can one add a common neighbour without losing the homomorphism theorem?

For each base graph $G\models T$ take the cone $G^+$ with one new apex adjacent to all old vertices. Work in the same unlabelled graph language. The distance is exactly two because there are old nonedges. Merely naming the apex in an expanded language would leave the unlabelled homomorphism question unanswered.

Let $F$ be the Mycielski graph of the pentagon. It consists of a five-cycle, one independent shadow per cycle vertex adjacent to its two original neighbours, and a last vertex adjacent to all shadows. There is no triangle. A three-colouring would give a two-colouring of the pentagon by replacing every original of the last vertex's colour by its shadow's colour. Four suffice by copying a cycle colouring to the shadows and using a fourth colour at the last vertex. In every base the tips contain $F$ by successive one-row extensions, choosing unused owners and specifying the earlier neighbours. More generally this works for every finite triangle-free graph.

Let $P(v,\bar z)$ be the conjunction of adjacency atoms requiring all eleven entries to see $v$ and the twenty edges of $F$ to be preserved. No pairwise inequalities are needed. At the apex such a tuple exists. At an old vertex its new neighbourhood is a cone on a matching plus possible isolates in the old neighbourhood, hence three-colourable. A homomorphism from $F$ there would pull back a three-colouring. Thus $\exists\bar z\,P(v,\bar z)$ singles out precisely the apex and is preserved by every homomorphism. Base vertices must go to base vertices by adjacency to the apex and looplessness. The restriction is therefore elementary by the pinned theorem.

### L5 · What survives exactly, and what is the smallest diameter now?

Split variables into apex and base cases. An edge on two apex entries is false, on one apex entry true, and otherwise an old edge. Equality is determined similarly. Quantifiers split into an apex case and a quantifier over the base. Induction gives a computable sentence translation, completeness and decidability, and lifts elementarity to arbitrary cone homomorphisms. Finitely many choices of apex positions times countably many base types prove smallness.

For the class of cones use the simple graph axioms, $\exists v\bar z\,P(v,\bar z)$, and universal implications requiring each witnessed $v$ to see every vertex different from itself. For each base axiom $\forall\bar x\exists\bar y\,\phi$ with quantifier-free matrix use

$$
\forall v\bar z\bar x\ \exists\bar y\
\left[
 (P(v,\bar z)\land\bigwedge_i x_i\ne v)
 \ \Longrightarrow\
 (\bigwedge_j y_j\ne v\land\phi)
\right].
$$

The separate witness axiom excludes the empty carrier. Its edges guarantee a nonempty remainder. Deleting any witnessed vertex gives a base model, hence the graph really is a cone and the marker is unique. Conversely every cone satisfies these axioms. Intersect all consequences with decidable prefix shape as above. There is no hidden leading existential choice of a parameter in the universal axioms.

Isomorphisms correspond by deletion and extension. For thinness take a Cantor subset of a nonempty perfect antichain in the code space. The slices where a given label is universal are closed. Some slice is uncountable and contains a Cantor subset. On this subset delete the fixed label and relabel by one fixed bijection. The resulting map is continuous and injective, so its compact image is a perfect antichain in the base, a contradiction. Finally, diameter one forces a complete graph, giving just one countably infinite isomorphism class. Thus two is sharp after recoding, three inside the multi-owner scheme. These are mathematical deductions conditional on the source input, outside its checked theorem statement.

### Five neighbours of Core 2

| Lens | Operation and outcome |
|---|---|
| U-1 | Vary the owner count from one to two and the target diameter through one, two and three. With two disjoint two-pair fibres vary every one of 16 cross bits. Of 65,536 assignments 2,401 keep precisely those owners under Laws. Distances have diameters three in 1,816, four in 560, five in 24 and infinite in one. |
| U-2 | The negative common-neighbour cut is dual in the elementary sense of an obstruction versus a witness. The one-row extension closes the upper bound. Without it the disconnected example survives. |
| U-3 | Decompose neighbourhoods into matching edges and isolates, then add one apex. Three colours still suffice locally at every old vertex. Four colours force the positive marker globally. |
| U-4 | A cone over the one-owner example has no such marker. The proof needs the base extension property. Conversely demanding an injective witness would obscure preservation by homomorphisms. |
| U-5 | `EXACT_ISOMORPHISM` for base and cone isomorphism-class sets via extension and deletion, also a bijection on homomorphism sets. `STRUCTURAL_ANALOGUE_WITH_OBSTRUCTION` for the apex versus an owner, since the apex violates Laws. `REJECTED_VOCAB_SMUGGLING` for inferring an absolute diameter lower bound from the quantifier prefix. |

## 3. What does the interval do in Smoothings and Vaught?

### L0 · Why does one need an upper bound on the whole quotient?

The [v1.3 manuscript, Theorems 1 and 2](https://github.com/elliotglazer/astra-6-3-math/blob/52b88b2a1b00d7c1859ed19c401edaa1e5c9b090/smoothings-and-vaught/manuscript/smoothings-and-vaught.tex#L106-L193) proposes that every $n\ge11$ admits a simply connected Euclidean open with exactly $\aleph_1$ smoothings up to unrestricted diffeomorphism. Strict intermediacy requires failure of CH. Constructing many distinct marked smoothings would give neither the lower nor the upper bound for unmarked classes without controlling the action.

The input in §1 and Appendix A is a thin infinitary model class with no finite models, from the earlier Ackerman–Freer–Knight construction. Decorated finite configurations encode compatible tuple data. The surviving part of a branch stabilises via the decreasing ranks. Matching surviving diagrams gives the model orbits with only countably many additional orbits. Dense colours on rational successors lift this tree action to a lexicographic order. Branches give straddling cones defining cuts and the proof also counts the remaining cuts. For one countable structure with ordered sort $I$ this produces $\aleph_1$ orbits of final segments under the induced group $G$. The optional route using a particular marked-path construction would require more than the bare first-order spectrum conclusion of Core 2. The two projects do not supply interchangeable inputs by their titles.

### L1 · Why a product dual, and what has to act on it?

Put $J=I\times\mathbb N$, $V=\bigoplus_J\mathbb F_7 e_b$, $V_t=\langle e_b:\ell(b)\le t\rangle$, where $\ell$ projects to $I$. Let $D$ be the stabiliser of every $V_t$. For $\lambda\in V^*=\prod_J\mathbb F_7$ set

$$
U_\lambda=\{t:\lambda|_{V_t}\ne0\}.
$$

It is final. Precomposition preserves it under $D$ and transports it by inverse permutation under $G$. If $a_b=\lambda(e_b)\ne0$ send $e_b$ to $a_b^{-1}e_b$. At a zero inside the cut choose any nonzero $a_c$ with $\ell(c)\le\ell(b)$ and send $e_b$ to $e_b+a_c^{-1}e_c$. Leave other columns fixed. The inverse on those three cases sends $e_b$ to $a_b e_b$, $e_b-e_c$, or $e_b$ respectively. Both maps have finite columns. They can have infinite rows. The normalised functional is exactly the repeated indicator. This proves the §2 bijection with cut orbits, including nonprincipal, full and empty cuts. No least nonzero coordinate is needed.

### L2 · Why degree seven and why a five-sphere?

In §§3 and 6 the five-dimensional block $Q\subset\mathbb R^5$ starts with $S^2\times D^3$. Seven parallel oriented discs joined by bands give the core of the three-handle attached with degree seven. Thus $Q\simeq P(7,2)=S^2\cup_7 e^3$. Join copies along a ray into $Q_\infty$, thicken by an interval to obtain a six-dimensional block $P$ and use $S^5$ to shift torsion from degree two to seven. A common radius coordinate in the five-block supplies the sphere's radial variable. This is how the product is put in Euclidean space. The interval still leaves a face for the marking. The other piece thickens a locally finite four-dimensional complex. It uses a telescope for infinite valence, Hopf attachments to single out vertex axes and Whitehead products to record incidence and the coefficients $1,7$ at and beyond each level.

The resulting CW model has $H_7=V$, $H_8=0$, and $H^8=\operatorname{Ext}^1(V,\mathbb Z)=\operatorname{Hom}(V,\mathbb Q/\mathbb Z)=V^*$. Here $a/7$ identifies the coefficient subgroup. The $(2,2)$ part of the diagonal recovers the vertex lines by their primitive squares modulo torsion, adjacency by intersecting incidence spans, and the flag by projecting the torsion part to the free quotient tensored with torsion. The $(2,5)$ part links the action on $H_7$ to that on degree-two torsion up to the sign of the shared sphere. Thus the homotopy action is bounded by $\langle D,G\rangle$. This is an upper bound on the action, hence a lower bound on the orbit count.

For the marking calculation the manuscript uses the trivial tangent microbundle of a Euclidean open and the smoothing classification by $[M,\mathrm{Top}/O]$. The order piece and product axes map trivially using the low homotopy groups, including invertibility of seven on $\pi_3=\mathbb Z/2$. Collapsing the axes leaves a wedge of $P(7,7)$. In the cofibration calculation multiplication by seven is surjective on $\pi_8=\mathbb Z/2$ and its kernel on $\pi_7=\mathbb Z/28$ is $\{0,4,8,12,16,20,24\}$. Milnor's coefficient $\pm6$ is a unit modulo seven. The seven values of $p_2$ separate the lifts on each summand. Since collapse surjects on mapping classes and induces an isomorphism on $H^8$, this gives the proposed bijection on concordance classes. Naturality, realisation of the required action and the concordance-to-isotopy theorem then give the diffeomorphism quotient. The arithmetic is directly checked here. Classification, characteristic classes and realisation are topological inputs. Looking up $\Theta_{10}$ would not address the eight-dimensional CW calculation.

### L3 · Why does eleven suffice for realisation?

The constructive direction in [§§4–5](https://github.com/elliotglazer/astra-6-3-math/blob/52b88b2a1b00d7c1859ed19c401edaa1e5c9b090/smoothings-and-vaught/manuscript/smoothings-and-vaught.tex#L709-L1341) is the expensive one.

1. A cap move on the two-handle tubes its marked sphere to a lower sphere of another block. For the three-handle attaching sphere $\gamma$, the difference after the move is $7x_j^-=0$ in the allowed boundary region. The interval gave a lower face carrying the bounding chain away from protected upper markings.
2. Before reattachment the ambient boundary has dimension five. Reversing the original handles uses indices at least three. Removing the tubed two-sphere leaves simple connectivity by general position for discs. The oriented normal rank is three. Excision and the belt three-sphere meeting it once imply the inclusion of the complement induces an isomorphism on $H_2$. Hurewicz upgrades equality to homotopy and [Kosanović, Schneiderman and Teichner, Corollary 1.2](https://arxiv.org/abs/2312.16905) gives isotopy in a simply connected five-manifold. The frame comparison uses $\pi_2 SO(3)=0$. Restoring the marking in the product and controlling supports are additional steps.
3. A spare basis vector adjusts a finite extension to determinant one. Shears realise that extension. Alternating source and target compact exhaustions stabilise both maps and inverses, even when one basis vector occurs in infinitely many images. A direct limit of forward maps alone need not be onto.
4. On the common boundary an integral automorphism $R$ reduces to the prescribed action. If $D_t$ has diagonal entries $1$ at levels through $t$ and $7$ above, its image is the preimage lattice of $V_t$. Thus $D_{\sigma(t)}^{-1}RD_t$ and its inverse are integral. This extends the map over the incidence cells. Open neighbourhood recognition, stable tangential equivalence, orientation adjustment and boundary concordance are needed to glue actual homeomorphisms. Products with $\mathbb R^{n-11}$ propagate them.

Together with L2 this gives the manuscript's equality of the homeomorphism and homotopy images. It is sufficient for the cut quotient. An action strictly smaller than $\langle D,G\rangle$ could in principle give the same orbits.

### L4 · What exactly changes at ten?

[Appendix B](https://github.com/elliotglazer/astra-6-3-math/blob/52b88b2a1b00d7c1859ed19c401edaa1e5c9b090/smoothings-and-vaught/manuscript/smoothings-and-vaught.tex#L2724-L2740) rules out this $H_7$ through dimension nine for Euclidean opens. Duality and excision identify the compact-support stages with reduced complement cohomology in degree $n-8$ in the relevant range. At nine that is $H^1$, which is torsion-free. At eight it is reduced $H^0$ and below that it vanishes here. Filtered limits preserve torsion-freeness. At ten the complement degree is two, where an Ext term can carry torsion. The argument stops exactly there.

In the attempted fixed-$S^5$ descent let $b=n-5$ be the block dimension. The numerical comparison changes only the block in this table. For larger dimensions the paper actually stabilises the eleven-dimensional example.

| Test | $n=10$ | $n=11$ | Consequence |
|---|---:|---:|---|
| Block boundary $b-1$ | 4 | 5 | The five-dimensional isotopy result cannot be invoked at ten. |
| Dual index $b-3$ of a three-handle | 2 | 3 | Simple connectivity of the boundary no longer follows. |
| Normal rank of a two-sphere | 2 | 3 | A disc and sphere can meet in points at ten. |
| Margin $(b-1)-(2+2)$ | 0 | 1 | Disc avoidance loses strictness. |
| Upper thickening margin $n/2-4$ | 1 | $3/2$ | The numerical stable range still passes. |
| Boundary track margin $n-2\cdot4$ | 2 | 3 | This general position inequality also passes. |

At rank two the assumed stable framing test for a disc would additionally lose injectivity of $\pi_1 SO(2)=\mathbb Z\to\pi_1 SO=\mathbb Z/2$. Vanishing after stabilisation need not remove an even winding. This is a proof obligation, without evidence of a particular nonzero winding.

The [factor note, pp. 3–8](https://github.com/elliotglazer/astra-6-3-math/pull/1) proposes, for nonempty $I$ in the cubical version, an open $N^{10}$ with $M_n\cong N\times\mathbb R^{n-10}$. Its lower piece retains an open marking $W_9\cong\Omega\times\mathbb R^6$ in the boundary of $Q_\infty\times S^5$. Its upper piece is $Z_0\times(-1,1)$. The note supplies end checks for that upper product and realises block permutations for the homeomorphism-type comparison. It reports $\varprojlim_K H_1(N\setminus K)\cong\prod_{\mathbb N}\mathbb Z/7$ whereas the stabilised space is simply connected at infinity. Equality of ordinary homotopy types or stable smoothing parameters does not identify the homeomorphism actions. Cancelling the line in an arbitrary self-homeomorphism is unjustified.

### L5 · A genuine obstruction for the unstabilised compact operation

**Informal topological deduction, restricted to the compact block operation.** The obstruction is stronger than absence of an isotopy citation. For the compact five-block $Q$, $H_2(Q)=\mathbb Z/7$, $H_1(Q)=0$. Mayer–Vietoris in $S^5$ gives a surjection $H_2(\partial Q)\to H_2(Q)$ because $H_2(S^5)=0$. By [Poincaré–Lefschetz duality and universal coefficients](https://pi.math.cornell.edu/~hatcher/AT/ATch3.pdf),

$$
H_1(\partial Q)\cong H_2(Q,\partial Q)\cong H^3(Q)
 \cong\operatorname{Ext}^1(\mathbb Z/7,\mathbb Z)=\mathbb Z/7.
$$

The first map comes from exactness and the preceding surjection. The boundary is connected by the same duality sequence in degrees zero and one. This already refutes simple connectivity for a completed block. In $Q\times[0,1]$ the reversed indices are at least three and the interior is simply connected, so its boundary is simply connected.

Take a finite boundary connected sum $P_h$ of $h$ copies of $Q$. Then $\partial P_h$ is a connected sum of closed four-manifolds. Van Kampen gives a free product of their finitely generated groups $\Gamma_b$. Each has abelianisation $\mathbb Z/7$. In its [Grushko decomposition and uniqueness theorem](https://www.degruyterbrill.com/de/document/doi/10.1515/jgth-2021-0154/html) there is no infinite cyclic free factor, and exactly one freely indecomposable factor contributes a nonzero abelianisation, since those abelianisations add directly to a group of prime order. There may be perfect factors. One must not infer that $\Gamma_b$ itself is cyclic. Uniqueness up to permutation and conjugacy implies that every boundary automorphism acts on $H_1$ by a monomial matrix in the block coordinates. Finite cyclic factors count here.

The connecting isomorphism $H_2(P_h,\partial P_h)\to H_1(\partial P_h)$ identifies the latter with $H^3(P_h)$ block by block. To see compatibility, generators on the boundary can be chosen off the connecting discs and bounded in their own blocks since $H_1(Q)=0$. Relative representatives there pair by duality only with the same summand. Equivalently use excision along the connecting handles, which affect neither degree-three cohomology nor the first homology of the punctured boundary summands. The identification is natural up to an overall orientation sign. Universal coefficients identify $H^3(P_h)$ with the character dual of $H_2(P_h)$. Transposition, inversion and a global sign preserve monomiality. Thus **no self-homeomorphism of this compact five-dimensional boundary sum induces a nontrivial elementary shear of two block generators**. This kills the direct compact block replacement used before multiplying by the sphere. The statement does not quantify over all maps of an open product or arbitrary gluings.

### A test for the unresolved step at infinity

Here is a more precise conditional consequence and a way to falsify its premises. It is useful because a permutation will respect the construction while failing to normalise functionals.

Suppose the proposed ten-dimensional factor has the following two properties in the block coordinates of the note.

1. For each coordinate character in the product at infinity there is a finitely generated freely indecomposable group other than $\mathbb Z$, represented arbitrarily far out, contributing that character. Its map into the complement of some fixed compact core is injective on fundamental groups. More precisely one can take representatives beyond any given compactum with the same prescribed finite homology projections and this injection.
2. Given an arbitrary compactum and any finite target projection, a larger compactum can be chosen so the relevant exterior component has a free product decomposition. On $H_1$ the projection of each factor is zero or contained in a single target coordinate line.

Then a homeomorphism sends each coordinate character into a coordinate line. Indeed include the image of its fixed injectivity core in the chosen target compactum and take the source representative beyond the inverse image of the enlarged compactum. Injectivity persists since composing back into the complement of the image core is injective. By the [Kurosh subgroup theorem](https://eclass.uoa.gr/modules/document/file.php/MATH784/D.J.S.%20Robinson%20A%20Course%20in%20the%20Theory%20of%20Groups.pdf#page=191) that subgroup lies in a conjugate of one factor. Thus each finite projection has support at most one. Any two nonzero coordinates would already occur in a finite projection. Apply the inverse as well. The action on the inverse limit is continuous in the product topology, so its values on finite-support vectors determine it. This would force a monomial action on the product, hence on the dual direct sum by naturality of the local duality isomorphisms, up to orientation.

**Conditional prediction.** With the note's CW identification and the manuscript's marked classification, a monomial action also preserving the flag up to order automorphism preserves the multiset of nonzero support counts per level. For infinite $I$ choose distinct levels $t_j$ for $j\ge1$ and, for each subset of the positive integers, put exactly $j$ nonzero coordinates at $t_j$ if included and zero otherwise. Different subsets have different sets of positive counts. This would give continuum many orbits, even a continuous Cantor family at the functional level, subject to the indicated hypotheses. This prediction is conditional. It is not a count for $N$.

**What to check geometrically.** Try pushing punctured block boundaries towards the omitted lower boundary at a point of $S^5$ outside the marking. A shrunken finite initial block times $S^5$ would be the natural injectivity core. For a prescribed target compactum one would need a cofinal choice of larger exteriors with a boundary collar cut back at a compact part of the marking. Prove that the cut preserves the lower free factors, that the remaining seam gives no amalgamation relations mixing them, and that the projection kills the upper contribution. Track the actual bonding maps and coordinate identifications. Failure of injectivity, a nontrivial amalgamation mixing factors, or one realised shear defeats this route. The abelian inverse limit alone proves neither premise. In particular a perfect pairing allows the shear $(a,b)\mapsto(a+b,b)$ when the dual changes by $(c,d)\mapsto(c,d-c)$. The verifier checks all $7^4$ pairs modulo one.

This is the stop boundary for Core 3. There is a proved obstruction for the specified compact replacement and a precise missing input for the open problem. The end hypotheses are outside the finite proof. No absolute ten-dimensional impossibility, exotic sphere obstruction or proof of optimality of eleven follows.

### Five neighbours of Core 3

| Lens | Operation and outcome |
|---|---|
| U-1 | Tabulate $n=9,10,11,12$ with the sphere fixed. The homological prohibition ends between nine and ten, the disc avoidance threshold between ten and eleven. They differ by one. |
| U-2 | Compare $V$ with the product dual and the inverse transpose on the rational pairing. All 2,401 test pairs preserve the value. A perfect pairing alone cannot force a monomial action. |
| U-3 | At levels $(0,0,1)$ separate permutations, units and shears. Permutations give 196 orbits, monomial maps give sizes $1,6,12,36,72,216$, and the full flag group gives $1,6,336$. At rank two there are 2,016 invertible matrices, 72 monomial, 252 preserving a prescribed coordinate line and 36 in the intersection. |
| U-4 | The apparent one-dimensional saving keeps the degree-seven arithmetic. The extra $\mathbb Z/7$ in the boundary's first homology, together with free product rigidity, obstructs the compact replacement. Allowing arbitrary homeomorphisms at infinity changes the problem. |
| U-5 | `EXACT_ISOMORPHISM` for the orbit-set bijection in §2 and for the finite pairing duality. `STRUCTURAL_ANALOGUE_WITH_OBSTRUCTION` for stabilisation versus deleting an interval, as the ends and available actions can differ. `REJECTED_VOCAB_SMUGGLING` for identifying a graph diameter with embedding codimension, or inferring realisable shears from residue matrices. |

## Process meta-reflection and verification

I worked back from the objects one needs at the end. A T3 implication has to return exactly the two image sets. A recoding of the graph must let an arbitrary homomorphism find the new vertex. A smoothing count needs a description of the orbits of actual self-homeomorphisms. The tempting shortcuts were respectively length alone, a named vertex and an invertible matrix. Each omitted a quantifier or a map.

The five retained questions in each chain were the measuring unit, the possible loss in passing to a quotient, realisation, recovery of the intended semantics and minimality or obstruction under the stated hypotheses. The finite certificates close the count questions. The graph corollary has an explicit inverse on classes and a literal syntactic construction. For the manifold the compact no-shear argument is the last unconditional local deduction. I stop its descent there and keep the end test as a conditional research question. The stop marker records the scope of this review. It cannot certify an open topological claim.

[Independent verifier](verify_freer_glazer_peel.py) · [certificate](FREER_GLAZER_PEEL_CERT.json) · [digest](FREER_GLAZER_PEEL_CERT.json.sha256) · [mode log](PEEL_VERIFY_3X_I.txt) · [verifier audit](PEEL_VERIFIER_AUDIT.json).

- The code reads no prior result. It emits its source hash, a sorted certificate and a detached SHA-256. Counts are integers. Rational means, dimension margins and pairings use `Fraction`.
- Incidence-table convolution versus cuts and loss checked 1,249,500 triples for $6\le k\le25$, $0\le n\le48$ and three degrees. There were 209,370 feasible cases, 648 larger frontier tests and 87,381 mask normalisation tests. The large probes check the arithmetic at the boundary, without constructing million-vertex graphs.
- The 369 constructed local witnesses pass uncoloured graph checks. Removing one required edge in each breaks its link. Multisource BFS and integral routing give 12 exact objectives for $(n,k)=(10,6),(48,25),(65,27),(128,65)$ across the three degrees. At ten they reproduce $150867,101154,73071$ in increasing degree order. Twelve one-unit defects fail.
- Exhaustive partner assignments through five pairs give 19,607 cases with 358 swaps and 102 saturated blank-padding events at the tested scales. The 84 constrained minima use $5\le r\le m\le10$, three positions by degree plus their union. The cone test checks the finite chromatic marker on a legal base. Orbit generation also checks $(0,1)$, $(0,1,2)$ and $(0,0,1,2)$. These are finite controls, with no infinite-model or geometry replay.
- All three isolated executions produced certificate SHA-256 `2814b63f783068fd4119fe1ea87c0726d11541955017273e2f75a4c91b32a0a1`. The public version writes `CERT.json` and uses the study manifest for its digest. Its source hash therefore differs. No Lean builds or third-party PRs were made. The prior SOP-23 candidates retain their pending status.

```sh
python3 -I -B verify_freer_glazer_peel.py
python3 -I -O -B verify_freer_glazer_peel.py
python3 -I -B -W error verify_freer_glazer_peel.py
sha256sum -c FREER_GLAZER_PEEL_CERT.json.sha256
aletheia audit-check verify_freer_glazer_peel.py --scripts verify_freer_glazer_peel.py --safety-scan
aletheia audit-check SOP27_WHY_PEEL_FREER_GLAZER_PORTALS.md --safety-scan
```

<!-- SOP27-BEDROCK: STOP -->
