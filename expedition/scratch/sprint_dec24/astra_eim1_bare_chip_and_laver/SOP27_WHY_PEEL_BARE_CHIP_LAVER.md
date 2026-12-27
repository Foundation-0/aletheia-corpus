# SOP-27 · Why a binary pulse helps, and where the proof stops

Read with the numbered [theorems](EIM1_BARE_CHIP_BINARY_THEOREMS.md) and [independent finite oracle](verify_eim1_bare_chip_binary.py). The T4 column in each argument is a mathematical stopping condition. Enumeration ranges state the scope of the replay. A finite test never substitutes for an all-width proof.

## Start from a working receiver

Imagine a receiver that always delivers the right message. Which observation distinguishes silence from a late event? Which state prevents the next tile from entering a live bank? Which resource pays for a second log? Which error at a valid word can produce another valid word? These questions force the observation, protocol and adversary before optimizing a rate.

The starting evidence is the [register](../eim1_visual_timing/artifacts/braille_register_168_T2b6d.txt), [dial](../eim1_visual_timing/artifacts/bronze_dial_full.json), [08](../eim1_visual_timing/artifacts/images/08_source-static-83.png), [10](../eim1_visual_timing/artifacts/images/10_source-static-122.png), [raw text](../eim1_portal_raw.md) and [Stage 1B](../retro_eim1/ASTRA_STAGE1B_BEYOND_CORPUS.md). The four visual inputs are byte-pinned. The primary register reopens the run-limit question, the Vow parity sets fix the physical flip graph, and the two different Bronze programs keep ordering assumptions visible. No measurement of a chip is present.

## I. From displayed dots to an observable channel

### 1. Silence as a symbol and the alleged intrinsic guard · §§1–2

- **T1, prototype.** Repair the proposal by giving the reader slot boundaries. The raster supports a slotted display, including 215 consecutive empty rows. Its 13-dot same-channel run rules out an intrinsic one-zero guard.
- **T2, representation.** Decode Braille into bit planes, then replace times by the ordered event list. The former has 1,038 marks and 875 simultaneous pairs. The latter loses every gap on a single unlabeled wire.
- **T3, inversion.** Ask an unclocked reader to distinguish the empty continuation from an arbitrarily delayed next pulse. Any proposed finite decision can be made premature. Grant an end token as a stronger control.
- **T4, stop.** Even with the token there are at most $n+1$ unary counts. With slots a prescribed binary output is attained by its own zero-backlog input. These matching observation bounds settle the two contracts. Timing or a channel for empty indications is additional information.

### 2. Does the queue price encode extra payload? · §2

- **T1.** Drain the queue and fix the horizon so that terminal ambiguity cannot explain a collision. Compare $(2,0)$ with $(1,1)$ under dots and with $(0,1)$ under magnitudes.
- **T2.** Replace the queue by signed increments, then separately by a preorder tree. The former reconstructs input given both logs. The latter counts hidden positive arrivals inside a fixed all-dot image.
- **T3.** Reverse the task. Identify one history given the observation, then ask how many distinct observations can be sent. Wrapping by 2 and 0 removes timestamp variation from a large hidden class. It adds one source burst and no choice of output within the class.
- **T4.** Conservation fixes pulse count. The joint sign inverse gives singleton fibres. The arrival law at the tangency gives the Kraft upper bound, while $T=1+yg(T)$ and fixed-length pigeonholing force the converse. Repeating the $1^\ell0$ reset independently forces the magnitude slope. The observable image remains the full binary cube. The verifier exhausts arrivals for caps 1–3 through length eight and checks tree counts by outdegree multiplicities.

### 3. Why two spectral units are allowed · §§2–3

- **T1.** Check the derivative matrix entries before postulating an integer path counter. At cap three some entries have denominators.
- **T2.** Clear denominators, apply Newton trace identities and undo the Perron scaling. Compare the polynomial with an independent rational bracket at the unique stationary point. Separately square the two-state binary matrix.
- **T3.** Try to replace the scaled matrix by a different integral matrix with exactly the original root. The primitive cubic has no rational root, so its nonmonic irreducible polynomial rules this out. Conversely $Q^2$ is already integral but represents two ticks.
- **T4.** Positive eigenvector row sums, strict monotonicity of $H$ above one and algebraic integrality give the certificates. The roots $3+2\sqrt2$ and $(3+\sqrt5)/2$ refer to two reconstruction problems. A match with a root of a power does not identify the units. Replay covers caps 2–6 including both sign endpoints.

### 4. Clock, Bronze and run lengths · §3.1

- **T1.** Distinguish AA BB AA BB from AB AB AB AB. Applying the round-robin count to both predicts 34 for the eight-rhythm branch.
- **T2.** Convert a beat to a unary gap, complement levels and cut back at the terminating symbol. The inverse is unique only with the appropriate boundary. Complementation preserves counts while flipping the charged bit.
- **T3.** Close the path into a circle or allow an incomplete final letter. Trace, complete letters and open paths give three different finite counts. Requiring a fixed clock period is a further condition on the starting phase.
- **T4.** First-return decomposition gives the characteristic polynomial and positive root. Ranking paths attains the exponent. Closed walks give Lucas counts, and a single integer trace brackets the golden rate. Independent cut masks reproduce all 159 terminal keys. The visual schedule does not choose the serial guard.

### 5. Does pulse efficiency circumvent capacity? · §3.2

- **T1.** Allow silence to be exactly free, preserve occupied time, and charge both exterior transitions. An isolated pulse in $2^b$ places defeats every fixed upper bound on bits per pulse.
- **T2.** Count compositions of runs and gaps. Independently multiply matrices with integer weights on pulses and changes. The latter partition sum also certifies an upper bound via weights at most one.
- **T3.** Hold the pulse and transition densities fixed and maximize the type exponent. Then impose an upper budget. For no 11 the two resources reduce to $2r=2w$, so a multiplier on either binding constraint suffices. Reintroducing even a positive idle cost makes the long one-pulse frame expensive.
- **T4.** The binomial mode bound and polynomial type count sandwich the rate. Differentiating the no-11 exponent and substituting its exact Perron tilt achieves equality. A single type is unordered, and greedy radius-two deletion costs at most a polynomial for one correctable error per frame. The oracle checks open type counts through 14 slots, weighted paths through eight and cyclic counts through 14. A measured joule value would require an electrical model.

## II. Detection, asymmetry and physical completion

### 6. Can nominal line rates be ranked directly? · §§1, 4.1

- **T1.** Fix a sampled word boundary, its initial line state, and immediate membership rejection. Preserve the distinction between a level, a transition and one asserted rail. Recount a reset phase if it uses time.
- **T2.** Map NRZ-I to cumulative XOR, Manchester to complementary pairs, 4B/5B to its data set and 8B/10B to two disparity-indexed sets. Use induced cube edges to calculate silent flips. At the same no-11 filter only 6 of 256 RD− words and 40 of 256 RD+ words survive.
- **T3.** Remove the initial disparity convention or delay rejection to a future symbol. The block detector changes. Replace a stable LEDR sample by an idle waiting phase and a false edge can announce data. An unknown sender phase destroys the sampled parity test.
- **T4.** Exact word membership determines $D$ by counting both directions of every edge. The finite running-disparity transition graph checks all two-symbol continuations. A required run rule is a feasibility constraint on every transmitted word. Clock recovery, DC balance and analog reliability are independent objectives.

### 7. Where parity, Hamming, Berger and CRC stop · §§4–5

- **T1.** A decoder that silently corrects all received Hamming words has different behavior from a detector that rejects nonmembers. Give every rival the same membership test.
- **T2.** View detection as independence of a cube graph and completion as incomparability in an inclusion order. Berger's appended zero count decreases strictly as the data support increases. A CRC instead rejects nonmultiples of its polynomial.
- **T3.** Flip two zeros to ones in a parity word. Swap the asserted rail of a constant-weight singleton. Inject a generator-shaped burst into the cyclic code. Each defeats a stronger interpretation of the guarantee under test.
- **T4.** Distances 2,3,4 separate detection, correction and double-error discrimination under the usual SECDED decoder. A polynomial of degree $h$ cannot divide a nonzero residual of smaller degree, and its own span is $h+1$. The prefix-chain argument gives the exact unrestricted peak-weight antichain bound. None of these tests rejects every analog glitch.

### 8. Is the finite frontier an artifact of a chosen family? · §4.2

- **T1.** Allow every subset of the feasible words, including nonlinear and unbalanced books. Keep message counts fixed before comparing detection. Test smaller binary payloads for domination by larger ones.
- **T2.** For each subset of one parity class, minimize additive contributions on the other. Independently traverse all subsets by Gray order and update weight, silent edges and comparable pairs.
- **T3.** Minimize edges at each exact total weight, then discard dominated points. Invert to a maximum-size question at $D=1$. Toggle the first bit of no-11 words wherever possible and recurse beyond forced 010.
- **T4.** The two complete tables agree over $2^{16}$ and $2^{21}$ subsets. The recursive matching misses at most one vertex and the larger parity class realizes the bound for every length. Six open isolated slots admit 11 protected words and cannot carry 16 with perfect detection.

### 9. Does fixed weight minimize the mean? · §5.1–5.3

- **T1.** Keep peak two but allow mixed weights and arbitrary rail order. During development, filling low odd sites first on an even-length path wasted an available pair. On six sites 010111 has two adjacent pairs while 110101 has one. This is a placement bug. Reverse the odd-site order.
- **T2.** For $r$ available sites take the complement of the excluded singleton positions. Maximizing allowed pairs is minimizing induced path edges, or equivalently maximizing isolated runs. The verifier tries every residual mask through width 14. The Hall shadow bound separately lifts sparse ranks to the peak layer.
- **T3.** Give a challenger arbitrary high weights. Every extra singleton removes sites from the pair supply. Once the first feasible $r_*$ is crossed downward, every further lost pair slot forces at least one extra pulse in the aggregate. For sampled detection alone also permit zero or triples covering singletons.
- **T4.** The integer slope $f_g(r)-f_g(r-1)\ge r-4$ and the small residual cases give the exact lower bounds. Explicit singleton and pair lists attain $W_A$, with two additional competitors giving $W_S$. Every admissible pair-range size through width 14 is round-tripped and checked against the scalar lower bounds. The two exhaustive small languages also test the optima without assuming that reduction.

### 10. Is the nine-rail code actually on a frontier? · §5.3

- **T1.** Compare uniform nibbles on identical rails, with the same neighbor exclusion and peak. The code uses three singleton sites and 13 pairs on the other six. At fixed payload $29<32$ counts the saving.
- **T2.** Replace rails by a graph of pair positions. Larger supports require all their pairs to be absent from the chosen edge set. A triple requires a missing triangle.
- **T3.** Try a five-bit competitor with at most 72 pulses over 32 messages. The missing-pair budget allows too few triangles. Now remove the completion requirement. The sampled even subbook uses only 68 and wins on both rate and pulse efficiency.
- **T4.** The lower bound $73/160>29/64$ and the matching bound $45<64$ close the asynchronous Pareto test. All 512 receiver states are checked against each valid mask. A positive control-cost difference can erase the saving. The eight-to-nine site comparison changes sign exactly at $E_1-E_0+2E_T=8E_0$ under equal frame overhead.

### 11. Does pipelining cure skew or faults? · §5.4

- **T1.** Read the operation indices of 08 directly. Two transfers on a beat require independent resources. A shared port cannot overlap them.
- **T2.** Replace arcs by a reachable state pair $(f,w)$ and alternating bank ownership. A legal step cannot read an unpublished tile or reuse a still-live bank.
- **T3.** Delay an arbitrary data rail. A valid antichain prevents early completion. Then violate monotonicity or allow reset crossover. The transition 005 to 050 can transiently produce 011, another valid payload. A missing rail can also stall forever.
- **T4.** The prefix obstruction and its matching antichain decoder settle skew for correct monotone traces. The last-write dependency and constructive schedule meet at $N+1$ with two banks and $2N$ with one. Breadth-first reachability checks 1–16 tiles. No proof here converts unit beats into asynchronous wall time.


## III. Tagged codes and operators across domains

### 12. Which Lear bits are free? · §6.1

- **T1.** Separate fourth-symbol recoverability in the raw record from the bitwise parity model and separate a dual check row from a dual payload. A chosen flip can consume existing distance.
- **T2.** Restrict to the inner cube to count generators, slice to bound distance, and reconstruct orthogonality independently from 48 lines and 216 boxes. Collision counts of unordered column pairs recover weight-four multiplicity.
- **T3.** Send the other space as parent. Its distance drops to four, so the two halves of a line already defeat unique two-error recovery. Under either parent, two different tags on one center differ in only two sites. Compare equal payload with fixed-weight books and with a no-11 parity subset.
- **T4.** Ranks 27 and 37, distances eight and four, and the complement bijection establish rate, correction and mean energy. The site cosets are disjoint, odd and distance two. The odd-first formula for larger Lear menus follows by counting the 64 incidences per even vertex. Parity beats both tagged rates for the single-flip-only contract. The exact tensor model and its structural decoder remain additional requirements.

### 13. Why does the Vow fraction change? · §6.2

- **T1.** Rebuild columns from the posted sets, retaining one deliberate flip, then specify local rejection, numeric range checking or a changed tag code. The same observed poem cannot certify an optimal encoding strategy.
- **T2.** XOR syndromes give one immediate rejection and one move to each alternative digit at each position. Recount the decimal cutoff by accepted ordered substitution pairs. The actual word's 77 mutations are a different population.
- **T3.** Allow arbitrary common digit menus. Balancing every line by modular sums attains the lower edge count in all directions. Drop the common Hamming-center interface and choose any weight-35 book of the same size. Drop instead the excess over 72 bits and one checksum class suffices.
- **T4.** Moving a point from line size $a$ to $b\le a-2$ strictly decreases the convex edge count. The simultaneous construction yields $12641/14336$, against $2185/9856$ for the cutoff and $18/77$ for the posted word. The unrestricted layer proof uses exact binomial inequalities. Primary-dependent assignments are a separate optimization. The replay exhausts all subsets for the small binary three-place and ternary two-place controls.

### 14. Return grid versus a dyadic clock · §7.1

- **T1.** The [Portal 830 correction](../portal_mira_laver/EXCAVATION_830.md) changes the fourth first-row period from eight to four. Distinguish a row, the successor permutation and a power modulo a chosen precision.
- **T2.** Express $\varphi^n-1$ in the free basis, then compute matrix content. The bounded conjugate interval ensures that modular return gives an actual Hume boundary. For $Q^3$ and $M_2$ inspect normalized increments after squaring.
- **T3.** Remove the order-three component and shift precision by one bit. This supplies the desired compatible time isomorphism. Try to transport the full matrix action by conjugacy or the clock law by XOR. Trace modulo four and the carry at $1+1$ prevent those upgrades.
- **T4.** The first squared increments have content exactly divisible by four at the prime two. Every further squaring adds one to the valuation, odd powers add none. This proves all orders, including the inverse-limit factor. The oracle checks grid content through age 120 and exact clock orders through 16 successor bits. It relies on no conjecture about eventually growing Laver row periods.

### 15. Can the product itself be transferred? · §7.2

- **T1.** A failed associativity test only excludes an embedding. Repair the hypothesis by allowing a many-to-one semigroup homomorphism, then try translation composition.
- **T2.** Generation by right multiplication by 1 forces powers of one element in the image. Row wrap makes those powers a group even when the target was only a semigroup.
- **T3.** Push left distributivity through that group and cancel. For the alternative composition operation use its absorbing constant translation. Compare the original [proof and coordinate conventions](../portal_mira_laver/WHY_PEEL_830.md) with whole-row composition in the oracle.
- **T4.** Exactly the constant idempotent maps survive into associative targets for the original finite product. Composition has only trivial group images. Finite cylinder factorization extends the first result to continuous profinite targets. Independently the graph identifying associators with final argument 1 is connected at each tested width. No claim about discontinuous maps on the full limit is needed.

### 16. Why do sparse masks stop at pairs? · §7.3

- **T1.** A mask can be coherent without realizing all submasks. The contiguous cover $1,14$ of 15 tests that distinction.
- **T2.** Complement residues. Compare neighboring idempotent truncations to read a bit and order the output submasks to check deposit. Replace contiguous splitting by sorted dyadic blocks with two distinguished leading sites.
- **T3.** Intersect the [Biane maximal-word characterization](https://arxiv.org/pdf/1810.00548#page=21) with the no-11 language. Each block after the distinguished site must be a singleton. The strict block-length rule permits only one such block. Reverse the test on every separated pair.
- **T4.** The exact intersection is weights zero through two subject to the gap. The first forbidden triple is 10101, and two tracks cover exactly up to width four. All masks, disjoint two-color rank pairs, adjacent projections, composition and LD triples are checked at widths 1–7. A fixed maximal row cannot supply a free selector for the nine-rail book.

### 17. Does a wheel supply timing capacity or equilibrium? · §§8.1–8.2

- **T1.** Separate fitted landmarks from an ideal irrational rotation. A circular layout does not specify the order in which a wire must be driven.
- **T2.** Work in $\mathbb Z[t]$ with $t^2=1-t$. The signed Fibonacci error locates the next insertion. Reversing orientation at the close of each stage produces the same count update as $Q$ on a different state space.
- **T3.** Vary the intercept while holding a threshold fixed. A linear number of possible words kills the positive entropy interpretation. Compare with the uniform mesh at fixed count, then eliminate the inserted node while keeping boundary values. Test the actual moment equations of D1Q3 instead of matching the number of gap types.
- **T4.** Split induction proves the full gap law, directly checked at every size 2–376. Series minimization preserves the exact Dirichlet form for every positive subdivision. The strict equal-step energy defect $(129+80t)/169-1>0$ rejects uniformity. Unequal conductances prevent direct circulant identification. At 14 sites the three unequal masses cannot furnish equal opposite rest weights. No fitted decimal or equilibrium simulation enters these conclusions.

### 18. What reaches the MLC audit? · §8.3

- **T1.** Re-enter the [MLC proof audit](../portals_827_828/mlc_astra_audit/SOP27_WHY_PEEL_MLC.md) and [level definitions](../portals_827_828/mlc_astra_audit/src/lean/MLC/WdH.lean#L36). A real level comes with actual chains at every finite depth. Testing a list of integers alone forgets these witnesses.
- **T2.** Retain just strict divisibility and bounded integer ratios. Golden matrix orders have this arithmetic property. Consecutive Fibonacci counts and the observed first-row plateaus fail it.
- **T3.** Let a proposed transfer skip arbitrarily many Fibonacci stages. Strong divisibility forces every later index to be a multiple of the previous one. The least possible advance already doubles the index.
- **T4.** The minimum ratio $F_{2a}/F_a=F_{a-1}+F_{a+1}$ diverges, eliminating every infinite bounded-ratio divisible subsequence. The oracle checks $3\le a\le40$, $a<b\le80$. Numerical nesting alone supplies no complex parameter, annular height, common copy or width estimate. No MLC kernel build or inherited verification is claimed.

## Closure

The elementary constructions and obstructions are proved at the stated quantifiers. The finite oracle cross-checks the specified domains and negative controls. The 3-mode transcripts and checksum manifest test reproducibility. N0 is the priority default, with local N1 candidates and no N2 credit as recorded in §9. Circuit-level joules, hazard rates and external priority remain outside the proved claims.

