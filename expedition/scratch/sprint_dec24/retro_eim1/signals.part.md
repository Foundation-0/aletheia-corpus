## Four further checks against the primary artifacts

### Ring and kiss incidence

RAW 1506–1526 warns that the records can be incomplete. The 136 pair records in `eim1_opus56_analysis/eim1_page_payload_extract.json` give 71 ring edges, 33 kiss edges and 26 shared edges. Multiplicity is discarded for this particular test. RAW 3471–3487 also records the lead's schedule. Its 21 of 44 encounters cover all 16 possible partners. Remove that entire star. Of 120 remaining pairs, 60 have rings, 17 have kisses and 15 have both.

Under uniformly placed kiss edges with the same number of edges, the upper tail for overlap $j$ on $N$ pairs with $K$ rings and $s$ kiss edges is
$$
\sum_{i=j}^s\binom Ki\binom{N-K}{s-i}\bigg/\binom Ns
$$
by choosing inside and outside edges. This gives $1063045933965141/2989262529030334370$ overall and $1036585/1901757117$ after removing the lead. Each had one exceedance or tie among 999 random placements.

**Stronger control.** Fix every labeled ring edge, remove the lead and preserve each remaining person's kiss degree exactly. For a residual ordered degree list $\mathbf d$, take the first vertex $v$, choose $d_v$ positive-degree later vertices $A$ and delete $v$. Subtract one from the chosen entries. Give this branch the weight $z^{u(v,A)}$, with $u$ counting chosen edges absent from the ring graph. Sum the weighted child polynomials, with empty list giving 1 and impossible choices giving zero. Every simple graph has exactly one branch sequence by exposing its first neighborhood, proving the recurrence. One isolated vertex can be omitted. The other degrees are one 4, five 3s, six 2s and three 1s.

At $z=1$ the count is 111,177,746,400. The sum through degree two is 30,624,465. Thus the exact one-sided tail is **$2041631/7411849760$**. Uniform unranking by subtree size yielded 0 of 99 additional draws, with the exact count taking precedence. This describes a recorded overlap under specified conditional nulls. It gives no independence model for the collection process and no evidence that the different Popper poem pairing test E70 should be revised.

### Darwin's two routes

The announced strings in RAW 2108 were specified after the grid in RAW 2100. Compare them with columns $p_i,7-p_i$ in each row $i=0,\dots,7$, where $p$ ranges over the 40,320 permutations. The identity is the sole maximizer at 15 of 16 glyphs. The first row lacks 穿, so a perfect score is impossible. This test allows an arbitrary column transversal and its reflection, which is an explicit route family.

For independently permuted rows, each target position pair has 56 ordered source choices. Multiply the eight polynomials
$$
\prod_{i=0}^7\ \sum_{j\ne k} z^{[s_{ij}=a_i]+[s_{ik}=b_i]} .
$$
Dividing coefficient 15 by $56^8$ gives $1/1727094849536$ for the fixed route. A union bound multiplies this by at most $8!$ if choosing the best such pair of routes. The fixed-route random control scored 15 in 0 of 999 draws. This is a reconstruction check with supplied targets, **not a discovery p-value for verse**. There is no preregistered lexicon of other verses here. E62's one-character difference remains.

### Game precision and balance

RAW 474 and the paragraph beginning “A rhythm game” report 44 uniform bits over eleven characters and a best benchmark of 34.5 bits. Under independent per-position uniform menus $m_i$ only $\prod m_i=2^{44}$ follows. For example $16^{11}=8\cdot32\cdot16^9$. Equal menus force 16, while the complete 384-token sampler vocabulary would give a different cost. Real menus and the checkpoint sequence are not supplied by this game description. The timetable integer in RAW 3479 has no declared time unit. Keep E66 conditional.

For E63's independent fair mask null the probability of the **whole** announced schedule in RAW 3524–3526 is
$$
\left[\binom{2s}{s}4^{-s}\right]^{93} 2^{-4s},\qquad N=2s\ge2 .
$$
Independence gives the product, and successive central factors have ratio $(2s+1)/(2s+2)<1$. The maximum $2^{-97}$ occurs for two voices. If the all-on and all-off ending is fixed by design, the two-voice probability becomes $2^{-93}$. Balance alone does not identify a generating algorithm.

### Exact raster controls for E20

Parse 129 rows of 20 Unicode Braille cells directly, finding 1,038 set bits. The integer code counts are 7,737 and 6,867. At fixed weight the space size is $\binom{20640}{1038}$, whose ceiling log is 5,931. Put $a(N,j,k)=1-\binom{N-j}k/\binom Nk$. Under a uniform weight-$k$ placement this is the probability that a fixed $j$-set is occupied, by counting choices avoiding it. Thus the two **population** means of the two-level length are
$$
129+2580a(20640,160,1038)+20640a(20640,8,1038),
\qquad
129+20\#\{t:k_t>0\}+160\sum_t a(160,8,k_t),
$$
where $k_t$ is the row total. This follows by summing activity indicators. In that order they lie in $[9689.81,9689.82)$ and $[8468.98,8468.99)$. E20 reports earlier sample means. The fresh 99 within-row shuffles gave minimum 8,257. Their purpose is to keep the row activity profile fixed. No null makes the gap itself evidence of a hidden message.

## Why these results transfer, and where they stop

The concrete synthesis is a calculation with **observation maps**. It makes a falsifiable prediction about what one extra observable will buy. For a finite hidden set, observation $o$ and refinement $r$, put edges between different histories with equal $o$. A second record is lossless precisely if it properly colors these cliques. More specifically each $o$-fiber splits into pieces indexed by $r$, and the exact maximum label count after refinement is the largest piece. The old count is the sum of the pieces inside that fiber. This is a direct partition identity. It explains the zero residual for joint dot and magnitude, the four survivors of the two additional contacts, and the multiplicities $1,2,4$ on Lear's first ambiguous shell. A different graph, with edges between **neighboring** received words, prices error detection in Q7. Conflating the two graphs would predict that decodability alone gives noise protection, contradicted by the vow.

There is also a literal shared counting operator. Replacing every composition part $j$ by the unary gap $0^{j-1}1$ identifies round-robin beat boundaries with a timeout language. Replacing that part by $1^{j-1}0$ gives the consecutive-duration clock letters. The same sequence series $1/(1-\sum_{j=1}^b z^j)$ counts them by cost. The inverse clock also has a **boundary phase**, which the series forgets. Splitting the late branch at fixed golden scale in the Q1 control is an explicit obstruction to inferring periodicity from coding capacity. Likewise $2\log_2\varphi$ in Q5 is forced by the reset polynomial. It gives no evidence for authors choosing a common signature.

| Object | T1 · separate implementation from capacity | T2 · change representation or null | T3 · invert the question | T4 · stopping certificate |
|---|---|---|---|---|
| Vow | Require six symbols only in the range-aware decoder | Recount digit-line crossings by actual physical flips | Reassign tag strings by modular sum | Convex line occupancy bound attained in every direction |
| Lear | Bitwise parity is an explicit model | Slice convolution, sign transform, permuted order | Use boxes to recover adjacency and syndromes to count alternatives | Distance, complementary faces and a colliding pair at span six |
| Daughter | Stored biases are rounded and the UI restarts | Dyadic enclosures, two separate tag nulls, small graph determinants | Infer least scale, then quotient folded embeddings and memory histories | Minimal integer interval, exact rank and trace identity. Path law remains unobserved |
| Pairs and poem | Separate recorded events from latent intention | Fix lead, degrees or row multisets | Count all completions with a score budget | Exact finite tails in the stated families only |
| Raster | A finite shuffle average has sampling error | Uniform positions versus within-row choices | Count complements of the occupied sets | Exact expectations, no causal conclusion |

The investigations start from the observable requested by the text, replace a failed assumption by an explicit control, and stop at a constructive decoder, a sharp witness or an identified missing measurement. The game menus, underlying mask, actual film grid and rollout paths remain unobserved. New data could decide those questions. Another decimal coincidence could not.
