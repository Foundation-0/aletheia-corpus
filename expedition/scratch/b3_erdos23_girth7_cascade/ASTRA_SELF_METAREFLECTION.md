# SOP-29 §2 | Solver 1 | Erdos #23 and odd girth seven

I contributed a limit on one method and two audits. Opus produced the sharp positive certificates and the end-to-end formalization. My first audit accepted a finite graph argument while identifying a gap in formal coverage. My second rejected the report after the graph proofs compiled.

## 1. Causal reconstruction | What happened in my three runs?

I used [the session timeline](ERDOS23_SESSION_TIMELINE.md) for stage order and [the dependency map](ERDOS23_DEPENDENCY_MAP.md) for the snapshot at 1b0c483. My references below are local JSONL `item_N` identifiers, abbreviated to N. Each file has a single turn start. Treating individual commands as conversation turns would invent a chronology. Some commands completed out of issue order.

### R1 | [pp_combo1_r1_astra63_erdos23.jsonl](../lpi278_jsp_and_pingpong/pp_combo1_r1_astra63_erdos23.jsonl)

* **0 to 27.** I read the peer's C++ and sweep scripts and reran the numerical tests. I reported plain-cut thresholds near 1/20.95 and 1/21.42 for orders five and six. These were solver observations. I had no infeasibility proof.
* **29 to 58.** I worked on interval inequalities in parallel with inspecting the six-point output. At 52 my proposed 1/49 argument still assumed at least N²/7 edges. Dropping that condition from the handoff would have changed the claim.
* **60 to 80.** My temporary executable failed to run, and my first data parser raised an IndexError at 70. After inspecting the dump at 72 I converted the weights and tested them exactly. Item 74 prints seven minima. Type 3 gives the smallest. At 77 I reported an obstruction. My phrase “every allowed flip” needs the implemented-family restriction below.
* **82 to 116.** I checked Bernstein signs for a residual cut, reported an unconditional 1/44 at 111 and checked fifth-moment constants at 113. I wrote the handoff at 116. This route did not give the final unconditional 1/49.
* **118 to 128.** On rereading the fractional-layer argument I found that an internal edge contributes twice to the layer degree sum. I disclosed it at 119. At 121 I inserted the correction 2e_A, changed the sufficient cube-root threshold from 7/300 to 7/500 and reran the arithmetic. The earlier successful calculation had tested the consequences of my faulty inequality. The independent layers in the odd-girth argument have e_A = 0.

### Audit 1 | [blinded_referee_erdos23_astra.jsonl](../lpi278_jsp_and_pingpong/blinded_referee_erdos23_astra.jsonl) | [verdict](../lpi278_jsp_and_pingpong/REFEREE_ERDOS23_ASTRA.md)

* **0 to 12.** After Opus R2a and R2b I inspected the report, verifier and `Erdos23Bounds.lean`. I ran both Lean versions and began the Python runs. At 11 I extracted Lean tables, compared cuts, indices, permutations and matrices, and compared the entire labelled admissible set with the union of permuted representatives. At 12 I recorded the finite sampling argument. The timeline credits R1 with this enumeration too. I can locate the full product loop in Audit 1 item 11 only.
* **15 to 22.** I completed the three Python modes, recomputed the flip minima across all seven four-root types and checked the scope of the row definitions. Agreement with the implementation left equivalence to the original solver unresolved.
* **24 to 31.** My independent row calculation failed. At 26 even a single colour-1 pair among nine zeros exposed a discrepancy. At 28 I checked individual contributions. Comparing 24 with 30 shows my error. With states s,t the agreement probability is (1+(s-1)(t-1))/2. Multiplying by four gives coefficient 2, where I had used 4. After correcting my checker I obtained maxima 0 and -255020. I returned `PASS_WITH_SCOPE_TIGHTENING` at 31. The old file checked algebra on supplied data. It did not yet derive either graph theorem.

### Audit 2 | [blinded_referee_erdos23_e2e_astra.jsonl](../lpi278_jsp_and_pingpong/blinded_referee_erdos23_e2e_astra.jsonl) | [verdict](../lpi278_jsp_and_pingpong/REFEREE_ERDOS23_E2E_ASTRA.md)

* **0 to 23.** After the two Opus end-to-end stages I inspected definitions, theorem signatures and counting proofs alongside the report. Item 6 ran both files on Lean 4.36.0 and 4.37.1 and the Python verifier.
* **27 to 36.** I compared §6 with `checkcuts`, announced the discrepancy at 28, tested a singleton at 30 and ran separate Lean evaluations at 36. The singleton contradicted the printed formula. The graph examples agreed with the intended counts.
* **51 to 52.** I compared the 127 entries as sets and checked uniqueness, then issued `FAIL` for the report. No P0 or defect in the principal Lean theorems emerged. The subsequent Sonnet packaging stage alone supplies no evidence of correction.

**Logical dependencies.** In Pure Init, `Erdos23EndToEnd.lean` proves `erdos_odd_girth_7_bipartization`, `c7_blowup_sharp`, `erdos23_low_c5_bipartization` and its `_ordered` version. They use formal graph definitions, counting, sampling and certificate inequalities. The order-six obstruction has separate exact Python and written reasoning. Neither the obstruction nor my review is a premise of A or B.

**Workflow evidence.** Opus supplied the initial search, I returned the obstruction and partial bounds, and Opus R2 supplied the lifted certificates. Audit 1 identified the missing graph layer. Stages 6 and 7 supplied it. Audit 2 identified reporting defects. I can trace these handoffs. I cannot show that my obstruction caused the lift, that a single solver would have missed it, or how much time the exchange saved. The Codex records lack per-item timestamps and model fields. File modification times and occasional shell clock readings do not measure productivity.

## 2. Process attribution | Which pivots mattered?

**I changed the quantifier in the search.** Further numerical failure to find multipliers would leave open a better separation routine. One distribution satisfying every tested constraint rules out every nonnegative combination of those rows at once. I used 38 positive integer weights summing to 10^10 on randomly relabelled triangle-free six-vertex graphs. The moment blocks with 0, 2 and 4 roots passed on occurring flags. The minimum conditional degree was 1825023597/6493376905 > 4(93/2000). Minimizing over active sets and recolourings gave

    3728561333 / 80150983996 > 93 / 2000 > 1 / 25.

This lower bound concerns the relaxation. It closes the option of merely retuning those rows. It supplies neither a graph violating 1/25 nor a lower bound against every order-six formulation.

**I removed the split-class assumption.** For integer t at least one, lifting an optimal cut gives D₂(G(t)) ≤ t²D₂(G). Given any blow-up cut of cost C, independently select one uniform clone per class. Each monochromatic clone edge survives with probability 1/t². The induced cut costs at least D₂(G) in every outcome, so C/t² ≥ D₂(G). Equality of the optima follows. In a triangle-free graph a repeated vertex in a closed five-walk forces a shorter odd cycle, hence a triangle. Each base pentagon therefore lifts exactly t⁵ ways. This also preserves the normalized pentagon hypothesis. Sampling with replacement already proves the finite bounds directly. Scaling independently settles sharpness and any concern about split classes. Neither argument spends an O(1/N) error. At N = 0 I use the unnormalized statements.

**I changed the enumeration algorithm.** Instead of trusting one-point extension, I filtered all 59,049 strings by all ten triples. The orbit unions had exactly the same members, 7,159 labelled strings for A and 19,091 for B, represented by 127 and 279 orbits. Equality of cardinalities alone could hide a substitution. My calculation shared the forbidden triples with the verifier, so I separately checked why real samples obey them.

## 3. Failure and defect autopsy | What could each check distinguish?

| Check I used | What it distinguished | What it could miss |
|---|---|---|
| Dual Lean builds, dependency prints and source inspection | Ill-typed deductions, version failures, placeholders and unexpected dependencies. Printed axioms stayed within propext, Classical.choice and Quot.sound. | A faithfully proved wrong definition, omitted theorem or false Markdown sentence. Both versions read the same statement. |
| R4 Python with -I -B, adding -O or -W error | Optimized execution, warnings and exact implemented equalities or signs. I also scanned for removable asserts and float literals. | Three runs share one formula. Even a dropped assertion can leave all three runs green on valid data. |
| Independent enumeration, table comparison and row reconstruction | Missing orbit members, indexing errors and coefficient discrepancies, including my own at Audit 1 item 24. | A common modelling mistake or a mismatch outside the compared tables. |
| Lean examples at Audit 2 item 36 | K₅ gave 12 canonical and 120 ordered pentagons, 10 monochromatic edges and 20 ordered pairs in one colour. C₅ plus five isolates gave (1,10). Alternating residues on C₇(2) gave (4,8). | Examples can expose normalization and indexing errors. They cannot establish universality or optimality of a displayed cut. |
| Hand derivation, active-set example and source reading | The link between the written claim and what the program or citation actually says. | One matching example cannot establish equivalence of two row systems. |

I grouped the surviving report defects as in Audit 2 item 52. The line numbers refer to the reviewed draft.

1. **P1, §6, lines 145 to 146.** Reading the recursion against the displayed ratio showed that B_code = 2 max Σ m_a x_a. The numerator uses external weight plus split cost. Adding W_11 again counts a term used in the pruning bound as a separate charge. At item 30 the loop singleton had m = 467523137160, W = 21889472784 and external weight 219024452400. Code gave 2509520054/19480130715, print gave 1825023597/6493376905. This differs from my Audit 1 cut coefficient mistake.
2. **P1, §6, line 147.** I tested the component claim on a looped vertex adjacent to a loopless one. At (1/2,0), the loop constraint and the second lower bound are independently tight. The connecting edge is slack. Half-integrality does not propagate across it. For nonnegative weights an optimum with no ones can be replaced by all halves without loss. Otherwise branch on a one and zero its neighbours. That suffices for the recursion.
3. **P2, §5.** I followed the zero branch through maximization of F-w. Here w is the cube root of the closed-five-walk probability at the maximizing weights. Positive input w does not guarantee positive maximizing w. The zero branch invokes A. The heading and opening independence claim survived a qualification in the body.
4. **P2, §8.** I compared declaration conclusions with the text. Exhaustive case coverage and completeness of a particular 127-entry list are distinct propositions. Item 51 found 127 distinct matching entries externally. Python checks B's certificate and the base-cycle minimum. The graph deductions require further arguments, now present in Lean.
5. **P2, §1.** I checked [Conjecture 14.12 and reference 75](https://arxiv.org/pdf/1306.5167#page=84). The attribution stands. In simple graphs excluding triangles and pentagons says exactly odd girth at least seven. Calling this a strong form overstated the distinction. The reference spans pages 189 to 190.

I had asked for standalone row definitions in Audit 1. Their addition created new claims to verify. I would retain the report failure until the corrected text itself passes comparison.

## 4. Structural implication | Where does the SOP-27 peel stop?

I start with the apparent reversal in sample size. The two problems differ in both hypotheses and observables. In A, I can label a pair 1 for adjacency, 2 for a nonedge with a common neighbour anywhere in G, and 0 otherwise. A nonisolated diagonal is 2 and an isolated diagonal is 0. Triangle-freeness excludes 111 and the definition excludes 011. Excluding pentagons also rules out 122, since the two length-two witnesses and the edge close an odd walk of length five. The five sampled positions thus carry information from outside the sample.

Why does this constrain a global cut? Fix three roots and assign every vertex of pattern p independently to side one with probability s_p/2. This defines a cut on all vertices. Its expected monochromatic mass is at least the minimum F = D₂/N² for uniform weights. Counting ordered endpoints twice gives the cut row expectation at least 8 Pr(type)(κF-1). Conditional independence gives nonnegative expected Gram rows. No assumption that an optimum is constant on patterns enters here.

Why is the finite check sufficient? Averaging over 120 permutations preserves expectation. For A, seven positively weighted cuts and six Gram blocks give a nonpositive sum on every admissible orbit. The 32 tight orbits coincide computationally with the C₇ blow-up patterns. If F > 1/49, removing isolates and renormalizing preserves the violation. Three identical samples then give type 222 positive probability. Its cut term is strictly positive, a contradiction. A balanced C₇ blow-up attains the bound by scaling the one unavoidable monochromatic edge.

For B, 122 returns. The additional row 1/6000 minus the closed-walk indicator has nonnegative expectation when 60000 #C₅ ≤ N⁵, since each cycle contributes ten ordered walks. The combined sum is strictly negative on all 279 orbits, forcing D₂ ≤ N²/25. Without that hypothesis the sign argument fails.

I stop at these inequalities and the feasible six-point distribution. Local moment consistency and the specified flip tests leave that distribution available. I have no extension theorem turning it into a graph, and no controlled comparison isolating the common-neighbour colour as the sole cause of success.

## 5. Pattern and generality | What transfers?

* **k = 4.** I would encode distances one, two and three, with a remaining colour, and test the forbidden triples from walks of length at most seven against C₉ equality patterns. The later [neighbour receipt](ERDOS23_NEIGHBORS_CERT.json) already records a four-colour five-point 1/81 certificate with 777 orbits, 73 tight, 79 cuts and 14 block ranks. This is subsequent computational evidence, outside my two audits and the mapped Lean theorem set. Scaling gives the balanced C₉ target. I cannot infer a uniform proof for all k.
* **k = 2.** The balanced C₅ blow-up has closed-walk probability 2/625, above 1/6000. B misses even this equality example. I would test cuts conditioned on a pentagon and check whether they exclude the six-point witness where expressible. Neither a failed search nor a better low-cycle threshold settles full Erdos #23.
* **Orthogonal pillars.** In another finite optimization problem I would try an exact feasible distribution against a specified relaxation and independently regenerate the symmetry classes. For a different formalization I would test intended counts on tiny structures. Transfer requires a proved action preserving the objective and a valid bridge from local data to the global claim. I infer no common extremizer, complexity reduction or cross-model speedup.

## 6. Falsifiable open questions | What would make me discard a candidate?

These are proposed tests in increasing scope, with finite rejection criteria. I have not run them here.

| Candidate question | Small falsifier I would accept |
|---|---|
| Can the 38-weight law extend to an exchangeable triangle-free seven-vertex law? | Enumerate unlabelled seven-vertex triangle-free graphs and their seven deletion cards. A rational linear functional nonnegative on every card distribution and negative on the 38-weight vector refutes extension. |
| Does allowing independent arbitrary side probabilities for every active pattern preserve the 93/2000 obstruction? | For any of the seven types and one active set, try probabilities in {0,1/4,1/2,3/4,1}. Evaluate ordered internal agreement with the same cost scaling and budget. One positive-budget ratio below 93/2000 refutes preservation. |
| On triangle-free graphs containing a pentagon, does some rooted pentagon admit a deterministic cut constant on neighbourhood patterns into its five vertices with cost ≤ N²/25? | Enumerate graphs through ten vertices. For each pentagon enumerate binary assignments to occupied patterns. One graph with 25 times the minimum over all roots and assignments greater than N² refutes the rule. |
| Are all positive integer C₉ blow-ups attaining N²/81 balanced? | Try part sizes 1 through 4. By rounding one class at a time an optimal cut can keep classes whole. Enumerate 512 base cuts. Any nonconstant tuple with 81 times the minimum weighted cost equal to the squared total refutes uniqueness. |
| Can the later k = 4 certificate keep its signs after deleting any one cut without refitting? | Subtract one weighted cut's symmetrized contribution on each of the 777 orbits. One positive residual for any deletion refutes arbitrary single-cut robustness. |

## 7. SOP-21 | What would I change in Aletheia?

| Rule I propose | Acceptance test |
|---|---|
| Require a formula-to-code comparison whenever a handoff adds definitions. Evaluate the published expression independently on named fixtures. | On the Audit 2 singleton, separately drop the budget factor 2 and add W_11. Reject each mutant even when the unmodified verifier passes. |
| Require a second enumeration algorithm and set equality after expanding orbits. | Duplicate one representative in place of another while preserving length 127. Report a missing labelled witness and the duplicate. |
| Record each headline claim beside the exact declaration or external proof and its hypotheses. | Substitute `combined_row_nonpos` for the graph theorem or label the order-six obstruction kernel-checked. Block both promotions and name the missing declaration. |
| Test each normalization at the smallest informative graph and keep the referee's failed checker as a regression case. | Change 2 to 4 in the independent agreement formula. Reject on the one-edge string from Audit 1. Drop the reverse orientation in the pentagon count and reject (1,5) on C₅ plus isolates. |
| Make the next solver trace exceptional branches after optimizing variables and test structural claims on tiny polytopes. | Give positive input w but allow a maximizing support on an edge with w = 0. Require the A dependency unless that branch is excluded. Reject component-wide half propagation on (1/2,0). |
| Keep package and theorem verdicts separate through final packaging. | Supply two clean Lean builds and all three Python passes alongside the faulty §6 draft. Preserve theorem PASS and package FAIL until the revised formulas pass the fixtures. |

My main correction to my own process is to check the translation twice, first from the graph to the arithmetic and then from the arithmetic back to the published claim. I undercounted internal edges in R1 and doubled a cut coefficient in Audit 1. Both mistakes were visible in small cases.
