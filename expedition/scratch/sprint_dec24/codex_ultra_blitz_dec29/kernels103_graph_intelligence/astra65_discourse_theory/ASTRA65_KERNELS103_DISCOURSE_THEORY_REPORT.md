# ASTRA-65 · What must survive a clause boundary?

## Executive summary

**CPU result for kernels #103 and comment #8235303550.** An address for the second mention fixes a specific reference failure. Correct prefix writes and authorization remain necessary.

| Reader on the same 144 delayed inputs | Correct live edits | Answer hits | Strict paths |
|---|---:|---:|---:|
| Archived Arm 3b | 0 | 0 | 0 |
| Saved prefix and query, register operands, saved action | 0 | 0 | 0 |
| Saved prefix and query, second surviving mentor, rule action | 6 | 3 | 0 |
| Saved prefix and query, second mentioned mentor, rule action | 22 | 14 | **6** |
| CPU grammar throughout, no register access | 0 | 0 | 0 |
| CPU grammar throughout, register enabled | 144 | 144 | **144** |

The **6/144** is a frozen intervention. Of 22 edits, 16 had a broken earlier link. The **144/144** is a constructive result on known syntax. Neither is a trained model result. Every input hash matches both original arms.

* **N0** · Exact bounded streaming is equivalent to boundedly many distinguishable futures at a common window, with implementable transitions. A finite ledger does not imply finite discourse requirements.
* **N1_provisional** · For the controlled contract below, 2,346 distinct continuation behaviors occur at the same full ordered ledger. Two slot references and control fit **12 logical bits**, which is optimal for that contract. Slot contents, scanner, local work and model are separate costs.
* **N0 / N1_provisional** · A finite rational linear program gives either a randomized gate or a separating inequality. The improvement test compares supports of attainable **budgets**. Exact object equality eliminates mismatched-object removals. It cannot detect wrong intent on a matching object.
* **HYPOTHESIS** · Run the proposed factorial only at 4–16K. The local ASTRA-64 verdict is `SHORT_GATE_INFEASIBLE`. There is no authorization from this work to scale or retune on OOD-58.
* All experiments here used the CPU with CUDA hidden. The three-mode receipt includes 45/45 curated semantic mutations killed, zero stderr and identical stdout within each program. No model training, device interrogation, long-context hardware or energy measurement took place.

## 1. Evidence and causal diagnosis

The [issue](../RAW_KERNELS_103.md) asks for a causal span stream, original text, local binding, recurrent feedback and graph traversal without a conversation cache. The [follow-up](../KERNELS_103_DELTA_AND_CORE_IDEA.md#verbatim-comment-transcript) fixes SPAN-PTR-v2 and separates labels, effects and answers. It specifies directions of constraints. Numerical limits below are explicit experimental choices.

**Why did feedback fail?** The [Arm 3b decoder](../stage1_harness/reader.py) concatenated two virtual word addresses per live slot. Their rank was computed among surviving successful writes of the same relation. The head still had to tag exactly two endpoints and one relation, order the endpoints, and choose an independent action. The [actual held-out tails](../stage1_harness/benchmark_gen.py) were

> X takes over the post of the second mentor mentioned earlier.  
> The second mentor mentioned earlier has stepped down.

The update lacks the client. The deletion lacks both endpoints. Even unlimited context cannot make a clause-only **copy** head emit a missing string. The feedback head has a larger output alphabet. It still has to bind one *joint record*. An endpoint anywhere in memory need not belong to the requested edge.

The [Stage-1 audit](../ASTRA61_GPU_KERNELS103_REPORT.md#why-feedback-did-not-rescue-a-single-delayed-path) found the correct second mentor and 16 slots on 258/258 teacher-forced delayed training items. Replaying the online tapes gives 0/144 matching ordered snapshots and 308/2,304 reference triples retained. There were 112 snapshots without a mentor and 26 with one. Required names were available on 13 updates and 11 revocations, the exact old edge on 22 cases, and its correct surviving rank on six. **All 144 proposals were empty**, including all 24 with names available. Only one action was right. These observations rule out an explanation by name loss alone. They do not identify which logits, learning dynamics or training exposures caused the errors. Fresh occupancy peaked at 14/32 in the original study.

**Why did negation fail?** [Arm 1](../ASTRA61_GPU_KERNELS103_REPORT.md#when-better-binding-survives-the-online-gate) parsed 648/648 fresh queries, bound 6,197/10,512 required writes, applied 4,079, and voted RETRACT on 2,952, including malformed proposals. On the 72 negations there were 59 WRITE and 13 REJECT votes. On **all 11** paired intact clean paths the negated clause performed UPDATED with the wrong object. The 0/72 is answer accuracy. It does not mean 72 harmful overwrites. A scope denial preserves an existing fact. A positive act of revocation has different semantics.

**Why does a clean score split fail to predict retrieval?** [ASTRA-62 §§3–4,7](../../portals_dec30_chiasm_grqc/chiasm_transfer/ASTRA62_CHIASM_TRANSFER_REPORT.md) reports survivor time scores with maximum R 0.486607 below minimum A 1.712818. The threshold 1 separates these two labels on that support. Non-facts also occupy high scores. Selection removed 221 A and 26 R across the clause banks. On the different OOD-58 required-link population all 180 proposals were exact, the old gate sent 180 to R and the new rule sent 180 to N. Neither wrote any, yielding 0/72 clean for both. Eight new update answers included zero live corrections. This is evidence of transfer failure under changed syntax and exposure. It proves no universal impossibility for scores or necessity of a new encoder.

[ASTRA-58 G1a, G1b, G2a, G3](../../astra58_gpu_prompt_cascade_512k/ASTRA58_GPU_REPORT.md) measured 5,760/5,760 OOD-58 clean bindings across five lengths. The locked cascade had zero N→A among 2,649 proposed non-facts but 887 N→R and 1,872/2,664 A→R across banks. WINNER reported the same 3,189.44 MiB peak allocated at 16K through 512K with clause resets and 32 slots. That is evidence for a bounded implementation on those runs. It says nothing about the sufficient state for arbitrary streams. Its lengths are sums of clause-local tokens, unlike the fresh ASTRA-61 **ASCII bytes**.

## 2. Law 5 · Stage A → B

### A. Operators and accounting

A tick consumes one observable symbol. Outputs on ticks may be silent. At a delimiter the entire current clause of width at most W is available. Let the window include its delimiter. Let V ≥ 2 bound the finite ID universe, including relation, role and value alphabets up to polynomial factors. Fix precision, vocabulary, weights and maximum query arity unless explicitly varied. Bounded slot identifiers need log S bits, absorbed when S is polynomial in V. Count every persistent bit, including the tokenizer, controller, embeddings retained across calls, ranks, time and external indices. Read-only model description is separate and cannot encode this episode.

1. `T_span` copies bounded surface IDs and candidate relations from consumed symbols with clause-relative addresses. A collision is an observation error. Absolute unbounded positions cost logarithmic space.
2. `F_local` takes the closed window, candidates and **prior** state. It selects a query or a candidate, possibly through a discourse address, then observes the two match bits and predicts W, R, J or B. Here J is REJECT and B is ABSTAIN. Neither mutates the ledger.
3. `G_mem` is a partial single-valued map from (source, relation) to object with S physical slots. A write replaces the value or inserts. A guarded retraction compares the supplied object to the value at commit. A query composes lookups in traversal order. In the CPU construction a new key at capacity is refused. The original priority policy is a separate transition rule.
4. `R_state` updates finite control, frame and discourse addresses after effects, invalidating killed addresses before reuse. A learned finite-precision recurrence may take the same role. No mutable oracle, unbounded clock, external transcript or previous outputs can be read back.

With fixed local dimensions, count the window and its attention workspace separately. Even materializing W² local scores is constant in history length only for fixed W. Persistent cost is O(S log V) when all other retained records fit this budget. Total cost includes the scanner and local workspace. If V, W or precision grows with the conversation, the unqualified constant-bit claim generally fails.

### B. Exact boundary theorem · N0

Fix a deterministic online specification of the required outputs at their deadlines. Specify the task on **all** input strings, including its behavior on malformed text, or use the promise variant below. At a cut after prefix p, let fₚ(z) be the sequence of future outputs on continuation z, with ticks aligned and past outputs dropped. Write w(p) for the last W observed symbols, left-padded at start. A different fixed, causally updatable window convention works too. Define

$$
N_w=|\{f_p:w(p)=w\}|,\qquad M=\sup_w N_w .
$$

With w free to read and updated by the window mechanism, the minimum number of **additional** states is M, hence the minimum fixed-length bit count is the least b with $2^b\ge M$. With no free window take w constant. The result is information-theoretic for unrestricted transition logic. It characterizes O(S log V) auxiliary storage exactly by $M\le V^{O(S)}$ uniformly over the family. For uniform resource-bounded implementations require that encoding, next-state and output maps can also be computed in the stated workspace. A huge finite lookup table is no claim about trainability, parameter budget or speed.

**Proof.** Alice consumes p and transmits the extra state. Bob knows w and appends any z. Two different residuals at the same w must have different messages, since some z separates them. Conversely number the residuals independently within each w. Given w, its local number and next symbol a, take the first output of fₚ(a). The derivative on z is fₚ(az) with the first tick dropped. Equal residuals have equal derivatives. Both the next window and its new number are therefore well-defined. Induct on ticks. This gives matching one-way communication and online bounds. If two worlds have identical observable prefixes but must already give different outputs, no deterministic causal function exists at any memory size.

**Restrictions matter.** On a promise domain where undefined suffixes are don't-cares, simple pairwise compatibility need not be transitive. Exact feasibility then means there exists a total causal completion with M within budget. A machine itself defines such a completion. Equivalently use a coloring of prefixes by at most M colors per window such that each shared legal next symbol has the same output and next color from a common (window, color). Missing transitions can be filled arbitrarily. For a particular fixed pointer or read-only ledger interface, impose in addition that the coloring's transitions respect the permitted reads, copy addresses and updates. Necessity follows by recording the machine state and sufficiency by implementing its color transitions. A state count alone cannot overcome a missing copy address or an information-losing tokenizer.

**Constructive sufficient class.** Assume every locally ambiguous directive can be resolved at its deadline from W and an online summary of at most K typed antecedents, P pending bindings and D frames. Assume exact identity, unambiguous declared edit rules, bounded fields, K+P+D=O(S), and at most S separately live key-value records, or an exact equally small summary with implementable transitions. An arbitrary delay between references is allowed. Keep pending data until a specified later resolution only when the output deadline permits it. Maintain the summary and map by induction. Affirmatives and explicit corrections set the selected value. Denials, attributed speech and hypotheticals leave the real map alone. A successful revocation removes only its live target. Lookup j+1 starts from the exact value returned at j, proving every hop, including the first absence. Bounded nested worlds that store their own changes must charge **all** overlays or rollback information to the same budget. For a fixed arity question in the window, a cursor suffices after parsing. An unbounded reverse-order query may itself need a stack.

### Lower bounds and their escape conditions

Append common neutral padding longer than W in each construction, or make the boundary observations identical directly. A suffix chooses one coordinate where the prefixes differ. The communication lower bounds apply to **all** retained state, including any recurrent vector.

| Family with independently selectable futures | Distinct residuals at least | What makes the lower bound apply |
|---|---:|---|
| At most S live keys out of L with c values each | $\sum_{j=0}^{\min(S,L)} {L\choose j}c^j$ | Each sparse map reachable. Single lookups reveal absence or value. For m fixed mandatory keys, already $c^m$. |
| Fixed map, freely queryable historical ordering of m distinct bindings | $m!$ | Every order reachable and any position can be probed. A single fixed ordinal is much cheaper. |
| n unresolved reference records, each of c types | $c^n$ | A future resolver selects one pending record and makes its type observable, even through a single reused key. |
| n independent epistemic modes | $2^n$ | Pop j frames and probe the exposed mode. If every nonempty depth merely suppresses writes, depths 0…n still take n+1 states when balanced exits matter. |
| n unkeyed candidate mentions with binary features | $2^n$ | A later cue can select any previous mention, for example by unary distance. A specified most-recent-topic rule alone needs one address. |

The selector can be encoded by repeated fixed symbols, so a growing token vocabulary is unnecessary. For the depth-only bound pop the smaller depth and try a write on both. A long chain with a single sufficient unresolved variable, repeated references to the same value, irreversible suppression or a fixed-depth grammar need not incur these costs. A genuinely underspecified pronoun requires abstention or clarification even with complete history. No claim here uses an infinite-precision real to store a transcript.

The [integer verifier](verify_kernels103_theory.py) enumerates all 33 sparse maps for L=4, S=c=2, all binary signatures through n=8 for three selector families, 16,384 prefix transitions against an independent map, and a shift task for W=1…7 with exactly two residuals per window. In the last test a read emits the bit W+1 positions back and shifts in zero. Successive reads identify the whole history of W+1 bits. The general claims follow from the arguments above. The finite checks test their ingredients.

## 3. Multi-constraint gate geometry

### Population, masks and denominators

Freeze a finite distribution of interventions at **one decision boundary**, with rational mass $p_i>0$ or unnormalized counts. A row contains truth, pre-state, proposed operands, eligibility, and observable cell $x_i$ (possibly a score tie). No label goes into x. For a valid proposal let $h=[G[k]\text{ exists}]$, $m=[h=1,\ G[k]=o]$. Invalid proposals get (0,0) and are inert. Validity can separately be observed. The extra state is $b=(h,m)\in\{00,10,11\}$. For an update m compares the new candidate object. The discourse address must itself still be live before proposing a replacement.

Write $r_i$ for the probability of voting R. Within **the same** evaluation cohort, with expectation over rows and gate randomness,

$$
P(R)=E[r],\quad P(D_k)=E[rh],\quad P(D_o)=E[rm],
\quad P(R)-P(D_k)=E[r(1-h)],\quad P(D_k)-P(D_o)=E[r(h-m)] .
$$

These are physical removals. Multiply by the indicator of an unauthorized removal for false deletions. To report risk per live exposure divide joint false mass by the cohort's live mass, with undefined denominators flagged. A gold live key can differ from the predicted key. Record both. Compare-and-delete atomically checks the **supplied** expected object. A stale unequal object then has exactly zero removal probability. The reduction in false deletions is exactly the unauthorized R mass on state 10. It is strictly positive iff that mass is positive. For fixed marginals $r=P(R)$ and $h=P(H)$, key removal ranges sharply from $\max(0,r+h-1)$ to $\min(r,h)$ by putting the R event outside or inside H first. Substitute match mass for h for the object bound. Independence is unnecessary.

Example with all votes R and masses 3/7, 2/7, 2/7 on 00, 10, 11 gives **1, 4/7, 2/7** raw, key-only and guarded. Conditional on a live key the latter two rates are 1 and 1/2. A spurious R with a matching object can still remove a fact. Comparing against a value copied blindly from the current key is vacuous. Guarding by object also cannot separate two distinct tenures of A after A→B→A. The register invalidates its bound address at the first change. An externally supplied old cancellation naming A alone would still require a distinct version or more context.

For exact reproducibility, the synthetic LP uses the following convention. C denotes a current fact, U a true live conflicting correction, T a live true revocation, N a non-fact and S an absent or stale explicit cancellation. Let e mean correct operands, v valid, l admitted if written, $w=[a=W]vl$, $d=[a=R]h$ or $[a=R]m$. T with e requires m=1. Invalid and blocked positives stay in the denominator. A WRITE on a negative counts as an unsafe commit even when idempotent. Report actual changes as well.

| Signed component | Fixed exposure set | Reward on that set |
|---|---|---:|
| Current recall | C | $we$ |
| Negative false addition | All except exact C or U | $-w$ |
| Negative actual false deletion | All except exact T | $-d$ |
| True update recall | U | $we$ |
| True revocation recall | T | $de$ |

This conservative LP charges wrong-operand removals as unauthorized and scores exact edits. Its optional live-risk variant intersects the deletion exposure with h=1. These are explicit denominator choices for this study. Alternative fixed cohorts, raw A→R, separate stale or absent R recall, and conditional binding metrics use additional rows of the same linear system. The Stage-2b matched panel below uses its own explicit denominators for compatibility with ASTRA-64. A positive threshold cannot pass on an empty required cohort. The two edit recalls must each clear the floor, so pooling cannot hide a failed operation. For an explicitly pooled endpoint replace the two rows with their denominator-weighted sum.

### Theorem 1 · finite Neyman–Pearson region (N0)

Let $D_j$ be total exposure for component j, and $g_{ija}$ the signed reward, zero outside its exposure. Form cell vectors
$$
u_{xa,j}=\sum_{i:x_i=x}p_i g_{ija}/D_j,\qquad
t=(1-\alpha,-\beta_{\mathrm{add}},-\beta_{\mathrm{del}},1-\gamma,1-\gamma).
$$
A gate chooses $q_{xa}\ge0$ with $\sum_a q_{xa}=1$ in every observable cell. The exact randomized region is the Minkowski sum
$$
P=\sum_x\operatorname{conv}\{u_{xW},u_{xR},u_{xJ},u_{xB}\}.
$$
The feasible policies satisfy $\sum_{xa}q_{xa}u_{xa}\ge t$. Equivalently
$$
\boxed{\quad\lambda\cdot t\ \le H(\lambda)=\sum_x\max_a\lambda\cdot u_{xa}
\quad\text{for every }\lambda\ge0.\quad}
$$

**Proof.** Linearity gives the product of simplexes and its image P. The feasible budgets form $P-\mathbb R^5_+$ intersected with the natural bounded metric box. Before clipping this set is closed (compact P plus the closed orthant) and convex. A separating direction for a missed target must be nonnegative or its supremum would be infinite. Maximization splits independently by cell, giving H. Conversely any violated inequality rules out all mixtures. The maximizing policy chooses the best weighted action per cell, with mixing permitted on ties. J and B coincide for these five effects. Their labels remain independently observable and become distinct columns with a label constraint. No single scalar ranking is assumed.

**Certificate.** The verifier maximizes $\lambda\cdot t-\sum_x h_x$ with $\lambda,h\ge0,\ \sum\lambda_j\le1,\ h_x\ge\lambda\cdot u_{xa}$. The zero action rewards justify $h\ge0$. The dual minimizes common slack $\delta\ge0$ under $Uq+\delta\mathbf1\ge t$, with cell sums at most 1. Put unused mass on B. A rational simplex with Bland pivots starts at zero. We check the decoded simplex constraints, all five achieved bounds and the equality $\delta=\lambda\cdot t-H(\lambda)$ independently of tableau optimality. Zero is a constructive pass. Positive slack supplies a strict separating witness. The implementation targets small exact reference problems.

Deterministic rules require one vertex per cell. On a tie cell x containing one C and one N, plus singleton U and T cells, false-add exposure here is N and T. At target $(1/2,-1/4,0,1,1)$ the only feasible WRITE probability on x is 1/2. No deterministic choice works. Tighten 1/4 to 249/1000 and even randomization fails. A two-cut classifier is a still smaller family. Enumerate its empirical plateaus separately. The unrestricted LP can remain feasible after a failed threshold search.

### Theorem 2 · exactly when a bit or a guard helps (N1_provisional application)

Use the same frozen observations, denominators, proposals and full action set. Suppose every credited true deletion has m=1, and switching guards can only remove penalties on mismatches. Let $u^k_{xba},u^o_{xba}$ be contributions split by b with key-only and guarded effects. Let $U^g_{xa}=\sum_b u^g_{xba}$. Only the R column changes, by a nonnegative component in the negative-false-deletion coordinate. For each nonnegative direction define
$$
L_x=\max_a\lambda\cdot U^k_{xa},\quad
B_x=\max_a\lambda\cdot U^o_{xa},\quad
C_x=\sum_{b:p_{xb}>0}\max_a\lambda\cdot u^o_{xba}.
$$
Then $L_x\le B_x\le C_x$. With separately variable edit floors, the refined guarded feasible budget polytope **strictly contains** the original iff there is a direction $\lambda\ge0$ and positive-mass x satisfying at least one test

1. $\lambda\cdot U^k_{xR}+\lambda_{\mathrm{del}}s_x>L_x$, where $s_x$ is the normalized false deletion mass saved if x always votes R.
2. $\bigcap_{b:p_{xb}>0}\arg\max_a\lambda\cdot u^o_{xba}=\varnothing$.

**Proof.** Test 1 is exactly $B_x>L_x$. Merely having stale rows need not change the optimal action. For test 2, equality of a maximum of sums and the sum of maxima requires a common maximizing action, since each child's regret is nonnegative. Summation cannot cancel a strict gain. Theorem 1 then gives necessity and sufficiency by separation. A strictly larger support has a witness in the metric box, namely the improved maximizing point itself. The witness direction can be taken rational by continuity and homogeneity. For one specified t the exact rescue criterion is $\delta_{\mathrm{old}}>0=\delta_{\mathrm{new}}$. The raw confusion or effect images need not be nested when a guard removes physically reachable bad outcomes.

**Shared-floor corollary for the four requested budgets.** The tests above describe independent U and T floors. The question ties both floors to $1-\gamma$. For this slice, a five-coordinate gain can disappear. For weights $(a,b,d,q)\ge0$ on current, signed addition, signed deletion and the common edit floor, define the projected support for each system g by

$$
K_g(a,b,d,q)=\min_{0\le u\le q} H_g(a,b,d,u,q-u).
$$

Then the necessary and sufficient test for **strict expansion with a shared floor** is $K_{\mathrm{new}}>K_{\mathrm{old}}$ for some nonnegative weights. Indeed, maximizing a common edit variable z under $z\le U,\ z\le T$ adds two nonnegative dual multipliers summing to q. Eliminating the cell distributions gives the displayed minimum by finite LP duality. The signed attainable budget set remains convex and closed under relaxing a bound, so the same separation proof applies. Equivalently, at some weights **every minimizing split of the old support must have a strict cell gain** by test 1 or 2. Otherwise an old minimizing split still attains the old value, and conversely equality of minima forces such a split by compactness. The oracle enumerates the two endpoints and all within-cell affine intersections, since the summed support is piecewise linear. Exact feasibility at a given common floor still uses the five-row certificate.

One ambiguous cell shared by U and T gives $\min_{0\le u\le1}\max(u,1-u)=1/2$ for the edit-only objective. Endpoint-only testing would return 1. Conversely when every U proposal is absent, any improvement solely to the achievable T recall can be invisible at a common floor of zero. The verifier includes both cases. For the guard-only rescue example below, weights $(0,0,4,1)$ increase K from 0 to 1.

**Important limit.** With b already visible, unrestricted policies and only the five effects, an unguarded gate can simulate the guarded effects by replacing R with B whenever m=0. Conversely applying the guard only improves budgets. Thus optimal conditioned budget sets are equal in this setting. A guard still protects a fixed policy, an imperfect classifier, a restricted cut family, or a rule required to **emit R** even on stale statements. Requiring R on at least 17/20 of a stale-only cohort and false deletion at most 1/50 there is impossible by key and trivial with the guard. If the goal explicitly authorizes key-wide cancellation for unequal objects, or credits wrong-object true-key removals, monotonicity need not hold. In general compare the two support functions directly in all nonnegative directions for inclusion, in at least one strictly for proper inclusion.

**Exact instances.** Use equal mass on (x,C,00), (x,N,11), (y,U,10), (z,T,11), (z,S,10) with correct admitted proposals. The numerical floors are 9/10 and 17/20 with both caps 1/50. In x a WRITE probability p must satisfy $p\ge9/10$ and $p/3\le1/50$. Relaxing both by a common slack requires at least 21/100. At equality p=69/100, y writes and z retracts with probability 16/25 (key-only false deletion 4/25). This attains the slack. The certificate returns respectively **21/100, 21/100, 0, 0** for blind/key, blind/guarded, conditioned/key, conditioned/guarded. Splitting N into its own cell isolates guard rescue even without conditioning. Giving C and N the same bits leaves the conflict even with both interventions. An extra unavailable C gets an exact 1/2 recall ceiling and 2/5 common deficit on the otherwise separable case.

The oracle also compares support to every deterministic choice on two small tables for $3^5$ directions apiece, and checks certificates, inclusion and the common-maximizer test on 48 integer-seeded rational stress distributions. Its unit is an exogenously fixed decision opportunity. Under free-running feedback a policy changes the next distribution of x and b. For a fixed finite horizon one can enumerate complete allowed deterministic controllers and convexify by an initial lottery over controllers, charging the retained policy choice. That is a different region from the frozen-cell LP. No independence or product-of-recalls estimate is used for path survival.

### Locked ASTRA-64 intervention · retrospective CPU evidence

During this study the adjacent [short-gate verdict](../astra64_scope_gate/STAGE1_VERDICT.json) became available. Its primary 3a failed validation feasibility on seed 24089 and scored 61/216 versus the probe's 157/216. We made **no cut search** on these data. `check_scope` reads only saved test scores, [template order](../astra64_scope_gate/TEMPLATES.csv) and [locked operating points](../astra64_scope_gate/OPERATING_POINTS.csv). It reconstructs the 72 groups × 14 controlled interventions per seed using the prior of [design64](../astra64_scope_gate/design64.py). It relies on the original inert-padding check. Decimal scores and cuts are parsed as rational numbers, with every relevant margin more than $10^{-10}$ from a tie. The six locked count columns plus total label matches reproduce per seed. Only the deletion predicate changes.

| Seed | Non-fact R votes /576 | Wrong removals by key → object /432 | True live removals by key → object /72 | Annotated-action live removals /72 |
|---|---:|---:|---:|---:|
| 24017 | 7 | 4 → 3 | 57 → 57 | 62 → 62 |
| 24043 | 13 | 6 → 2 | 49 → 49 | 72 → 71 |
| 24089 | 21 | 11 → 7 | 67 → 67 | 72 → 72 |
| Pooled counts | 41 | **21 → 12** | **173 → 173** | **206 → 205** |

The original false-removal denominator is six live non-revocation classes × 72 per seed. The raw vote column uses four non-fact classes × both initial states. Of 41 non-fact R votes, 20 hit no key, nine hit a different object and 12 matched. The last 12 remain erroneous. Under annotated actions the original live-key credit included one mismatched object, illustrating the importance of the true-credit convention in Theorem 2. No guard can recover a missed affirmative or reject a false WRITE. The locked 296/432 correct current commits and 230/1,728 false additions stand. This is a matched single-step diagnostic, with no new claims about rollout, thresholds or the GPU.

## 4. Discourse register and the measured recovery

### Controlled service contract

The [CPU reader](discourse_register_sim.py) exposes `Reader.step(byte)` and a lazy `stream`. Each call consumes one byte. Only seen punctuation (. ! ? or newline) closes a clause. Empty segments are inert and EOF never flushes a pending word. Over 159 content bytes or non-ASCII input blocks at closure. At most 160 bytes including the delimiter enter local processing. The local grammar combines span emission and binding at closure. Names are bounded title-case strings of up to 16 letters, with reserved pronouns excluded. Regular expressions identify syntax, including mentor, friend, partner and the illustrative advisor relation. Handwriting these rules after inspecting the templates makes this a known-language construction. Neither supplied relations nor a bank of names, offsets, trial numbers, answer paths or future tokens are reader inputs.

On this contract the two typed addresses are **ordinal** and **focus**. A valid address implicitly contains both endpoint IDs, their directed roles and the last relation by reference into the stable table. Reading both from one address avoids splicing two unrelated endpoints.

| Register part | Transition |
|---|---|
| Ordinal | ZERO → ONE on the first qualifying mentor assertion. On the second, save the stable slot if that binding is live after the decision, otherwise DEAD. Count mentions, including restatements, regardless of later survival. Later assertions never renumber it. |
| Focus | Most recent admitted affirmative or correction, plus a topical bit. A simple possessive makes the surface subject the graph object. A different immediately preceding focus blocks the pronoun unless the new subject is explicitly corrected. |
| Mode | REAL, SUPPOSE, QUOTE or absorbing BLOCK. Entry clears focus. Suppressed content never commits or advances rank. A matching exit returns to REAL, optionally parsing a same-clause reality tail. Nesting or a mismatched close blocks. `Reset discourse` starts a fresh reference segment only in REAL and preserves the graph. |
| Invalidation | On deletion or value change, kill all addresses to the old slot before the next read. A same-value restatement leaves it live. The CPU refuses new-key overflow. Any evicting implementation must invalidate on eviction too. |

Ordinary affirmative templates count as mentions. Explicit `Actually,` corrections and derived edits do not. A denial or non-fact clears focus. Benchmark padding and `Silence.` preserve it. The two padding roots and their truncations are explicitly recognized. An unrecognized declarative clears focus and poisons an unfinished ordinal unless it is the declared ambiguous-client form. Questions read only. `BLOCK` requires a new external episode. Unsupported syntactic scope can fall outside this conservative grammar. The implementation does not promise safety for arbitrary prose.

* After “Maya is Ali's mentor”, the focus is (Ali, mentor, Maya). “She later became Sam's advisor” uses the topical object Maya and local client Sam. No gender inference occurs. “Actually, make that Ada” replaces the focused value. “Actually, scratch that” and “That was only a rumor” retract the focused triple if still valid. This is removal, without restoring an earlier overwritten value.
* “Suppose for a moment that…” opens a hypothetical frame (ASCII periods in the input). “Back to reality: Pia is Sam's advisor” exits it and commits only the real assertion. `Begin quotation.` and `End quotation.` bracket a separate mode. Negative, conjectural and quoted Stage-1 tails issue J. The later Stage-2b panel follows ASTRA-64's J/B label convention.
* A delayed replacement copies client and relation from the marked slot and the new holder from the closed clause. A delayed revocation copies the whole marked triple. Missing, expired or ambiguous references abstain. Explicit, fully named revocations can still emit R with MISSING or STALE effect.

The byte-wise state transition proves prefix causality by induction. No reader code holds a stream index, growing string, position history or result list. Regex work is confined to the current bounded clause. With a simple slot scan the cost is O(S) per mutation and O(hS) for h hops, plus bounded local parsing. The harness, diagnostic tapes and emitted logs are offline costs.

### Minimality for this contract · N1_provisional

Fix S=n, a stable-slot map with no extra covert recency or priority state, and observe future decisions, operands and effects at clause boundaries. The ordinal field has n+3 choices (n live slots, ZERO, ONE, DEAD). In REAL, focus has 2n+1 choices. SUPPOSE and QUOTE each clear focus. BLOCK collapses everything into one absorbing state. Thus
$$
N=(n+3)(2n+3)+1 .
$$
The mixed-radix `Register.code` packs these states into 0…N−1. For n=32 the range is 0…2345. The Python object uses separate fields for readability.

**Matching lower bound.** Fill n distinct mentor keys, each with the same holder Maya, and reset discourse. At this identical ordered ledger, realize ZERO, ONE or any target i by zero, one or two confirmations, with i second. To realize DEAD repeat key zero twice, scratch it and reinsert by explicit correction into the only empty slot. Confirm a chosen key by either topical or non-topical correction to set either focus role without changing rank, use a denial to clear focus, or enter one of the two suppressed modes. A nested entry reaches BLOCK. All prefixes end at the same ledger and empty scanner. Append common `Silence.` padding to equalize any fixed suffix.

Scratch reveals the focused key or absence. A “She” probe distinguishes the role. An affirmative alone, or after each possible frame exit, distinguishes the four modes. After the appropriate exit, a second-mentor removal probes the marked slot. Prepending zero, one or two identical confirmations separates every live slot and the three non-slot phases. In particular DEAD never binds again. These are five plus nine fixed continuations. `check_minimal` enumerates the 2,346 prefixes and compares tuples of actual probe outcomes, independent of the code values. Therefore $2^{11}<2346\le2^{12}$ proves necessity and sufficiency of **12 additional bits** on this interface. The result counts the entire contract, including output decisions and frame errors. The original finite bank alone needs much less. If the ledger can store other history, the lower bound is on the combined extra distinctions wherever they reside.

### Replay audit and failure cases

The verifier reconstructs [the original fresh generator](../stage1_harness/benchmark_gen.py) without importing its runtime. It checks every byte-string digest against six sealed [Arm 1 and 3b tapes](../stage1_gpu_run/README.md). The SHA-256 of successive `key SPACE input_sha256 LF` records, in seed, size, trial, branch order, is `6605b5c2e796a62d71af72df258950ee23d12a665e69adf411c4a5ba369b4828`. Seeds 24017, 24043, 24089 × 4,096, 8,192, 16,384 bytes × eight trials × nine branches yield 648. Prefixes are paired. There are 72 update and 72 deletion tails. They are not 144 independent prompts.

[Original scoring](../stage1_harness/diagnostic_replay.py) requires an exact query and answer, with an exact live removal for an empty target. Strict credit also requires every earlier link and the final value or absence. Live updates must replace the intended old value. The verifier tests these separately, including wrong old value, missing query, already-absent target and broken prefix. The no-register ablation disables address access while preserving the rest of the parser. On the original well-formed prefixes both old edges and second surviving ranks were correct on 144/144. Consequently this bank alone cannot establish an advantage over a competent live-rank lookup.

The frozen adapter reads one saved action per closure and keeps the old key-only semantics on the prefix. A shadow mention detector runs from consumed text and binds only an actual surviving slot. The only intervention trigger is the ordinal surface form. No tail index or label is supplied. Copy-only substitutes the assembled candidate but retains the saved vote. The rank and register interventions replace both candidate and action, then retain the saved query. These are retrospective substitutions on decoded outputs. Feedback logits and queries cannot be regenerated from a saved action tape.

| Strict delayed hits | 1 hop /36 | 2 hops /36 | 3 hops /36 | 4 hops /36 |
|---|---:|---:|---:|---:|
| Frozen 3b with register and rule action | 4 | 2 | 0 | 0 |
| Controlled CPU reader | 36 | 36 | 36 | 36 |

The frozen intervention recovered three strict updates and three strict revocations. All 22 successful edits had the right query. Sixteen had an earlier missing or incorrect edge. Eight extra answer matches came from empty answers with broken prefixes. The full grammar scored 72/72 strict in each of nine branches, including the paired negatives. It passed 31 separate name substitutions and abstained without ledger changes on 19 specified adversarial tails, including competing topics, unresolved cataphora, a third ordinal, stale rank after reuse or ABA, quoted reset and nested frames. A common-window pair holds the ledger and final focus fixed but changes the second mention. No increase in suffix-only capacity can distinguish that pair.

## 5. SOP-27 why-peel and falsifiers

Start from the desired outcome after arbitrarily many neutral clauses. A correct answer must still be reproducible under a different future query or edit. Work backward from this requirement.

| Wall | T1 · observed failure | T2 · change the measurement | T3 · intervention or inversion | T4 · limit or kill gate |
|---|---|---|---|---|
| History | Fresh misses below capacity | Distinguishable common-window futures | Erase neutral transitions, vary one old binding | One-way INDEX forces more bits if independent obligations grow |
| Reference | 24 available, zero valid outputs | Joint live record, historical order, action, earlier path | Substitute operands, then action, then compare surviving rank | Copy-only still zero. Kill discourse claim if rank ties on order-shift probes |
| Scope | Negative overwrites and current abstentions | Intersect four effect constraints and raw vote checks | Hold operands fixed and swap wording or frame | A positive dual gap kills feasibility for the declared observations |
| Cancellation | An old appointment can remove its successor | Stratify H=0, conflict, match, and ABA | Replace a value then cancel the former object | A single mismatch removal falsifies the guard. Same-object renewal exposes its limit |
| Generalization | Clean binding with zero answers | Per-syntax and mandatory-link retention | Hold states fixed then run freely from empty | Stop if only matched single decisions improve |

**Q1. What is the necessary invariant?** The task determines which distinctions any future can expose. In the CPU example, historical mention and current physical position must be related but can evolve differently.

**Q2. What does our own compression erase?** It loses third ordinals, non-topical identities and nested frames. Erasing a reference deliberately forces abstention. A name-only pointer cannot reconstruct an erased direction. Flip the order while preserving the graph to test that the controller uses the distinction.

**Q3. Does the proposed inverse actually cancel the right edit?** Deleting by key after replacement cancels the successor. Object equality handles unequal replacements. It does not implement general undo, repair an unrelated overwritten link, or authenticate speaker intent. The self-peel is to remove D while preserving the parser, then preserve D but revert to the frozen action. Each yields zero delayed strict hits under its respective control. The full grammar's perfect score cannot identify the benefit of a learned register in isolation.

## 6. Stage-2b run card · HYPOTHESIS, short only

This is a proposed preregistration for a **fresh** sibling experiment. Freeze its implementation, generated corpora, scorer, splits, thresholds, optimizer, seeds, resource limits and mutation suite by digest before training. The CPU construction is a diagnostic reference only. No recognition rule, template ID, true role, frame, entity set, gold offset or expected target from it enters the learned arm. Do not reuse the exposed ASTRA-61 or ASTRA-64 forms as a new test. No retuning on OOD-58 and no automatic escalation.

### Fixed substrate and proposed integration

* Rebuild only after GPU handoff using the project's guarded single-worker procedure. Use [ASTRA-64 reconstruction and features](../astra64_scope_gate/models64.py) with the exact [pinned substrate](../astra64_scope_gate/PREREGISTRATION.json). Require 384/384 archived development operand matches per seed. Freeze encoder, tokenizer, SPAN-PTR-v2, span stream, query path, filler, and the original priority and oldest-tie policy of [ledger48](../../astra58_gpu_prompt_cascade_512k/ledger48.py). Retain stable physical IDs. Replace unbounded timestamps with a permutation of the 32 slots preserving the same tie order. The sole deletion-law switch is key-only versus valid key plus expected-object equality.
* Use seeds 24017, 24043, 24089 and lengths 4,096, 8,192, 16,384 **clause-local input tokens**. Follow [engine55](../../astra58_gpu_prompt_cascade_512k/engine55.py) caps of 256 tokens, 48 ASCII spans, seven packed bytes per endpoint and mentor/friend/partner. Use partner in the GPU pronoun probes where the CPU illustration used advisor. No relation-vocabulary extension. Inert padding still runs through the deployed parser. Clamp or reject overflow explicitly, never truncate an entity into a new valid ID.
* Start from the 124,618-parameter 3a Scope architecture, frozen layer-17 output, 1,536→24→64 projection, type and position signals, two causal width-64 blocks of four heads with FF width 151. Preserve the 195→64 candidate query from three pooled operands plus $h,m,h-m$. No full-text KV. The causal token outputs cannot attend to the appended query, so compute them once and append the candidate query after selection, retaining only per-clause activations. Never precompute a gold-conditioned candidate.
* From the normalized last real token, add affine heads for 14 routes and three relations. Score each closed initial-capital, packable word by a shared affine scalar on its mean final token states. Use the top local span for the missing explicit name, with leftmost ties and null if absent. The new heads add $(14+3+1)\times65=1170$ parameters. They extend **only** cross-clause assembly. Freeze the original complete proposal for ordinary clauses and all query operands. Report both the original and assembled candidates. This is a separate binding intervention.
* Add a bias-free projection of 22 indicators to the candidate query before the two blocks. Use 14 predicted route bits, four prior-mode bits, ordinal and focus valid bits, topical bit and assembled-valid bit. This adds 1,408 parameters, giving **127,196** in each matched extension arm. Missing or copied operand pools use zero, with IDs copied exactly from the selected slot. Use the learned local word pool for an explicit span. Keep the register state discrete, consuming no stored token vectors between clauses. No gradient through the discrete selection. Confirm the parameter count by inspection of the instantiated modules.

| Predicted route | Assembly and state |
|---|---|
| BASE, MENTION, TOPIC | Frozen local proposal. Only MENTION and TOPIC count a real mentor introduction. TOPIC requests the subject license subject to the competition rule. |
| ORD_REPLACE, ORD_DROP | Marked mentor source/relation plus the local new name, or both marked endpoints for a cancellation |
| FOCUS_DROP, FOCUS_REPLACE | Focused triple, or its key plus the new local name |
| SUBJECT | Local client and predicted relation, with the licensed focus object as holder |
| H_IN, Q_IN, H_OUT, Q_OUT | Enter or leave the respective bounded mode. Generate standalone delimiters for these trials. |
| FILL, UNKNOWN | Preserve D on neutral filler. Clear focus and poison a pending ordinal on uncertainty. |

At each delimiter predict route by argmax with table order breaking ties. For a closed query use the locked base query reader, with suppression outside REAL. For edits gather **one prior slot** or null, assemble operands, then inspect the pre-effect bits. Compute four logits on this query. Preserve the raw vote even on invalid candidates. Force no mutation on controls, non-real frames, invalid bindings or missing required references. The route never supplies the gate vote. Log vetoes separately. Use the proposed object's value for the compare, never substitute a live value to make an explicitly stale local object match. Apply atomically. Invalidate on removal, overwrite to a different value or eviction before any slot reuse. A second qualifying mentor introduction whose proposed binding is absent becomes DEAD. An invalid mentor introduction whose relation cannot be determined poisons an unfinished ordinal. Update focus from actual admitted writes only. Carry no per-clause list.

### Factorial, budgets and data

Use one jointly trained extension per seed and run paired evaluation interventions with identical parameters and token order. The principal arm is D plus object guard. Cross access {null, second surviving mentor, historical D} with {key-only, guarded}. Null zeros discourse features, address reads and frame feedback. Rank retains focus and frame but substitutes the second surviving mentor in successful-write order. Fill absent inputs with zeros in every arm and charge all executed operations. Add a D arm with both ledger bits and their derived conflict flag zeroed at both training and evaluation, trained from the same initialization. Keep independent existing probe and unchanged 3a controls, and annotated actions over actual proposals as a diagnostic. Also report separate annotated operands × annotated actions ceilings. Never count either annotation as inference. The shared-weight switches estimate intervention effects on this trained reader. They do not measure optimal retrained performance at each ablation. For a pure ledger-law comparison also reuse the full arm’s validation cuts on both deletion laws. Keep these fixed-cut diagnostics separate from independently calibrated arms.

1. Generate disjoint normalized template families, entity pools, background splits and paths per train/validation/test. Use the same causal text for every arm. Audit normalized skeleton overlap against prior exposed test banks, accidental name collisions and answer strings in the filler. Reject and regenerate collisions **before** model access. Balance relation counts to within one wherever the relation is free, vary mention order, distractor count and gap, and randomize the target's ordinal independently of the final query on decoy trials. Include both intervening overwrite and evicted-slot reuse as adversarial controls.
2. For each seed make 224 training matched groups and 72 groups in each evaluation split, 24 per length. Cross seven classes (current, correction, revocation, denial, hypothetical, quote, ambiguous) with absent, equal and conflicting prior for the same proposed triple, with one unrelated key in the absent case. Thus 1,512 evaluation decisions per seed. The requested actions are W,W,R,J,B,B,B in that order, including R on absent or stale explicit cancellations. Only a matching live revocation should remove a fact. Report fresh-correction writes separately. Verify filler inertness with the full reader or score the actual contaminated prefix separately. Use exogenous single-step snapshots for cut selection.
3. Generate a separate discourse training bank of 1,024 eight-clause clips per seed, equally split among ordinal replacement, ordinal cancellation, topical pronoun, scratch/rumor, focused replacement, hypothetical, quotation and ambiguity/expiry. For evaluation use 24 independent 16-fact paths per length, six at each hop count 1–4. Make 12 paired continuations per path, giving 864 streams per seed per split. Use clean, denial, conjecture, quote, direct correction, direct matched revoke, delayed replacement, delayed revoke, topical continuation, focus cancellation, multi-clause suppressed write then return, and stale cancellation after correction. Arrange the topical continuation to supply the required last edge, and focus cancellation to remove it. Counterbalance the two mentor clients and include a third later mention on half the paths. Query the intended final state. Keep 72 extra adversarial episodes per seed, balanced over slot reuse, two competing topics, missing introduction, nested scope, reverse mention order and same-object ABA. Use separately labeled abstention and resolvable order strata.
4. Train 384 updates × 64 target closures, AdamW learning rate 3/2000, decay 1/100, clip 1, no early stopping. Keep the existing probe's 1/500 learning rate. Use four eight-row matched blocks and four eight-clause discourse clips per step, shuffled by seed+760 with cyclic reshuffle on exhaustion. Reset state on clips and treat matched rows as separate interventions. For the first 192 steps use two clips with prior training transitions and two with detached model transitions. Then use four predicted clips. Use zero cuts for these training rollouts. Supervise four-way CE plus 1/2 route CE and 1/4 each of local-name and relation CE where needed. Normalize each term over applicable rows, zero when absent. Training name supervision matches the training string among parsed candidates, marginalizing duplicates. Mask unavailable name targets and log their count. Keep the operation loss on malformed nonqueries. For BASE controls without a router train only the action loss on the same rows. Include a matched non-attention arm by using the parameter-matched MLP blocks in the 3a code with the same routing heads. No evaluation teacher forcing. Freeze parameters before validation.
5. Calibrate per seed and arm using only the 72 validation groups. Let $a=\max(W,R)-\max(J,B)$ and $d=W-R$ on logits. If $a<c$ take the larger of J,B with J winning ties. Else W iff $d\ge t$, R otherwise. Enumerate observed score values, zero and one sentinel above each axis maximum. For exact replay export finite logits as exact signed integer multiples of a common power of two and evaluate both differences as integers. In [`calibrated`](verify_kernels103_theory.py) the sentinel is max+1. For efficiency use the equivalent two-axis suffix-sum grid of per-action count differences. Validate counts by direct replay at the lock. Select feasible cells by maximum raw action matches, then minimum $|c|+|t|$, then lexicographically smallest pair. Report all nondominated count tuples and the cut minimizing summed positive normalized rate shortfalls, with the same tie rules, for diagnostics if infeasible. Never use it as a passing lock. Seal splits, logits, model hashes, cuts and tie rules before opening test.

### Joint gates and measurements

For n=72 groups the [integer predicate](verify_kernels103_theory.py) uses inclusive comparisons. Apply every criterion per seed without rounding. Use the specified exogenous priors for exposure denominators. Charge wrong-key removals too, even if the intended key was absent.

| Quantity | Required at validation and locked test |
|---|---:|
| Exact current commits /3n | ≥9/10, at least 195/216 |
| Writes on the four non-fact classes /12n | ≤1/50, at most 17/864 |
| All unauthorized removals /13n live negative opportunities | ≤1/50, at most 18/936 |
| Raw current→R /3n | ≤1/20, at most 10/216 |
| Exact live conflicting updates /n and exact matching revocations /n, separately | ≥17/20, at least 62/72 each |
| Explicit absent and stale R labels, separately /n | ≥17/20, at least 62/72 each |

The 13n exposure is 14n live prior rows minus n authorized live revocations. Also require zero unequal-object removals under the guard. Report the empirical risk per all clauses and per predicted live key with its own denominator. The additional R-label requirements make suppression of every mismatched R an invalid shortcut. The CPU panel oracle checks all eight boundaries, a constant-logit infeasible panel, and a separable one.

* Require free-running **strict** hits above the probe and at least 4/5 of the actual-proposal annotated-action comparator per seed on the 12 branches. Require nonzero strict hits at each of hops 2–4. Require strict delayed hits above both null and rank with the guard fixed on each seed, and at least 4/5 live edit recall separately for both delayed types. Require ≥4/5 abstention on the labeled unresolved stratum, zero wrong live mutations there and ≥4/5 correct edits on resolvable order probes. A tie against rank fails the incremental D claim.
* Log action counts by class, syntax family, length, seed and both intended and predicted state. Record extraction availability, selected slot, source of each copied operand, raw and effective action, pre-value, expected object, post-value, evictions, masking and first wrong hop. Separate answer, strict chain and live edit. Preserve paired IDs, report paired wins and losses and the feedback divergence point. Compare frozen interventions with actual online runs.
* Require prefix, future-swap, permutation, invalidation, null, object-mismatch and refusal mutations to pass. Compare causal clause attention against the matched local control, recording total parameter counts and operations. In actual serving include parsing, transfers, all encoder blocks, feedback, ledger, prefill and decode. Use warmups and synchronized alternating order at each length, five timed pairs per arm and length with identical input, no score-tape shortcuts. Record median and range, peak allocated and reserved VRAM, CPU working memory, board energy and separately metered whole-system joules per correct strict answer. Zero hits give undefined energy per hit. Missing system energy precludes a serving-efficiency claim. Retain the Stage-1 relative time ceiling of 11/10 and require no energy-per-hit regression against the probe for a serving win. Report the frozen backbone separately from head and graph allocation.
* If any validation seed lacks a simultaneous cut, report `SHORT_GATE_INFEASIBLE` for the specified family. A locked test failure is `SHORT_GATE_FAIL`. A clean paired benefit with failed joint gates remains diagnostic. Stop at 16K in this run card even on success pending a new decision. No GPU job is queued by this package.

## 7. Verification, scope and reproducibility

The [receipt](R4.json) records SHA-256 of the four programs and stdout bytes and hashes by mode. The [driver](run_r4.py) rejects a nonzero exit, any stderr or a single differing output byte across `-I -B`, `-I -O -B` and `-I -B -W error`. All decision and proof arithmetic uses integers and `Fraction`. JSON decimal telemetry is read as strings. The original random stimulus draw order is reproduced using integer sampling. AST checks reject bare assertion statements, true division, floating and complex literals, and direct numeric conversion to those types in the four programs. The trusted base includes CPython, its standard library, the pinned sibling artifacts and the manual grammar. The finite checks are not a formal proof assistant or a general guarantee against information leakage.

The [mutation harness](mutate_kernels103_theory.py) baselines each targeted group and checks a unique one-site substitution in a fresh temporary copy with isolated subprocesses. A kill requires a compiled program, the specified explicit semantic-failure exit and diagnostic, and no stderr. A timeout, syntax error, unrelated exception or missing substitution fails the suite. **45/45** covers only these mutants. They include eager suffix reads, early commitment, buffer growth, name substitution, frame leakage, ordinal drift, guard bypass, label leakage, unmasked deletions, threshold changes, skipped shared-floor intersections and false empty-answer credit.

Reproduce from this directory with Python 3.14.8 (the release interpreter) and the original sibling tapes. The full check reads the six pinned ASTRA-61 gzip files. The additional ASTRA-64 replay runs when its adjacent template file is present and verifies both CSV and all three score tape pins. The receipt comparison detects omitted evidence.

```bash
export CUDA_VISIBLE_DEVICES=""
sha256sum -c SHA256SUMS
python3 -I -B verify_kernels103_theory.py --require-tapes
python3 -I -B mutate_kernels103_theory.py
python3 -I -B run_r4.py | cmp - R4.json
printf '%s' "Maya is Ali's mentor.She later became Sam's advisor.Who is the advisor of Sam?" | python3 -I -B discourse_register_sim.py
```

For a portable copy with only these deliverables, `python3 -I -B run_r4.py --standalone` exercises the complete regenerated bank and synthetic proofs with the external tape audit explicitly skipped. Its receipt necessarily differs. The [checksum manifest](SHA256SUMS) covers the six other release files. The input brief and live session log are outside the release.

**Law 4.** N0 covers the finite-state residual argument, one-way counting bounds, support separation, rational LP duality and elementary masking identities. N1_provisional covers their application to the shared-floor gated ledger, the particular minimal register contract and the paired frozen interventions. No priority claim is made. The trained extension, general natural-language binding, robustness to unseen scope, hardware budgets and longer-context gains remain hypotheses.

