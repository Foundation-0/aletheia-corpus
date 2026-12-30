# Exact repeated-round memory distance

The same valid extraction is repeated from a clean start and ends in an ideal closing syndrome. Every ancilla is reset between rounds. An elementary event contributes binary data change $e$, relative readout $m$ and syndrome $s=He$. In absolute time its detector effect is $m$ in its own slice and $m\oplus s$ one slice later. An idle tick or extra round can give new ways for detector contributions to cancel.

## Proof for every number of rounds

For a silent history the ideal closing syndrome vanishes. The sum of all projected syndromes therefore vanishes. A logical failure contains an elementary projected logical support $F$. Split off proper zero-syndrome subsets, always keeping a piece with nonzero cumulative label. Each syndrome has a unique label modulo stabilizers in the verified event table. Thus the minimal piece has distinct nonzero columns. As in the one-cycle bound, each omitted event has to be accounted for.

Let $D$ be the proposed repeated-round minimum and $r$ the projected minimum. The verifier establishes $D-r\le 2$. A failure strictly below $D$ leaves at most $D-1-|F|\le1$ other events, whose syndromes sum to zero. If there is one, its own syndrome is zero. Its only possible contribution to each relative readout is a single bit or zero. A round containing only such an event can be deleted. It leaves later input syndromes unchanged, and silence is equivalent to zero absolute readout in every round.

For a remaining subset $U$ of $F$, let $s(U)$ be its XOR syndrome. Choose a nonempty subset $P\subseteq U$ to occupy the last remaining round. All earlier rounds contribute the incoming syndrome $s(U\setminus P)$. Silence in this last round requires

$$
\bigoplus_{i\in P}(m_i\oplus s_i) = s(U) \oplus b,
$$

where $m_i$ ranges over all legal readouts for column $s_i$. The word $b$ accounts for a possible spare flip in this round. Charge its Hamming weight to the available budget and continue with $U\setminus P$. The empty set is accepting. Each step removes at least one member, so this finite calculation covers arbitrarily many rounds. The identity is formalized in `Memory.peelLast`.

[The independent checker](check_memory_exact.py) memoizes already visited pairs of remaining set and spare budget. It constructs $P$ one column at a time by either skipping the column or using a legal delayed readout. A required bit absent from the union of remaining possible readouts must consume a spare flip. Pruning when those forced bits exceed the budget cannot remove a solution. The lower-bound calculation allows overlapping locations, enlarging the set of possible histories. A negative result therefore proves the lower bound for physical histories too. Every positive upper witness is separately replayed with distinct legal locations, both detector streams and a nontrivial final data label.

Two reductions speed up the search. A final round made entirely of events capable of $m=0$ can be absorbed into its predecessor by choosing those zero readouts. This preserves all earlier readouts and the net data syndrome. If only such events remain in the prefix, one zero-readout round suffices. Otherwise at least one event incapable of $m=0$ can be required in the last round. Also, if a chosen event has $m=s$ and admits $m=0$, it can move to the preceding round with $m=0$. The earlier readout stays unchanged and the next incoming syndrome changes by exactly $s$. A clean initial round can be prepended if necessary. These reductions operate on relaxed histories where collisions are permitted.

[The generator](generate_memory.py) searches for two-round physical witnesses at the projected minimum by matching the first two detector slices. The closing slice follows from zero total syndrome. If there is no such witness, it proposes the one-round upper bound for independent replay. The JSON files in [results/memory](results/memory/) store one array of physical events for each round. Prepending clean rounds preserves any certified witness. This gives equality for every horizon at least as long as the witness. The single-round numbers are verified separately.
