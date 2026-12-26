# Erdős #642 is already resolved in prior work

**STATUS=ALREADY_SOLVED_IN_PRIOR_ART**  
Checked 18 December 2026. The answer is **no**.

## Exact reference

Shubham Milind Phal and Gemini (Google DeepMind), [*Dense High-Girth Graphs Whose Cycles Have Strictly Fewer Chords Than Vertices*, page 2, Theorems 1.1 and 1.2](https://github.com/shubhamphal/erdos-642/blob/c5de51e822b34a7128a7620ee8d7655c32449dd3/paper/erdos_642.pdf#page=2), commit `c5de51e822b34a7128a7620ee8d7655c32449dd3`.

The [problem](https://www.erdosproblems.com/642) requires every simple cycle $C$ to have **strictly fewer** than $|C|$ chords. Equality disqualifies the graph. The authors' [Lean definitions](https://github.com/shubhamphal/erdos-642/blob/c5de51e822b34a7128a7620ee8d7655c32449dd3/Erdos642.lean#L63-L71) impose this strict inequality and maximize the edge count over simple graphs on $n$ vertices. Their [final Lean theorems](https://github.com/shubhamphal/erdos-642/blob/c5de51e822b34a7128a7620ee8d7655c32449dd3/Erdos642.lean#L8791-L8805) include `Erdos642.tendsto_maxEdges_div_atTop` and `Erdos642.not_erdos_642`.

Theorem 1.1 gives $f(n)/n\to+\infty$. To see why the construction alone rules out a linear bound, take $R=2$ in Theorem 1.2. For any integer $r\ge3$ it gives arbitrarily large admissible bipartite graphs with $|B|\ge2|A|$ and degree $r$ at every vertex of $B$. Counting each edge at its endpoint in $B$ gives
$$
\frac{e(G)}{|V(G)|}=\frac{r|B|}{|A|+|B|}\ge\frac{2r}{3}.
$$
This exceeds any proposed constant for sufficiently large $r$.

## Prior-art check

- [Local YAML](../problems.yaml#L12121) lists #642 as open. The [live thread](https://www.erdosproblems.com/forum/thread/642) had four comments on the definition, small cases, a proposed logarithmic improvement, and gluing. The [claims tab](https://www.erdosproblems.com/forum/thread/642/proof-claims) listed zero claims. See the [local snapshots](evidence/).
- The [solved-conjectures source review](https://github.com/1337isnot1337/solved-conjectures/blob/efb850ac97d80e895b3fca0b049ac4c741463e55/results/linear-chord-fraction/REVIEW.md#prior-result-used-here) identifies the Phal–Gemini paper and [Formal Conjectures submission 9317](https://github.com/google-deepmind/formal-conjectures/pull/9317). The direct result on #642 suffices independently of the later stronger claim.
- Searches of [humanfia/math](https://github.com/humanfia/math/tree/c037b16badc8e16c837b85910d387ff23b7449fc/erdos) and the [0thernes archive](https://github.com/0thernes/0thernes-research-archive/tree/858d82db19fe60556b0f1f3e5678366b8719a351) turned up no separate resolution.

I stopped at the prior-art check as requested. I checked the statement against the paper and Lean source. I did not rebuild the authors' Lean project or run new verification oracles.
