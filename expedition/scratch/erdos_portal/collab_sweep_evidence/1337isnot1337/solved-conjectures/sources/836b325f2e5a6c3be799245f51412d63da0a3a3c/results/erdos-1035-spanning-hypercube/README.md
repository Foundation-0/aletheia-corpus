# Erdős’s spanning hypercube problem

**Positive answer to [Erdős 1035](https://www.erdosproblems.com/1035).** There is a constant $`c>0`$, independent of $`d`$, such that every graph on exactly $`2^d`$ vertices with minimum degree greater than $`(1-c)2^d`$ contains a spanning $`d`$-dimensional cube.

**Lean status:** partial. The Hall criterion on unused vertices is equivalent to a spanning cube. A uniform bound in all large dimensions suffices for every dimension and finite vertex type. The shared proof takes the large-dimension construction as a hypothesis. [Lean source](../../lean/Conjectures/Erdos1035Spanning.lean) · [Scope, credit and checks](../../docs/verification/shared-lean-20261218.md#erdos1035spanning)

**External Lean proof.** [Will Howe, Grant Huffman, Jensen Kohlmeyer and Liam Kruer](https://github.com/Ghuffy1/erdos-1035/blob/a02763479f438d594f013702d746c251490cf29b/README.md#related-work) cite this project’s strategy and contemporaneous proof. Their [Lean proof](https://github.com/Ghuffy1/erdos-1035/blob/a02763479f438d594f013702d746c251490cf29b/Erdos1035.lean#L6018-L6025) uses uniform completions and joint moments to prove the same theorem. The argument here uses a weighted permutation and pair measures. [Source comparison](../../docs/verification/prior-art-audit-20261214/lean-credit.md).

[Written proof](proof.md) · [Source and prior work](sources.md) · [Mathematical audit](audit.md) · [Finite checks](check.py) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1151)

A vertex of the cube is a binary word. Each of its $`d`$ neighbors changes one bit. We need to assign the words to the vertices of the given graph so that every one-bit change gives an edge. The graph and the cube have the same number of vertices, so every vertex has to be used exactly once.

## Why shared choices help

If we place the odd words first, the possible images of each even word are the common neighbors of $`d`$ already placed vertices. High minimum degree alone gives little control over this intersection when $`d`$ grows. For example, split each side of a complete bipartite graph into $`m`$ equal classes and delete the edges between corresponding classes. Each vertex loses only a $`1/m`$ fraction of its neighbors. Yet any collection meeting all $`m`$ classes on one side has no common neighbor on the other.

The proof gives nearby words shared provisional choices. It adjusts the number of choices in regions where the intersections would be too small. A weighted random permutation places the odd words. Each even word then has a measure on **pairs** of possible images. Bounds on these pairs control how many words could be confined to the same small set of vertices. A separate estimate ensures that even the least accessible vertices can be used. Hall's theorem completes the assignment.

For all sufficiently large $`d`$, the proof gives the stronger bipartite statement with parts of size $`2^{d-1}`$ and at most a $`10^{-200}`$ fraction of missing neighbors across at each vertex. It gives no sharp threshold. A random balanced split and a further reduction of the constant handle the original all-dimensions question.

## Credit and verification

The question is due to [Paul Erdős](https://doi.org/10.1080/16073606.1993.9631741). The argument was developed in Cinna Davis’s project with OpenAI Codex. It builds on the hidden-label and Hamming-ball methods of the [OpenAI hypercube Ramsey paper](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/preprints/The-hypercube-Ramsey-number-has-linear-order-September-23-2026/paper.pdf). The [source record](sources.md) explains which parts of the exact-order problem require further arguments.

This is a written proof with an author self-audit and supplementary finite checks. The written argument has received no independent mathematical review or external refereeing. The external argument establishes the same theorem by a different method.

If you use this result, please credit the authors and cite [Cinna Davis’s project](https://itsdavis.com/), the [specific proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-1035-spanning-hypercube/proof.md) and the original problem. Where author context helps, please link to Cinna Davis on [GitHub](https://github.com/1337isnot1337) and [X (Twitter)](https://x.com/1337isnot1337).
