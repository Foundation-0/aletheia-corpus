# Short monochromatic odd cycles

How short an odd cycle must occur in one colour when the edges of a complete graph on $`2^k+1`$ vertices receive $`k`$ colours? This is [Erdős and Graham's question (iii), p. 526](https://users.renyi.hu/~p_erdos/1975-23.pdf#page=12), listed as [Erdős problem 609](https://www.erdosproblems.com/609). Write $`L(k)`$ for the least length guaranteed in every such colouring.

**Partial result.** For every $`k\ge1`$,

```math
 L(k)\le 16384k^2.
```

The estimate applies without hypotheses on the individual colour classes. It improves the $`O(k^{3/2}2^{k/2})`$ upper estimate of [Janzer and Yip](https://arxiv.org/abs/2506.14910). The [lower constructions](https://arxiv.org/abs/2402.10025) guarantee growth at least exponential in the square root of the logarithm of $`k`$. The true order is open.

The extra vertex matters. At $`2^k`$ vertices one can label the vertices by all binary strings of length $`k`$ and colour each pair by its first differing bit. Every colour class is then bipartite. The proof replaces each binary choice by a subspace of half the ambient dimension. It shows that if all odd cycles are too long, the tensor products of these subspaces must form a direct sum. Even one more vertex than the binary count makes that impossible.

[Written proof](PROOF.md) · [Sources and self-audit](REVIEW.md) · [Exact arithmetic checks](verify.py) · [Research thread](https://github.com/1337isnot1337/solved-conjectures/issues/1371)

**Verification.** No Lean formalization. The argument was developed with OpenAI Codex and self-checked. It has not received independent mathematical review or external refereeing. The finite checks test the construction and are unnecessary for the theorem.
