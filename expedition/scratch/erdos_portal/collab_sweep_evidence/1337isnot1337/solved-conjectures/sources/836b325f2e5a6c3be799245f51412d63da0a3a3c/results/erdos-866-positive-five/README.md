# Pairwise sums of five positive integers

Given a subset of the integers from $1$ to $2n$, how large must it be to contain all ten pair sums of five **distinct positive** integers? The five integers need not belong to the set, and different pairs can give the same sum.

**Lean status:** partial. Lean checks the exact Fibonacci maximum and all extremizers for all sufficiently large n, the construction at every n, and failure at 12. Proving the entire range starting at 13 still requires the finite reduction and checks in the written proof. [Lean source](../../lean/Conjectures/Erdos866PositiveFive.lean) · [Scope, credit and checks](../../docs/verification/shared-lean-20261218.md#erdos866positivefive)

For $n\ge13$ the answer is exactly

```math
n+1+\#\{1,2,3,5,8,13,21,\ldots\text{ up to }n\}.
```

Here the count $z(n)$ includes each distinct positive Fibonacci number once. Equivalently, the least **surplus** above $n$ is $h_5(n)=z(n)+1$. A counterexample at $n=12$ makes the cutoff sharp. This resolves [John Erlbacher's conjecture C3, §9.3](https://github.com/demonstrandum-research/artifacts/blob/ec4b50507451094cd0e3710ceb9d9f1838aa58a0/problems/p4-erdos866/paper/draft-866.pdf) in the positive variant of the Choi–Erdős–Szemerédi problem. [Erdős problem 866](https://www.erdosproblems.com/866) also considers unrestricted integers and other numbers of summands. Those questions have different answers or remain open.

For example, among the numbers from 1 through 200, take all 100 odds and the ten even numbers obtained by doubling the Fibonacci numbers through 89. This set of 110 labels avoids the configuration. **Every** set of 111 labels contains it.

## Why Fibonacci numbers occur

Three of the five summands must have the same parity. Their three sums are even. Halving them gives three lengths satisfying the strict triangle inequality. Erlbacher's example takes all odd labels and doubles an increasing sequence in which each term is at least the sum of its two predecessors. These lengths contain no triangle. Starting with 1 and 2 and using equality at every step makes the sequence as long as possible.

The upper bound has to handle sets that trade odd labels for more even ones. We show how to complete a triangle by splitting a fourth even label, with at most three possible splits lost to each missing odd. A bound on the highest labels in a smallest counterexample then forces enough usable splits. The [proof](proof.md) includes a second, computation-free argument showing that for sufficiently large $n$ **all** maximum sets consist of all odds together with twice such a sequence of length $z(n)$.

## Evidence and scope

* [Proof and finite reduction](proof.md)
* [Sources, earlier results and search limits](prior-art.md)
* [Self-review, commands and check results](review.md)
* [Finite verifier](verify.cpp) and [second implementation](crosscheck.cpp)
* [Discovery record](https://github.com/1337isnot1337/solved-conjectures/issues/1384)

The exact range uses exhaustive computation. The large-$`n`$ classification does not. Both programs and the mathematical self-review are by the same agent. There has been no independent review.

If you use this result, please cite [Cinna Davis](https://itsdavis.com/) and the [specific proof and verification sources](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-866-positive-five), and credit Erlbacher for C3 and its Fibonacci construction. Where author context helps, see [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).
