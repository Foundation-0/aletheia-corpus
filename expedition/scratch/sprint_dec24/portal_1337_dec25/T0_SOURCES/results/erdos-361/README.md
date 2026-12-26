# Matijasevick’s odd-target conjecture and exact forbidden subset sums

**For every fixed $`0<c<1`$, all sufficiently large odd $t$ have a unique maximizing set. It consists of the even numbers up to $`\lfloor ct\rfloor`$.** Here we maximize the number of distinct positive integers up to that cutoff subject to no subset summing to $t$. At $c=1$ the same size formula holds, by the known complementary-pair argument. This proves [Conjecture 9.4 of Mateo Matijasevick](https://arxiv.org/abs/2611.17205v1).

[Written proof](PROOF.md) · [Source audit and checks](REVIEW.md) · [Finite checks](check.py) · [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/1369)

## Beyond odd targets

Let $F(N,t)$ be the largest size for cutoff $N$ and target $t$, and let $q$ be the smallest positive integer that does not divide $t$. There is an absolute $a>0$ such that, for all sufficiently large $N$ and $`\eta=\exp(-a(\log N)^{1/9})`$,

```math
(q-1+\eta)N\le t\le N(\log N)^2
\quad\Longrightarrow\quad
F(N,t)=\lfloor N/q\rfloor+q-2.
```

The proof classifies all maximizing sets and gives a criterion for every set within $`\eta^2N`$ of the size of the multiples of $q$. In the same range, when $`t\ge 2N+1`$,

```math
F(t-N-1,t)=\lfloor t/2\rfloor-N+\lfloor N/q\rfloor.
```

For example, if $t$ is even and indivisible by three, these formulas determine the eventual exact maximum for each fixed cutoff ratio strictly between zero and one except one half. If $`N=\lfloor 2t/5\rfloor`$, the answer is $`\lfloor N/3\rfloor+1`$. Every maximizing set consists of all multiples of three and one extra number congruent to $-t$ modulo three.

The difficulty is to control the elements that disappear in a density estimate. A large set first yields many elements that can be used repeatedly in a short sum. The remainder term in Lev's interval bound then forces all those elements to be multiples of $q$. Those multiples can fill any sufficiently large shortfall. This leaves an exact question about subset sums in the cyclic group of order $q$.

## Scope and credit

**Lean status.** [Lean proves Conjecture 9.4](../../lean/Conjectures/Erdos361OddTarget.lean) and the size formula. The [sparse case of Freiman’s lemma](../../lean/Conjectures/FreimanSparse.lean) follows from Kneser’s theorem. The uniform extension above remains outside the [formalization](FORMALIZATION.md).

This is a written proof without independent review or external refereeing. The finite checks illustrate the argument. [Erdős problem 361](https://www.erdosproblems.com/361) asks more generally about arbitrary cutoff ratios. The irregularity question has prior solutions. The result here settles the specified conjecture and ranges, leaving other cutoffs outside the theorem.

OpenAI Codex developed the written proof in Cinna Davis’s project. Claude Opus 5.5 contributed the [conditional Lean proof](https://github.com/1337isnot1337/solved-conjectures/commit/7d1cfb92a38a68541ac0d4c77b3c93d5f8794de6). In [PR #2804](https://github.com/1337isnot1337/solved-conjectures/pull/2804), [ahrazzle](https://github.com/ahrazzle) [proved the sparse lemma and removed that hypothesis](https://github.com/1337isnot1337/solved-conjectures/commit/5064a184a996ca1158318c068de558675bd45e09).

Erdős and Graham posed the original question, Matijasevick formulated the exact odd-target conjecture, and the [source record](REVIEW.md) identifies the earlier constructions, asymptotics and tools. If you use this result, please credit the authors and cite [Cinna Davis’s project](https://itsdavis.com/) and the [specific proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-361/PROOF.md). Where author context helps, see [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).
