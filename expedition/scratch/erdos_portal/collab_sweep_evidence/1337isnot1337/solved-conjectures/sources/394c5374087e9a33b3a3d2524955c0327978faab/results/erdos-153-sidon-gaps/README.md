# Erdős–Sárközy–Sós on gaps in Sidon sumsets

**Lean status:** none.

**Partial result on an open problem.**

For a finite integer Sidon set $A$ of size $n$, list its distinct unordered sums $`s_1\lt\cdots\lt s_t`$, including $`2a`$ for each mark $a$. Here $`t=n(n+1)/2`$. [Erdős, Sárközy and Sós, *On Sum Sets of Sidon Sets, I*, Problem 2, p. 345](https://real.mtak.hu/110604/1/1-s2.0-S0022314X84710407-main.pdf#page=17) ask whether the following quantity must tend to infinity as $`n\to\infty`$.

```math
 Q(A)=\frac1t\sum_{i=1}^{t-1}(s_{i+1}-s_i)^2 .
```

The [unrestricted conjecture](https://www.erdosproblems.com/153) remains open. We give a construction controlling the entire distribution of gaps and prove divergence under several structural hypotheses. All gaps are measured on the integer line, including both ends of the sumset.

## A construction for every large size

Write $`N_A(h)`$ for the number of consecutive gaps of length at least $h$. For each sufficiently large $n$ there is **one** integer Sidon set of size $n$ and diameter $`O(n^2)`$ for which

```math
 N_A(h)\asymp n^2/h^2\quad(1\le h\le cn),\qquad
 N_A(h)\ll n^2/h^2\quad(h\ge1)
```

with an absolute $c>0$. Its mean square is comparable to $`\log n`$. For the same sets the average of the gaps raised to the power $r$ stays bounded at every fixed $`0\lt r\lt2`$, and has order $`n^{r-2}`$ at every fixed $r>2$. Three families of marks produce two arithmetic progressions per row of the sumset. Counting when both progressions miss a window gives simultaneous control over all window lengths.

[Distribution theorem](GAP-TAIL.md) · [Proof audit and sources](tail-review.md) · [Integer tests](check_tail.py)

## Restrictions on a possible counterexample

* [Triple relations](TRANSFER.md). Take a positive-density subset of a $k$-element Sidon set in a finite abelian group of order $`k(k-1)+1+o(k^2)`$. If an injective map to the integers gives a Sidon set and preserves equalities of three-term sums, its mean square must diverge. The result allows $`o(n^2)`$ errors in sum values and $`o(n^4)`$ exceptional ordered relations. [Audit](transfer-review.md) · [Tests](check_transfer.py)
* [Structured subsets](EXPONENTIAL-PATTERNS.md). Start with the indicated integer exponential graph restricted to a low-digit interval, allowing sublinearly many omissions. Alternatively, cut a near-perfect cyclic Sidon set into one period. Even after adding arbitrary marks that preserve the Sidon property, the mean square diverges when the new size is at most a constant times the retained size. The quantitative bounds allow some larger extensions as well. [Audit](pattern-review.md) · [Tests](check_patterns.py)

The [same paper's Problem 5](../johnson-nearly-sidon-blocks/README.md) concerns block counts for nearly Sidon sets. Those examples allow repeated sums. Here every unordered sum has exactly one representation.

## Verification and credit

[Reproduction commands](../../docs/verification.md#sidon-sumset-gaps) · [Research history](https://github.com/1337isnot1337/solved-conjectures/blob/7e151056b364e90b2e51eb04faaea5e29559e904/research/erdos-153-sidon-gaps/README.md) · [Tracking issue 783](https://github.com/1337isnot1337/solved-conjectures/issues/783)

Cinna Davis with OpenAI Codex, December 2026. Written proofs with finite Python cross-checks. No independent mathematical review, external refereeing or Lean verification.
