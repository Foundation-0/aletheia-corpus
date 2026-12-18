# Erdős–Graham dyadic irrationality problem

**Partial result on [Erdős 263(i)](https://www.erdosproblems.com/263).** Does every sequence of positive integers $b_n$ with $w_n=b_n/E_n\to1$ for $E_n=2^{2^n}$ have irrational reciprocal sum? The unrestricted question remains open.

The answer is **yes** for

```math
 b_n=\left\lfloor 2^{2^n}\left(1+\frac{c}{\sqrt{n+1}}\right)\right\rfloor
 \qquad(c>0),
```

including every irrational $c$. [Edwin Jongsma](https://github.com/dionyziuz/erdos263-palomar/blob/46ac8be49a7cc7075a37444ebf0c9c1d41db3e64/paper/main.tex#L559) singled out this case. The [short proof](algebraic-approximation.md) uses doubling to eliminate $c$. The proof even allows relative errors $O(\exp(-n^\theta))$ for any fixed $\theta>1/2$, by the [precision estimate](relations.md#precision-at-slower-scales).

More generally, let $B_a$ be any finite family of real polynomials and $\alpha_a>0$ arbitrary real exponents. Then the sum is irrational if for some $\epsilon>0$

```math
 w_n=1+\sum_a (n+1)^{-\alpha_a} B_a(\log(n+1))+O(e^{-\epsilon n}).
```

This follows from a criterion that also works for reciprocal logarithms and many sequences defined by recurrences. The [approximation and recurrence criteria](algebraic-bases.md) work for **every real algebraic base** $A>1$ in place of 2. The sparse estimates below refer specifically to base 2.

The proofs use two different kinds of information about the denominators.

* **On a whole tail**, [bounded-degree algebraic approximations](algebraic-approximation.md) of logarithmic height $o(n)$ and error exponentially small in $n$ would force an exact squaring relation under rationality. The next correction term and Ridout's theorem exclude that relation. The [general theorem](relations.md) deduces such approximations from linear recurrences on affine index sets, or from a two-variable irreducible polynomial relation at distinct slopes. The real coefficients can be transcendental.
* **At selected individual indices**, rationality forces [a spacing bound](spacing.md) and [a lower bound for the absolute error](quadratic-gap.md). For instance, $|b_n-E_n|\le E_n^{0.99}$ can hold at most $\log_2 N+O(1)$ times up to $N$. Even isolated errors below $\exp(\sqrt{\log E_n})$ occur only finitely often. These statements need no formula for the perturbation.

An arbitrary error of size comparable to $E_n/\sqrt n$ can escape both tests if the normalized denominators satisfy none of the required relations. The general case should be distinguished from the smooth square-root formula above.

## Evidence and credit

[Original question and prior work](sources.md) · [Proof checks and limitations](review.md) · [Exact arithmetic script](verify.py) · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/1377)

Written proofs by OpenAI Codex for Cinna Davis's collection. The finite calculations are supplemental. No Lean formalization. No independent mathematical review.

<details>
<summary>Citation and sources</summary>

If you use these results, please credit the authors and cite [Cinna Davis's site](https://itsdavis.com/), [this result](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/erdos-263-dyadic), the specific proof used and its [original sources](sources.md). For author context, Cinna Davis is on [GitHub](https://github.com/1337isnot1337) and [X (Twitter)](https://x.com/1337isnot1337).

</details>
