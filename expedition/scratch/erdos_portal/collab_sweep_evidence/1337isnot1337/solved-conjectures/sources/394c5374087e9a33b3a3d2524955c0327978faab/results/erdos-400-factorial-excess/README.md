# Erdős and Graham’s factorial excess

**Partial resolution of [Erdős problem 400](https://www.erdosproblems.com/400).** For two factorials both the typical and the average excess have the sharp coefficient $1/\log 2$. For three or more factorials the two asymptotic questions remain open.

For a fixed $k\ge2$, maximize $`a_1+\cdots+a_k-n`$ over positive integer arguments with $`a_1!\cdots a_k!\mid n!`$. Denote the maximum by $g_k(n)$. [Erdős and Graham, 1980, p. 77](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=73) asked how this maximum grows for typical inputs and in the mean.

## Two factorials

For every $\epsilon>0$,
```math
\#\{n\le x: |g_2(n)-\log_2 x|>\epsilon\log_2 x\}=o(x),
\qquad
\sum_{n\le x}g_2(n)\sim x\log_2 x.
```

There are only about $\log_2 n$ available binary carries. The proof keeps almost all of them and uses the remaining choices of binary digits to obtain enough carries at every odd prime. The main difficulty is to do this at 3 and 5 at once. The proof bounds the Fourier entropy of two carefully chosen carry distributions and compares their combined cost with the decay from the free binary positions.

[Two-factor proof](two-factors/README.md) · [Entropy bounds](two-factors/entropy.md) · [Compression](two-factors/compression.md) · [Scale averaging](two-factors/transfer.md) · [Verifier](two-factors/verify.py)

## Any fixed number of factorials

Write $`C=3/\log 12+\delta`$ for an absolute $\delta>0$ and $h=k-1$. For each fixed $k$ the following excesses are attainable with the first $h$ arguments identical.

* In $[X,2X)$, an excess of $`\lfloor hC\log X\rfloor`$ outside $`O_k(X^{1-\eta_k})`$ inputs, for some $\eta_k>0$.
* For $k\ge3$, an excess of $`\lfloor(h-1)C\log n\rfloor`$ at every sufficiently large $n$.

[Proof with repeated arguments](general.md) · [Exact arithmetic checks](check.py)

## Verification and credit

The two-factor proof is computer-assisted. The general bounds have a written proof. This work has no Lean formalization, independent mathematical review or peer review. [Self-review and verification](REVIEW.md) · [Earlier work and priority search](SOURCES.md) · [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/1394)

<details>
<summary>How to cite this result</summary>

If you use the argument or the checks, please credit Cinna Davis for directing the research and OpenAI Codex for proof development and computation. Cite [Cinna Davis](https://itsdavis.com/) and [this result](https://itsdavis.com/solved-conjectures/results/erdos-400-factorial-excess/), linking the exact proof or verifier you used. Please credit Erdős and Graham for the question and the cited authors for their earlier work. Where author context helps, link to Cinna Davis on [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).

</details>
