## Summary

Let $M(N,k)$ be the maximum length of a word over an ordered
$N$-letter alphabet in which every nonempty contiguous factor
contains its minimum and its maximum at most $k$ times each.
For $N,k\ge1$,

$$
M(N,k)=(k+1)^{\lfloor N/2\rfloor}
      +(k+1)^{\lceil N/2\rceil}-2.
$$

The proof encodes each letter by its ascending and descending ranks.
Counting each rank since the last strictly smaller rank captures the
factor condition in the respective projection. For any split
$N=a+b$, `Extremes.cut` bounds the length plus two by
$(k+1)^a+(k+1)^b$. A balanced split gives the desired upper bound.

The construction starts with $W_0=\epsilon$ and $W_1=0^k$.
Writing $V$ for $W_N$ shifted by one, the recurrence
$W_{N+2}=(V\,0\,(N+1))^k V$ attains equality in the bound.
`Extremes.sharp` proves legality, the exact length and maximality.
The independent oracle computes the optimum from suffix states and
tests the constructively obtained words directly against the
contiguous-factor condition.

Publication priority remains unconfirmed.

## Verification

An `Init`-only Lean 4.36.0 proof compiled with warnings treated as errors and passed kernel replay in both ordinary and fresh environments. All 11 theorems depend only on `propext`, `Classical.choice` and `Quot.sound`. The theorems `Extremes.proj` and `Extremes.size` omit `Classical.choice`. Source audit found zero proof placeholders, custom axiom declarations or native decision calls. The Python oracle contains zero assertion statements and uses exact arithmetic throughout. All three execution modes produced identical successful output. Checks cover 26 exhaustive parameter pairs, 125 additional construction checks, 49 one-symbol extension rejections and 12 single-extremum violation controls per execution.

The study is in `studies/minmax-multiplicity-avoidance-words/`. It includes the proof, axiom audit, independent oracle, pinned toolchain, headliner entry and SHA-256 manifest.
