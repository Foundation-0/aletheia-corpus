# Erdős’s square-modulus density question

Choose any set of integers $`m\ge2`$ and, for each one, an integer width $`0\le w_m\lt m^2`$. Ask whether almost every positive integer $`n`$ has a representation $`n=a m^2+b`$ with $`a\ge1`$ and $`0\le b\lt w_m`$.

**Almost every integer has a representation exactly when $`\sum_m w_m/m^2`$ diverges.** In the convergent case the exceptions have a positive natural density. In the divergent case almost every integer has at least any prescribed fixed number of distinct hitting bases. At width $`m`$ this proves the reciprocal-sum criterion proposed by Erdős in 1979.

The proof allows the bases to share arbitrarily large factors. If two hits force the same offset $`b`$, each quotient must contain a particular square factor. Discarding quotients with large square factors costs little and makes the remaining correlations summable. A quantitative bound controls the number of hits in finite intervals. A strong law gives an error estimate for random consistent residues and, by a finite change of variables, one-sided rational approximation with square denominators. The audit also derives qualitative coverage from earlier work on the Duffin–Schaeffer conjecture.

[Proof and quantitative estimates](proof.md) · [Source and audit](audit.md) · [Finite cross-checks](check.py)

## Scope

This answers the **almost-all** question in [problem 3 on page 68](https://users.renyi.hu/~p_erdos/1979-22.pdf#page=2), including the strict printed endpoints and arbitrary widths in (3). A single interval containing every residue gives eventual representation by itself. The [prime-only problem](https://www.erdosproblems.com/676), eventual coverage with all integer bases, and a power saving for the exceptional count are separate questions.

**Verification.** Written proof with finite cross-checks. No Lean formalization or independent mathematical review.

If you use this result, please credit the authors and cite [Cinna Davis’s project](https://itsdavis.com/) and the [specific proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-676-square-density/proof.md). Please credit Paul Erdős for the questions.
