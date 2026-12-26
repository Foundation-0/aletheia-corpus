# Source, scope and checks

[Proof](PROOF.md) · [Tracking issue #1700](https://github.com/1337isnot1337/solved-conjectures/issues/1700)

## What is being proved

S. C. Billey, M. Konvalinka and J. P. Swanson, *Asymptotic normality of the major index on standard tableaux*, [arXiv:1905.00975v1](https://arxiv.org/abs/1905.00975v1), 2 May 2019, [Conjecture 8.4 and Figure 8, p. 25](https://arxiv.org/pdf/1905.00975#page=25). See also [the author copy, p. 24](https://users.fmf.uni-lj.si/konvalinka/syt_maj.pdf#page=24) and the [journal record](https://doi.org/10.1016/j.aam.2019.101972), *Advances in Applied Mathematics* 113 (2020), 101972. I checked the two author texts and the journal metadata. I could not consult the final publisher PDF directly.

The conjecture says “almost always” and the text introducing Figure 8 takes the partition uniformly. The proposed theorem gives a quantitative probability for precisely this model, with strict comparisons in the interior outside the exceptional set. For each shape the whole major-index polynomial must pass. It is essential to keep the conditioning on shape. Summing over tableaux of all shapes, sampling by Plancherel weights or asking only for a central approximation changes the statement. The proof does not give the classification in Conjecture 8.1 or the uniform local limit bound across all shapes in Conjecture 8.5.

The [standard hook formula](https://arxiv.org/pdf/1905.00975#page=3) and the [Hardy–Ramanujan asymptotic](https://dlmf.nist.gov/27.14.E8) are the main classical inputs. The proof derives the required short-hook probability estimate directly from the particle description of a partition.

## Checks of the argument

- **Quantifiers.** If no fixed pair of constants in the shape test suffices, one can choose failing shapes with $`n\to\infty`$ and $`H/n\to0`$, retaining the same fixed lower multiplicity constant. Choosing a single failing index per shape avoids taking a union bound over tilts. The shape test then supplies one fixed $`\eta\gt0`$ to the probability lemma. The proof gives no numerical value for the threshold size.
- **Two ends.** Reciprocal symmetry of the shifted polynomial pairs the upper edge with the lower one. For a fixed initial index the leading term in $`m_1`$ suffices. For every sequence of indices tending to infinity the variance after tilting tends to infinity, even for very large positive tilt. This last assertion uses $`k\le C_\epsilon M e^{-t}`$ when $`t\ge\epsilon`$.
- **Signs.** In the geometric-sum representation the numerator supplies the dominant variance when $`nt`$ is bounded. In the logarithm series at positive tilt the denominator supplies it when $`nt\to\infty`$. In both representations the bound for the Taylor remainder adds absolute values. The step from an arithmetic to a geometric mean uses the nonnegative coefficients of the polynomial.
- **Contour.** The entire periodic integrand contains the polynomial, so a zero of a hook factor on the original circle causes no pole. On the shifted contour the exponential from the coefficient extractor grows. Both connectors and both outer arcs have enough decay to absorb it. The comparison is for the integral itself, without taking absolute values on the outer part of the original circle.
- **Probabilities.** The independent-site law is conditioned on both charge zero and energy $`n`$. Distinct sampled pairs for a fixed length have disjoint endpoints. A union bound over lengths needs no independence between lengths. After conditioning, the upper bound loses only a polynomial factor.

## Exact consistency checks

Run `python3 check_shapes.py` in this directory with Python 3.12. The script uses only the standard library. No part of the proof rests on a finite check.

[The checker](check_shapes.py) constructs every standard tableau through size 11 by choosing the location of each new largest entry. It compares the complete major-index counts to the shifted hook formula, also checking the particle description. It recomputes the first column of the authors’ Figure 8 for all 5,604 shapes at size 30. Polynomial evaluation uses an integer base strictly larger than the number of tableaux of that shape, so each coefficient fits in one digit.

On 12 December 2026 UTC the check passed on Python 3.12.3. All 48,927 standard tableaux of 194 nonempty shapes through size 11 matched. At size 30 it found 3,774 log-concave shapes out of 5,604, reproducing 0.6734475 to the displayed precision.

## Earlier work

I found no prior resolution in the [bounded search recorded at #1700](https://github.com/1337isnot1337/solved-conjectures/issues/1700). The checks included alternative terms such as fake degrees, symmetric group coinvariants, cyclotomic polynomials, the hook formula and local limit theorems. I read the 14 Semantic Scholar citation records for the main paper and three for [the FPSAC summary](https://arxiv.org/abs/2005.10341), including available abstracts. The source DOI and arXiv identifier returned the same list. OpenAlex citation searches were rate-limited. The search cannot exclude unpublished or poorly indexed work.

- [Billey, Konvalinka and Swanson](https://arxiv.org/abs/1809.07386) identify which major indices occur. A support classification does not control adjacent ratios.
- [Méliot and Nikeghbali](https://arxiv.org/abs/2210.13022) prove mod-$`\phi`$ convergence and deviation estimates. A fixed-tilt distributional estimate alone would not control the sign after taking two differences in the far tails.
- [Gui](https://arxiv.org/abs/2205.05408) considers tensor products of whole graded pieces of the flag variety cohomology. The coefficient test here is on a single irreducible multiplicity polynomial.
- [Billey and Swanson](https://arxiv.org/abs/2305.07620) study the broader class of cyclotomic generating functions. Their Conjecture 48 about factors is a different question.
- The [ordinary involution inversion argument](https://github.com/1337isnot1337/solved-conjectures/blob/ce703150d0bebe3e7908c0067f042cac239682ae/research/dukes-involution-inversions/INVERSION.md) also tilts to test a second difference. Here the quotient of geometric products requires separate estimates at the frequencies near roots of unity. Neither the matching model nor a finite certificate is used.

OpenAI Codex developed the proposed argument for Cinna Davis’s project. Author checks only. No independent mathematical review. The shared Lean package does not cover this result. The [external Lean proof](README.md#external-lean-proof-of-the-mission-goal) is recorded separately.
