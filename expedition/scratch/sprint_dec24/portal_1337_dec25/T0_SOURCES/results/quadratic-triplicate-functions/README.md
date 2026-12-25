# Order-three symmetry in quadratic 3-to-1 functions

[Projection proof](PROOF.md) · [Radical test](RADICALS.md) · [Enumeration](check.py) · [Spectrum and stability checks](check_radicals.py) · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/1885)

**Partial results on [Budaghyan, Ivkovic and Kaleyski, *Triplicate functions*, Conjectures 1 and 2](https://doi.org/10.1007/s12095-022-00587-2).** Let $`F`$ be a quadratic map on the $`2m`$-dimensional binary space, taking zero only at zero and each other attained value exactly three times. Does every nonzero fibre sum to zero? For each pair of nonzero fibres, can any chosen pair of members be extended to a matching for which the three sums form a fibre? Call two fibres compatible if they satisfy this second condition.

The following conclusions hold for $`m\ge3`$. Write $`Q=2^{2m}`$.

* If a projection of $`F`$ dropping **two output bits** is unchanged under a fixed-point-free order-three linear map of the inputs, so is $`F`$. The two-bit assertion can fail in dimension four.
* If **one fibre** has more than $`19Q/192-1`$ compatible neighbours, then the entire partition is the orbit partition of a single linear order-three map. Both conclusions conjectured in the paper then hold. In particular, any failure of the second conjecture has compatible-pair density at most $`(19Q/192-1)/((Q-1)/3-1)`$.
* Even one compatible pair forces both fibres to have zero sum. A fibre that violates the first conjecture is therefore isolated in the compatibility graph.
* A second test uses all scalar quadratic forms $`aF(x)+bF(y)+cB(x,y)`$ on two inputs, where $`B`$ is the polar form of $`F`$. The stronger conjecture on a given map is equivalent to **none of these forms being balanced**. A failure gives a witness on the radical, and for each fixed nonzero $`x`$ at least $`Q/4`$ partners $`y`$ then admit witnesses.

The projection proof uses the image parameters in the source paper, the weight gap for quadratic traces over the four-element field and a count of how two split orbits use input differences. It recovers a candidate symmetry by linear algebra from just one triple.

Neither the existence of a symmetric projection nor the required number of compatible neighbours is known here in general. I have not established the absence of balanced forms either. Both unrestricted problems remain open.

## Sources and prior work

I used the [published version, Definitions 4–6 and Conjectures 1 and 2, pp. 48–50](https://link.springer.com/content/pdf/10.1007/s12095-022-00587-2.pdf#page=14) and the [preprint](https://opencryptology.org/2021/1387/versions/20211015T083908Z.pdf#page=11). The first source gives the partial difference set parameters, proves the first property from the second under disjointness and observes both for canonical triplicates. [Ivkovic and Kaleyski](https://opencryptology.org/2022/666/versions/20240114T061334Z.pdf#page=12) study reconstruction of linear equivalence. [Bellini, Section VII](https://arxiv.org/pdf/2611.18358#page=16) studies the Hermitian description with a scalar symmetry in dimension ten. [Calderini](https://arxiv.org/abs/2612.15617) studies specific bivariate families. None of those results implies the two-bit or local criteria for arbitrary quadratic 3-to-1 maps.

The [12 December 2026 issue record](https://github.com/1337isnot1337/solved-conjectures/issues/1885) describes the bounded prior-work screen on both repository branches, issues, PRs, citing papers, author pages, preprint and proof databases and other project venues. I also checked projected symmetry, switching, normal spreads, radical partitions and order-three self-equivalence. I found no prior determination of these criteria. The [single-change problem](https://github.com/1337isnot1337/solved-conjectures/issues/1613), [APN powers](https://github.com/1337isnot1337/solved-conjectures/issues/1722) and [plateaued exclude multiplicities](https://github.com/1337isnot1337/solved-conjectures/issues/1753) concern distances or representation counts.

**Lean status:** partial. [@FarzanAhmedHossain](https://github.com/FarzanAhmedHossain) formalized the projection theorem, the local criterion and part of the radical test with Claude Sonnet 5.6. The implication from condition 4 to condition 2 remains a written proof. [Lean scope and checks](FORMALIZATION.md)

## Author checks

Run `python3 -I -B check.py` with Python 3.12 or newer and assertions enabled in this directory. It checks the four split-line counts in a three-coordinate model and all 48 competing-pair patterns in the last case, allowing endpoints with identical images in the coordinate model. It independently enumerates every linear action satisfying $`J^2+J+I=0`$ on the binary cube maps in dimensions four and six. The counts by dimension of the change space, starting at zero, are

| Input dimension | Actions | Counts |
| --- | --- | --- |
| 4 | 112 | 2, 0, 20, 30, 60 |
| 6 | 111104 | 2, 0, 0, 0, 672, 3906, 106524 |

The proof does not rely on this enumeration. The weight equality checks treat dimensions six, eight and ten separately. The [local argument](PROOF.md#from-local-triple-summation-to-a-global-symmetry) uses the rank bound for all two-bit projections, including arbitrary linear choices of output basis. Neither argument assumes the fibres already sum to zero.

The [second proof](RADICALS.md) counts witnesses, proves a stability lemma for quadratic maps that take most inputs into their own span, and excludes the possible rank-one correction by the projection theorem. I also checked work on component radicals, quadratic maps of special groups, range-compatible maps and the minimum weight theorem for binary Reed–Muller codes. [Julsgaard, Section 5](https://aixiv.online/pdf/2612.03215#page=10) treats a specified spread and, in Proposition 5.3, invariance up to affine terms. The doubled test has no such hypothesis.

Run `python3 -I -B check_radicals.py` for two additional checks. First, in dimension five, a change of basis reduces all proposed exceptional sets of size less than eight to a list of 604 sets with possible repetitions. Solving the full linear constraints for quadratic maps with zero constant term gives dimension six in 600 cases and seven in the four allowing a correction. There are 3,720 distinct correction supports before the change of basis. Second, on four input bits the check enumerates all 4,096 mask triples per function. The cube has no balanced form. Two controls that violate the singleton hypothesis give 948 and 840 balanced forms, with total radical sizes 5,376 and 4,800 respectively. The checker compares the direct radical witnesses against the pair test. These controls test the counting identity alone.

OpenAI Codex wrote and checked the original proofs in Cinna Davis’s research session. The written proofs have had no independent human review.
