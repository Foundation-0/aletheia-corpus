# Scope, sources and self-audit

## Claim and dependencies

The target is [A. Volkmann, arXiv 2609.37262v1, formula (1)](https://arxiv.org/pdf/2609.37262v1#page=1). The quantifier is every $`r\ge0`$. A single longer avoiding list disproves it. This is the **small** Davenport constant, with repetitions allowed and every ordering of every nonempty selection tested. An avoidance result in a fixed order would not suffice.

* The [numerical proof](PROOF.md) gives an explicit list in rank 1,673. Disproof at that rank needs only the construction and its finite checks. The exact value and propagation use [Volkmann, arXiv 2611.31324v1, Theorem 1](https://arxiv.org/pdf/2611.31324v1#page=1). The encoding of labels follows Section 3 of that preprint.
* The [second proof](REALIZATION.md) shows why some such list has to exist. It uses Theorem 2 of the same preprint, including its finite quadratic obstruction. The converse realizes the obstruction using indexed Boolean solutions. [Volkmann’s December manuscripts](https://doi.org/10.5281/zenodo.25151812) independently give this criterion in terms of quadratic moments. The realization argument does not depend on the new equation file.
* The result leaves intact the [one-plane theorem](https://arxiv.org/abs/2609.19810), the [twelve-term exclusion](https://arxiv.org/abs/2609.22972), the [exact low ranks](https://arxiv.org/abs/2609.37262) and [central compression](https://arxiv.org/abs/2611.23280). The list has 62 noncentral occurrences and 3,295 central occurrences. No sharp transition rank is claimed.

## How the equation file was obtained

I searched on a set of 31 types, using ternary linear algebra on the constant, linear and quadratic moments of spatial multiplicity vectors. The useful relation assigned weights to 220 commuting and triangular profiles. The weighted first and second moments vanished and the total triangular weight was $`-1`$ in the field of three elements. The zero spatial profile can adjust the total weight. I decomposed the resulting changes of signed counts into differences of parallel three-point line sums as in the [realization argument](REALIZATION.md).

I used linear forms isolating pairs of solutions to implement the changes. To shorten the final list I also used forms isolating three solutions with the same label. A split in the height coordinate separates remaining commuting solutions. The equation file specifies each form explicitly. No general assertion about isolating triples or about the optimization is needed. Verification starts with the equations themselves.

## Checks of the proof

1. The empty solution extends only by 00 and cannot acquire a label. The induction isolating pairs uses the two different signs of the new difference coordinate. If both targets are new children, they must have different parents. A form isolating a pair need never be found by search in the existence proof.
2. Congruence of signed counts is insufficient for avoidance. The proof handles a surplus of three occurrences at one label using a split of direction zero. It deals with the remaining pairs by midpoint closure. It never removes a bad occurrence just because its signed coefficient cancels.
3. The coordinate inclusion absorbs four quotient constraints because its composite with the type map is invertible. No quotient equation is discarded. Each multiplicity is forced as an integer in $`\{0,1,2\}`$ by its residue. This also handles a selection involving no columns of the second kind.
4. The checker builds all solutions from the three free bits, recomputes every final label from its selected columns, and tests all distinct orders, including the empty type list. I also replayed the equation file by a separate transposed bit set calculation. This gave the same 3,738 solutions other than zero, with 451 distinct labels.
5. A separate C++ check began with the exported group rows. I recovered the quotient constraints by applying the type map to the first 31 radical coordinates and inverting the four pivot images. I enumerated the solutions, summed the actual central rows, reconstructed the required noncentral terms and tested every distinct order. This gave the same 131,234 orders with solution multiplicity and no identity. The [Python checker](check.py) reproduces the finite test with the standard library alone.

The SHA-256 digest of [equations.txt](equations.txt) is `7350ac7a9d75eef7250077677d8b395daa8a875ae0d5a70151e44c63d0d9307c`. The 3,357 exported rows, with one LF line ending apiece and no header, have digest `18ad7d8a2a58e82c2104c7cb4a479da1693d76210860710dff2fa074c9d2057d`.

## Bounded priority search, 11–12 December 2026

During the 11–12 December search I found no public announcement of Volkmann’s December arXiv submissions. His manuscripts became public on Zenodo on 13 December. The [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1573) records the entry and continuation checks. The [previous research note](https://github.com/1337isnot1337/solved-conjectures/tree/111d688cfb20083edb94a64cfc314ad387b0a34f/research/extraspecial-davenport) concerned necessary conditions.

* I checked the primary papers, versions, author records, arXiv, Crossref, available forward citations and indexed results for extraspecial groups, product-one-free sequences, the small Davenport constant, ternary subset sums, forbidden targets, the author and source numbers. [Godinho, Lemos and Neumann](https://doi.org/10.1016/j.disc.2026.115060) study the generalized Davenport constant. [Pop, Rad and Ţurcaş](https://arxiv.org/abs/2611.20197) concern abelian groups. Neither source gave a resolution of the target in this search. The November preprint leaves it open in Section 4.
* I checked both permanent branches, issue and PR records, GitHub repositories, DataCite including Zenodo, ResearchGate, figshare and Valency Hub, Hexagon, Palomar, the [aiXiv record](https://aixiv.online/problems/small-davenport-constant-of-e-2-times-c-3-r), the Kourovka notebook and Wikipedia’s problem list. This is neither a numbered Erdős problem nor an OEIS conjecture.
* The repository venue checks included Omega tracker records, Principia Math problem and solution files at `a1b3371`, Lee Marshall’s results and releases, Formal Conjectures, Mathlib, open-math-agents, the Justin Sun Prize, the OpenAI manuscript index, mathdiscoveries.org, erdosproblemaday.com, graph-theory-AI, open-problems-catalog and count-ex-machina. Other Davenport entries included consecutive selections, boxes and relative zero sums.
* Coverage is bounded. Some OpenAlex and Semantic Scholar citation calls were rate-limited, two large GitHub tree listings were truncated, and direct social search was inconclusive. Records may have indexing delays. This audit cannot guarantee priority.

## Andreas Volkmann’s independent disproof

Volkmann’s [submission history](https://doi.org/10.5281/zenodo.25220790) reproduces redacted excerpts from his arXiv receipts. The 4 December 2026 abstract describes a list of length 3,673 at rank 1,831. The 5 December revision gives length 343 at rank 166. These dates document submission. The project [released its rank-1,673 construction on 12 December](https://github.com/1337isnot1337/solved-conjectures/tree/830dca49cbc4ed0c1908702b8ac194e28962661e/results/extraspecial-davenport).

On 16 December 2026 we checked the archive digests and reran Volkmann’s verifiers with Python 3.12.3.

* In the [13 December archive](https://doi.org/10.5281/zenodo.25151812), `verify.py` passed for both manuscripts. At rank 166, `verify.py` and `graph_check.py` each found 4,377 nonempty selections with zero vector sum. None admitted an ordering with product one.
* In the [15 December archive](https://doi.org/10.5281/zenodo.25222814), `verify_all.py` matched both rank-31 lists to the printed coordinates. For each list it checked 298 nonempty selections with zero vector sum and 14,415 orders of the noncentral indices. None gave the identity.

These checks concern Volkmann’s certificates. This project’s own proofs remain self-checked, without independent mathematical review or Lean verification. The [owner’s temporary review exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264) applied to the original publication.
