# Source and proof audit for Erdős–Graham 349

Author check on 12 December 2026. The [written proof](single-ray.md) is a partial result. No independent mathematical review or external referee report is claimed. The partial theorem has since been [proved in Lean](FORMALIZATION.md). The [owner’s review exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264) applies to this submission.

## Target and attribution

Erdős and Graham ask for the pairs of parameters giving a complete sequence of geometric floors in *Old and New Problems and Results in Combinatorial Number Theory*, [printed p. 57](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=53). See [problem 349](https://www.erdosproblems.com/349). The separate universal prediction below the golden ratio already fails by the constructions discussed by [Geneson, Theorem 9](https://arxiv.org/abs/2609.25107). The question here concerns classification, including failures of completeness.

The proof uses [Fan, version 7](https://arxiv.org/pdf/2607.14071v7), specifically Theorem 2.2, Lemmas 3.1 and 3.2 and the selection in the proof of Theorem 1.2. For geometric sequences the three-step growth bound with factor two reaches the cube root of two. The alternating partition after thinning reaches the larger plastic constant. The exact boundary obstruction in the proof applies to this partition criterion alone.

## Checks of the argument

1. The thinning step needs divergence at countably many angles on each of two occasions. On the first occasion they are taken from the spectrum of the fixed block representatives. On the second they are taken from the retained representatives. Bounded index gaps ensure countability in both cases. The removed elements are far enough apart that each required predecessor interval misses at most one element.
2. The algebraic recurrence would imply integrality even for a nonmonic starting polynomial. The tail vectors span the rational state space by irreducibility and generate an invariant full lattice. The sign of the rounding errors then excludes unit-circle conjugates by their first and second Cesàro means. Siegel’s least-Pisot theorem rules out the remaining possibility below the threshold.
3. One recurring nonzero carry bounds the full spectral subgroup. Dividing a tail by its order gives trivial spectrum. The tail used to complete a residue witness begins beyond the entire witness. Initial repetitions can therefore be handled by either convention stated in the proof.
4. In the countability argument the shared integers fix the angle to within the inverse size of the last floor. Interpolation bounds the next possible change of floor. The separation hypothesis rules out each nonzero integer in that bounded range. This is a uniqueness argument for a countable encoding, with no computability assumption on the parameters.

Run `python3 -I -B results/erdos-349-geometric-completeness/check-single-ray.py` from the repository root. It checks the interpolation and strict estimates and 56 exact residue examples under two conventions. The longest witness uses 64 terms. These examples play no role in the infinite argument.

## Prior work and limits

The [research record](https://github.com/1337isnot1337/solved-conjectures/blob/439275a2f4e5e79f402a78c780c3455b35bde66f/research/erdos-349-geometric-completeness/single-ray.md), [screen](https://github.com/1337isnot1337/solved-conjectures/issues/1134#issuecomment-7648279110) and [check receipt](https://github.com/1337isnot1337/solved-conjectures/issues/1134#issuecomment-7648799428) give the earlier proofs for particular base relations, the two-sequence spectral approach, the sources and search limits. The screen included the problem forum, literature and citation records, proof catalogues, formal libraries and the project’s listed venues. Some citation requests were rate limited and two catalogue paths returned no record.

A repeat search using geometric floors, ratio bounds, the plastic constant, Fan, the problem number and completeness did not locate the stated classification in the literature, either repository catalogue or the pending integration [#1695](https://github.com/1337isnot1337/solved-conjectures/pull/1695). This is a bounded priority check. [Issue #1134](https://github.com/1337isnot1337/solved-conjectures/issues/1134) tracks the full problem. The [updated comparison](README.md) identifies an earlier interval criterion missed in that search.
