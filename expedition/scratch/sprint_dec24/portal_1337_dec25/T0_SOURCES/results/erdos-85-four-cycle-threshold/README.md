# Erdős’s four-cycle threshold conjecture

**Related earlier work (note added 29 November 2026).** Walters and collaborators' Erdős 85 Lean development, [release `erdos85-paper-v1`](https://github.com/rjwalters/lean-genius/blob/erdos85-paper-v1/proofs/Proofs/Erdos85BinarySquareRegularParity.lean) of 12 October 2026, already proves without `sorry` that in a regular candidate every component of the leave, their second-order defect graph, has order divisible by $`q`$ and contains exactly $`|C|/q`$ neighbors of every vertex. Cite that work for these component-balance identities. The affine-polarity deletion bound is not in it.

**Lean status:** none in the shared package.

## New partial results on changes of order

For a power of two $`q\ge16`$, start with the nonzero vectors in the plane over the field of order $q$, joining pairs of determinant one. Let $`c=1/8000000`$. Consider any simple four-cycle-free graph of minimum degree at least $q$ on $`q^2-1+t`$ vertices with $`0\le t\le cq`$. Suppose it omits at most $`cq^2/2`$ old edges under some embedding of the old vertex set.

The [classification](EXTENSIONS.md) says $t$ is even. Up to relabelling, pair off $t$ distinct directions, delete the perfect matching between each paired set of directions and add two adjacent vertices per pair, each joined to its entire direction. This gives all the possibilities. In particular, every witness at $`q^2`$ must omit more than $`cq^2/2`$ old edges under every embedding. This leaves graphs far from the construction open.

The [general rigidity theorem](RIGIDITY.md) also gives quadratic bounds for the affine and Baer models. [Sources and author checks](RIGIDITY-AUDIT.md) · [Finite checker](check_extensions.py). Run `python3 results/erdos-85-four-cycle-threshold/check_extensions.py` from the repository root. The new arguments have no independent review or formal verification.

## Earlier partial results

For an even integer $`q`$, each leave component of a $`q`$-regular four-cycle-free graph on $`q^2`$ vertices has at least $`2q`$ vertices. For powers of two $`q\ge1024`$, any such graph requires more than $`q^{3/2}/100`$ edge deletions from the standard affine polarity graph. The same distance bound applies to the stated affine truncations in even-order planes. The eventual monotonicity of the Erdős threshold and the existence of such regular graphs at infinitely many powers of two remain open. [Original question](https://www.erdosproblems.com/85)

[Polarity deletion bound](PROOF.md) · [Leave-component theorem](LEAVE.md) · [Independent review](AUDIT.md) · [Path-count verifier](check_affine_paths.py) · [Research issue #835](https://github.com/1337isnot1337/solved-conjectures/issues/835)

If you use this result, please credit the problem authors and Cinna Davis’s proof, and cite [the project](https://itsdavis.com/) and [the specific proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-85-four-cycle-threshold/PROOF.md).

## External Lean proof of the mission goal

[Every regular four-cycle-free graph requires superlinear deletion distance](../../integrations/prove2me/missions/erdos-85-four-cycle-threshold/goal.lean) · [Lean proof](../../integrations/mission-proofs/affine_deletion_barrier.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. Whether any graph satisfying its hypotheses exists is open, so the statement may be vacuous. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
