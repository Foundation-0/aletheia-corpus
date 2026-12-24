# Erdős’s minimum overlap problem

**Partial theorem.** A finite table of first and second moments gives lower approximations to the unrestricted minimum-overlap constant. Controlling the variances of moving window masses permits reconstruction of a balanced profile with error of order $`n^{-2/3}`$ on an $`n`$-cell grid. A separate test using two prefix masses excludes every reweighting of 262 published profiles whose averaged overlaps stay at or below 0.382. The exact constant remains open. [Proof](PROOF.md)

**Lean status:** none. The written argument received independent mathematical review. The rational checker reproduces the finite exclusion and tests the reconstruction on balanced step profiles. [Review and sources](REVIEW.md) · [Verifier](verify.py) · [Direction certificate](prefix-direction-cover.json)

Erdős asked how often a single signed difference must occur in a balanced partition of the first $`2N`$ positive integers. Haugland’s limit and the continuous formulation identify the sharp asymptotic guarantee with the constant studied here. [Erdős, section 18](https://www.renyi.hu/~p_erdos/1961-22.pdf#page=11) · [White, equations (1.1) and (2.1)](https://arxiv.org/pdf/2201.05704)
