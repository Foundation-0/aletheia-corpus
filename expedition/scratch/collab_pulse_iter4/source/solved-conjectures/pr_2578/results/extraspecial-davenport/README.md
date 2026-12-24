# Volkmann’s small Davenport conjecture

**Andreas Volkmann independently disproved his all-rank formula.** His [arXiv submission history](https://doi.org/10.5281/zenodo.25220790) records a counterexample at rank 1,831 on 4 December 2026 and a revision at rank 166 on 5 December. This project [published its rank-1,673 construction](https://github.com/1337isnot1337/solved-conjectures/pull/1695) on 12 December. Volkmann made [both manuscripts and their verification files](https://doi.org/10.5281/zenodo.25151812) public on Zenodo on 13 December.

On 15 December, Volkmann published [two rank-31 certificates](https://doi.org/10.5281/zenodo.25222814). Each gives a list of 73 terms and proves $`d(E_2\times C_3^r)=2r+11`$ for every $`r\ge31`$. Since [his earlier theorem](https://arxiv.org/abs/2609.37262) verifies the conjecture through rank 3, the first failure lies between ranks 4 and 31 inclusive. The exact rank remains open.

## This project’s proposed disproof

A list of 3,357 elements in $`E_2\times C_3^{1673}`$ has no nonempty selection that can be ordered to multiply to the identity. [Volkmann’s formula (1)](https://arxiv.org/pdf/2609.37262v1#page=1) would cap its length at 3,356.

Here $`E_s`$ is the extraspecial group of order $`3^{2s+1}`$ and exponent three. The small Davenport constant $`d(G)`$ is the maximum length of a list with the avoidance property above. Combining the construction with [Volkmann’s upper bound](https://arxiv.org/pdf/2611.31324v1#page=1) gives

```math
d(E_s\times C_3^r)=4s+2r+3
\qquad(s\ge2,\ r\ge0,\ s+r\ge1675).
```

Using Volkmann’s rank-31 lists in the [propagation argument](PROOF.md#4-propagation-and-the-upper-bound) extends this formula to $`s\ge2`$, $`r\ge0`$ and $`s+r\ge33`$. In particular, $`d(E_s)=4s+3`$ for all $`s\ge33`$.

## Two ways to check the disproof

* The [explicit counterexample](PROOF.md) specifies all 3,357 terms by [ternary equations](equations.txt). Although there are exponentially many subsets, only 3,738 nonempty solutions of the equations survive. Each forces at most six noncentral terms. The [checker](check.py) tries every order of these terms. This is a finite computation for the stated numerical threshold.
* The [realization theorem](REALIZATION.md) proves that the failure of quadratic separation suffices to construct actual lists in high rank. It gives a written disproof of the all-rank conjecture using [Volkmann’s Theorem 2](https://arxiv.org/pdf/2611.31324v1#page=2), independently of the new numerical certificate.

## Reproduction

Run from the repository root with Python 3.12 or later and the standard library.

```sh
python3 results/extraspecial-davenport/check.py
python3 results/extraspecial-davenport/check.py --emit > group-rows.txt
```

The second command writes one group element per line. In each row the first four digits are the symplectic vector, the next 1,673 are the radical coordinates and the final digit is the height. Repeated rows represent separate occurrences.

See the [source record and self-audit](REVIEW.md) and [issue 1573](https://github.com/1337isnot1337/solved-conjectures/issues/1573). This project’s proofs have had no independent mathematical review or Lean verification.
