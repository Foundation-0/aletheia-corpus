# Registry Specification Sheet: Exact Lower Bound for the Infinite 2D Kagome Spin-1/2 Heisenberg Antiferromagnet

## 1. Claim statement

For the nearest-neighbour spin-1/2 Heisenberg antiferromagnet at exchange J = 1 on the
infinite two-dimensional kagome lattice, and on every periodic rhombic L x L torus with
L >= 6 (3L^2 sites), the ground-state energy per site obeys
e0 >= -445942291/10^9 = -0.445942291.

The bound is an exact rational. It is proved by an integer-arithmetic certificate with
19,305 strictly positive integer Cholesky pivots across 25 symmetry blocks.

Every rounding error is charged as an exact integer or rational quantity. No floating-point
number is trusted anywhere in the proof.

## 2. Model

H = sum over nearest-neighbour bonds of S_i . S_j on the kagome lattice (corner-sharing
triangles, four neighbours per site), with spin-1/2 operators and exchange one. The claim
covers the infinite lattice and every finite rhombic periodic cell array with L >= 6.

## 3. Certified value

| quantity | value |
|---|---|
| certified bound | e0 >= -445942291/10^9 = -0.445942291 |
| exact pre-floor value | -2923371010466575/6555491752645368 |
| gain over the previous certified bound (physics0, pull request 32, 14-site, -0.447865601) | +0.001923310 per site |
| gain over PR 382474 (-0.446080) | +0.000137709 per site |
| positive integer Cholesky pivots | 19,305 (12,870 cluster residual + 6,435 trace-gap) |
| symmetry blocks after SU(2) and parity reduction | 25 |

## 4. Comparison with prior bounds and estimates

| bound on e0 | value | status |
|---|---|---|
| this certificate | -0.445942291 | exact rational, integer certificate |
| physics0 pull request 32, 14-site cluster | -0.447865601 | exact checker and analytic entropy argument |
| PR 382474 (lefttosolve2/open-math-agents) | -0.446080 | declared endpoint with numerical error model |
| PR 359114 archived 16-site witness, commit d976b0a2 | -0.445996 | research endpoint with numerical error model |
| Depenbrock, McCulloch and Schollwoeck, DMRG (https://arxiv.org/abs/1205.4858) | -0.4386(5) | numerical estimate, central value |
| Yan, Huse and White (https://arxiv.org/abs/1011.6114) | -0.4332 | published variational upper benchmark |

## 5. Provenance

The 16-site cluster geometry and starting coefficients come from jjoshua2 and collaborators,
archived in the lefttosolve2/open-math-agents repository at commit
d976b0a231cf08ae7b95e62f0f55e8519d516ae0
(https://github.com/lefttosolve2/open-math-agents/commit/d976b0a231cf08ae7b95e62f0f55e8519d516ae0).

This certificate holds the large overlap operators fixed and adds 68 refinement iterations
on the marginal log. Acceptance runs only through positive integer pivots on both the
cluster residuals and the marginal gaps.

## 6. Reproduction in one command

The public dataset carries the verifier, the certificate data and the manifest:

```sh
git clone https://huggingface.co/datasets/ahrazzle/kagome-heisenberg-16site-exact-cert && cd kagome-heisenberg-16site-exact-cert && sha256sum -c SHA256SUMS && python3 -I -B verify_kagome_exact.py
```

Expected final lines: `Strictly positive integer Cholesky pivots 19305`, then
`CERTIFIED e0 >= -445942291/1000000000 = -0.445942291`, then `PASS`.

The same study, with receipts, is mirrored in Foundation-0/physics0 pull request 34:
https://github.com/Foundation-0/physics0/pull/34

## 7. Negative controls

- 24 of 24 deliberate mutations are rejected, each with exit code 1 and empty stderr.
  The suite covers a one-unit numerator increase, sign and exponent changes, bond weight
  and topology edits, moved or duplicated sites, a wrong entropy cut, a wrong mirror,
  and nonisometric overlaps.

- Further rejected cases: float literals, booleans, duplicate keys, dropped parity sectors,
  corrupted data entries, and four rehash attacks that separate the digest checks from the
  semantic pivot checks.

- Three verifier runs under different interpreter flags all exit 0 with empty stderr and
  byte-identical stdout, SHA-256
  892a0ff3704b34bfc0bc127c0005dbc20bf532a3b2f3677c21991674f317e96b.

## 8. Scope and limits

- This is a lower bound. It does not determine the ground-state energy, does not prove the
  relaxation optimal, and does not select between gapless and gapped spin-liquid ground
  states.

- Small periodic exact-diagonalization energies need not bound the thermodynamic value.

- No priority or world-record claim is made; not all external checks were reproduced.

- A rigorous upper bound of -3/8 follows from a singlet covering, since each singlet has
  energy -3/4 and correlations across different singlets vanish.
