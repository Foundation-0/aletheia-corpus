# An Exact Integer-Certificate Lower Bound for the Kagome Spin-1/2 Heisenberg Antiferromagnet

## Abstract

We certify e0 >= -445942291/10^9 = -0.445942291 for the nearest-neighbour spin-1/2
Heisenberg antiferromagnet at exchange one on the infinite two-dimensional kagome lattice,
and on every periodic rhombic L x L torus with L >= 6. The exact value before flooring is
-2923371010466575/6555491752645368.

The certificate joins an entropy argument on a 16-site cluster to two operator inequalities,
both verified by exact integer Cholesky factorization: 19,305 positive pivots across 25
blocks obtained from SU(2) spin and mirror parity. All 24 deliberate mutations of the data
are rejected.

The bound raises the best previously declared endpoint, -0.446080, by 0.000137709 per site.
It is a floor, not the answer: it does not select between a gapless and a gapped spin
liquid.

## 1. Operator decomposition

The cluster is a 16-site star plus two triangles on neighbouring tips. A half turn maps the
cluster onto itself and cuts it into a 15-site region B and one site c, so weak monotonicity
gives S(Bc) + S(B'c) >= S(B) + S(B'). Strong subadditivity on a purification gives the
conditional form S(c|B) >= -S(c|B'), and half-turn invariance adds S(C) - S(B) >= 0.

Mirror averaging over the involution m then produces two overlapping consistency conditions.
The finite proof constructs Hermitian operators G on C and L_B on B with
G >= [L_B tensor I_c + J] + (gamma - 2^-20) I and Tr_c exp(G) <= exp(L_B).

Monotonicity of quantum relative entropy under partial trace, plus operator monotonicity of
the logarithm, turns these two inequalities into beta*E - gamma + 2^-20 >= S(C) - S(B) >= 0,
which is the bound. No matrix monotonicity of the exponential is assumed.

## 2. Symmetry reduction and integer Cholesky

Schur-Weyl duality gives the branching basis: multiplicity paths labelled by doubled total
spin, with Young's orthogonal form for the adjacent swaps, so each bond operator becomes a
permutation term plus an identity shift. SU(2) spin and the mirror parity cut the problem
into 25 blocks, the largest of order 2002.

Every square root in the reconstruction is enclosed by integers with each truncation
charged, and the checker uses no floating-point operations at all. Each positive matrix A is
cleared to 2^116 A, shifted by 2^73 I, and eliminated in reverse order with integer square
roots; the discarded remainder is dominated by the shift, which is an exact definiteness
proof by integer factorization.

The run records 19,305 strictly positive pivots: 12,870 on cluster residuals and 6,435 on
trace gaps, with smallest pivot roots 99,515,349,452,012 and 1,631,675,249,816.

## 3. Exact rational rounding

The inverse temperature and shift are dyadic rationals, beta = 819436469080671/2^45 and
gamma = -2923370742031119/2^48, and the exponent allowance is 2^-20. The pre-floor bound
(gamma - 2^-20)/beta equals -2923371010466575/6555491752645368, and the published claim is
its floor on the 10^-9 grid, -445942291/10^9.

Every rounding in the pipeline is outward, so a one-unit increase of the claim numerator
fails the check, which the mutation suite confirms.

## 4. Adversarial controls

The suite rejects 24 of 24 mutations with exit code 1 and empty stderr: claim and exponent
edits, bond weight and topology changes, moved or duplicated sites, a wrong half turn, a
wrong mirror, nonisometric overlaps, float literals, booleans, duplicate keys, dropped
parity sectors, and corrupted entries.

Four rehash attacks rewrite the affected digest to prove the semantic pivot checks are
distinct from the hash checks. Three full replays under different interpreter flags exit 0
with byte-identical stdout, SHA-256
892a0ff3704b34bfc0bc127c0005dbc20bf532a3b2f3677c21991674f317e96b.

## 5. Companion 12-site integer SOS handoff

A second, entropy-free certificate on a 12-site star gives e0 >= -1161131/2500000 =
-0.4644524, as a weighted sum-of-squares identity over 56 integer blocks of maximum order
132. It improves the previously checked star bound of -0.4781 by 0.0136476.

This handoff is a candidate for a future proof-assistant formalization; no kernel
verification of it is claimed here.

## 6. Comparison

| bound on e0 | value | status |
|---|---|---|
| this work | -0.445942291 | exact rational, integer certificate |
| earlier certified 14-site bound (physics0, pull request 32) | -0.447865601 | exact checker plus entropy argument |
| PR 382474 | -0.446080 | declared endpoint, numerical error model |
| PR 359114 archived 16-site witness | -0.445996 | research endpoint, numerical error model |
| Depenbrock, McCulloch and Schollwoeck (https://arxiv.org/abs/1205.4858) | -0.4386(5) | DMRG estimate |
| Yan, Huse and White (https://arxiv.org/abs/1011.6114) | -0.4332 | variational upper benchmark |

The 16-site geometry and starting coefficients are due to jjoshua2 and collaborators,
archived at commit d976b0a2 in lefttosolve2/open-math-agents. This work adds the refinement
iterations and the exact integer acceptance test.

## 7. Scope

The claim is a lower bound for the infinite lattice and for every rhombic L x L torus with
L >= 6, passed to the thermodynamic limit by a tiling argument with O(1/L) wrapping cost.
It does not determine the ground-state energy, does not prove the relaxation optimal, and
does not distinguish gapless from gapped spin-liquid ground states.

Small periodic exact-diagonalization energies need not bound this thermodynamic value.
No priority claim is made.

## 8. Reproduction

The certificate, verifier and manifest are public. One command replays the proof:

```sh
git clone https://huggingface.co/datasets/ahrazzle/kagome-heisenberg-16site-exact-cert && cd kagome-heisenberg-16site-exact-cert && sha256sum -c SHA256SUMS && python3 -I -B verify_kagome_exact.py
```

Expected final lines: `Strictly positive integer Cholesky pivots 19305`,
`CERTIFIED e0 >= -445942291/1000000000 = -0.445942291`, `PASS`.

The mirrored study with receipts is Foundation-0/physics0 pull request 34:
https://github.com/Foundation-0/physics0/pull/34
