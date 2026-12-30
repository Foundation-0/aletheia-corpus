# Registry Entry Draft: Exact Lower Bounds for the Square-Lattice J1-J2 Heisenberg Antiferromagnet

## 1. Claim statement

For the spin-1/2 J1-J2 Heisenberg antiferromagnet on the two-dimensional square lattice
with J1 = 1 and each undirected bond counted once, the ground-state energy per site e0
obeys exact rational lower bounds at four coupling values, valid on every periodic L x L
torus with L >= 6 (including odd L) and on the infinite lattice:

| J2/J1 (g) | certified lower bound on e0 | decimal |
| --- | ---: | ---: |
| 0 | -678873/1000000 | -0.678873 |
| 2/5 | -2119/4000 | -0.529750 |
| 1/2 | -100763/200000 | -0.503815 |
| 3/5 | -264036586999/500000000000 | -0.528073173998 |

A continuous concavity chord envelope covers [0, 3/5]. Every number in the verification
path is an integer or a reduced fraction; no floating-point arithmetic enters the check.

## 2. Model

H = sum over nearest-neighbour bonds of S_i . S_j plus g times the sum over
next-nearest-neighbour (diagonal) bonds of S_i . S_j, on the square lattice, with
spin-1/2 operators S^a = sigma^a/2 and J1 = 1.

## 3. Certificate

| quantity | value |
| --- | --- |
| binary factor files | 325 (315 reflection-positive + 10 translated 16-site cluster) |
| total payload | 281,025,984 bytes (about 269 MB) |
| strictly positive integer Cholesky roots | 106,930 |
| witness form | W = 2^-68 U U^t, integer Cholesky in reverse coordinate order |
| compact handoff | 8 spins, 34 blocks, 256 pivots, e0 >= -63/100 for L >= 4 at g = 1/2 |
| adversarial mutations rejected | 51 of 51 |

## 4. Comparison with prior bounds and estimates

| reference | value | kind | this bound minus reference |
| --- | ---: | --- | ---: |
| physics0 PR #30 reflection-cone, g = 0 and g = 1/2 | -0.68912 / -0.52255 | exact arithmetic | +0.010247 / +0.018735 |
| R. Patel preprint, Dec 2026, Theorem 1.1, g = 0 | -0.678874405 | exact claim, not replayed | +0.000001405 |
| Wang et al. (arXiv:2604.01555) Table 12, g = 2/5 | -0.534018 | numerical 10x10 SDP | +0.004268 |
| Wang et al., Table 12, g = 1/2 | -0.510813 | numerical 10x10 SDP | +0.006998 |
| Wang et al., Table 12, g = 3/5 | -0.505984 | numerical 10x10 SDP | -0.022089 (weaker) |

## 5. Reproduction

```sh
git clone https://huggingface.co/datasets/ahrazzle/j1j2-heisenberg-2d-exact-cert
cd j1j2-heisenberg-2d-exact-cert
sha256sum -c SHA256SUMS
python3 -I -B verify_j1j2_exact.py
python3 -I -B verify_handoff.py
python3 -I -B mutations.py
```

Python 3.11+ on a little-endian machine, standard library only. One full run takes about
4 minutes on CPU. The lightweight study at
`https://github.com/Foundation-0/physics0/pull/35` carries the verifiers and metadata
without the 269 MB of binaries; `fetch_and_verify.sh` downloads them from the HF dataset.

## 6. Scope limits

Lower bounds only. They do not determine the ground-state energy, select between gapless
and gapped phases, or establish or exclude a spin liquid. No proof-assistant verification
of the main bounds is claimed. No unconditional worldwide priority claim is made.
