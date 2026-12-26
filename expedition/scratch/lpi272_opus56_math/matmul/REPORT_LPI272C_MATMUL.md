# LPI272C | Integer matrix multiplication
Lean 4.37.1 passed `~/.elan/bin/lean MatmulRankBounds.lean` with zero imports and 22 guarded axiom checks. Names below are in `Matmul`.
`RankLE` counts ordered bilinear products via all integer tensor coefficients. `rank222` proves R(2,2,2) = 7 and `rank221` proves R(2,2,1) = 4.
`identityBound` eliminates a pivot. `binaryLower` and `intLower` give 20p ≤ 6r for (2,2,p) over F₂ and Z. `lower222` and `lower221` specialize it.
Six invertible slices demand 12p terms. Twice the (i,k,l) by (m,j,n) flattening demands 8p more. Each product contributes at most six to this weighted sum.
`strassenIdentity` checks four entries on eight integers. `karatsubaIdentity` covers polynomial and complex products. `blockMM`, `rankSubmul` and `blockPowers` compose schemes.
These proofs use at most `[propext]`. All table certificates below, `greyFlip` and `sparseImprovement` use `[]`.

| Shape | Lean certificate | Products | nnz(U,V,W) | Sum |
| --- | --- | ---: | --- | ---: |
| 221 | `school221Cert` | 4 | 4,4,4 | 12 |
| 222 | `strassenCert` | 7 | 12,12,12 | 36 |
| 223 | `rect223Cert` | 11 | 16,16,16 | 48 |
| 233 | `rect233Cert` | 15 | 32,30,32 | 94 |
| 333 | `ladermanCert` | 23 | 51,51,51 | 153 |
| 333 | `grey333Cert` | 23 | 49,48,47 | 144 |
| 333 | `shear333Cert` | 23 | 49,46,45 | 140 |
| 333 | `sparse333Cert` | 23 | 49,45,45 | 139 |

The Grey shear subtracts V column 3 from 1 and adds W column 1 to 3. Products 5 and 20 share W. Subtract U20 from U5 and add V5 to V20.
Python exhausts 576 ordinary binary flip vertices from Grey modulo term order and 28³ unordered basis triples per vertex. Exactly one vertex attains 139 after basis minimization.
Basis changes commute with flips. Reduction modulo two preserves unimodularity and cannot increase support. Thus 139 is sharp for this component with integer shears and ordinary flips.
The 222, 223, 233 and Laderman tables separately minimize support in their unimodular orbits. These finite searches are Python results. Support counts entries before sum sharing.
R4 passed under Python 3.14.8 with `-I -B`, `-I -O -B`, `-I -B -W error`. All stdout files matched byte for byte (1838 bytes).
* SHA-256 stdout `88e1d19018504539fdcf950c9f03caa65e235e7db89fec1e9c30d91557d6e0b1`
* SHA-256 MatmulRankBounds.lean `392afd6e4011d75b9fcc660bfb818425de390f152d78ccd54853c934d7d3a2a5`
* SHA-256 verify_matmul_schemes.py `3176cc75f9f38512012e869fe57cbb3ca54995de2d6ca3e105b51c15bbfff097`
* SHA-256 sparse333 ASCII via `encode` without final newline `8143552af16bb78ea70157b165965873eceecae94bc7f59c0a907c692839bf1f`

N0 includes classical ranks, [prior Lean work](https://github.com/thomasahle/matrix-multiplication), [Hopcroft and Kerr](https://fmm.univ-lille.fr/2x3x3.html), [Laderman](https://fmm.univ-lille.fr/3x3x3.html), [Grey](https://github.com/arbenson/fast-matmul/blob/master/codegen/algorithms/grey333-23-144), [flips](https://www.algebra.uni-linz.ac.at/people/mkauers/publications/kauers22i.pdf) and [known support 139](https://github.com/arbenson/fast-matmul/blob/master/codegen/algorithms/smirnov333-23-139).
N1 covers this standalone proof, the certified 144 to 139 path and the component calculation. N2 is unclaimed. Global support optimality remains open here.
