# OPUS56 V25: true distance of the pair-deleted 4x10 w=8 family

Deliverable: `deliverable/`. Its README passes `verify_apros_gate.py --dupes --strict` with 0 failures and 0 warnings.
`SHA256SUMS` lists 29 files and `sha256sum -c` reports 29/29 OK. Its own SHA-256 is
`ddb10ab4d5f81ef6c16f4062f21c38abcbd7c8b91beb2490e652a1269e2e38ca`.

## Verdict: Case 1 at P = 61, open at P = 127

| Instance | n | k | Least cofactor | Lightest nontrivial logical found | Status |
|---|---|---|---|---|---|
| P=61 | 610 | 122 | 24 | **19 (Z), 19 (X)** | upper bound; the Z one is certified exactly in Lean |
| P=127 | 1270 | 254 | 36 | 36 | upper bound; full-length search too weak to go lower |

Witness check (`py/build_codes.py`):
- H_X H_Z^T = 0 over GF(2), checked exactly on the binary rows.
- Ranks are 244/244 (P=61) and 508/508 (P=127), so k = 122 and 254.
- Row weight is 8 in both sectors. Column weights are 3 or 4.

**Hidden non-cofactor obstruction (P=61).** The weight-19 Z-logical v covers all 10 column blocks
(block -> exponents: 0:{46}, 1:{17,43}, 2:{47}, 3:{24,33,50,54}, 4:{4,48}, 5:{16}, 6:{27,31}, 7:{41}, 8:{54}, 9:{8,12,33,37}).
It satisfies H_X v = 0. The cycle x of H_Z (weight 99, lightest odd-overlap nullspace basis vector) meets v in 3 coordinates.
So d_Z <= 19 < 24.

v is not a cofactor: cofactors live on 5 blocks, and the exhaustive 5-block shortened search finds nothing below 24.
ISD also found a weight-19 X-logical; it is nontrivial by the C++ exact rowspace test but not Lean-certified.

The 19-parameter instance chosen for the best cofactor score therefore does **not** escape d <= 24.
The cofactor ceiling 24 is not the distance; true d <= 19.

Minimum nontrivial weight by number of allowed blocks (shortened codes, every block subset of that size):

| P | 5 blocks | 6 blocks | 7 blocks | 10 blocks (full) |
|---|---|---|---|---|
| 61 | 24 (50400 it, p<=3) | 23 (8400 it, p<=3) | 21 (12000 it, p<=2) | 19 (81851 it Z; 60586 it X) |
| 127 | 36 (25200 it, p<=3) | 36 (42000 it, p<=2) | 118 (6000 it; too few) | 88 (19805 it; too weak) |

**P = 127 (Law 4).** No weight below 36 was found. The 7-block and full-code runs are too weak at rate 3/7 and 0.6
to be evidence for a lower bound. So **d >= 25 is NOT established for any instance**, and no escape is claimed.

**Not done in this pass:**
- the P in [37,100] sweep;
- repair of the matching ansatz;
- Stern/Dumer collision ISD;
- exact lower bounds (Brouwer-Zimmermann on the 5-block subcodes).

The algebraic taxonomy below is an argument, not a computation:
- For |S| <= 4 blocks, a word supported on S must sit in rank-deficient cyclotomic components. At P=61 these are
  F_2 and F_{2^60}, so a nonzero block has weight >= P.
- So any light word needs |S| >= 5. The measured lightest words at P=61 use 6, 7 and 10 blocks.

## T1-T4 false-bedrock peel
- T1 (definitions): the cofactor ceiling bounds d only from above. Treating it as the distance was the unchecked step.
- T2 (bedrock "the 4x10 family escapes 24"): **false at P=61**. A non-cofactor logical of weight 19 exists.
- T3 (bedrock "the cofactor minimum is the least logical"): false. On 6, 7 and 10 blocks there are lighter words: 23, 21, 19.
- T4 (bedrock "P=127 has d >= 25"): unsupported. Only d <= 36 is known.

## Novelty
- N0: the odd-pairing nontriviality lemma, ISD methods, CSS checks.
- N1: the exact certificate d_Z <= 19 for the P=61 instance, and the block-count profile 24/23/21/19 showing that
  non-cofactor logicals break the cofactor ceiling.
- No N2 claim.

## Lean audit (4.37.1, `Init` only)
- Modules: `Dist.Basic` (`dot_vadd`, `dot_nil`, `dot_congr`, `vsum_orth`, `not_in_span`) and `Dist.Witness61`
  (`weights`, `css`, `v_cycle`, `x_cycle`, `odd_overlap`, all by `decide +kernel`).
- 0 `sorry`, 0 `axiom` declarations, 0 `native_decide`.
- `#print axioms`: `vsum_orth`, `css` and `odd_overlap` use no axioms. The others use subsets of {propext, Classical.choice, Quot.sound}.
- `lake build`: 11 jobs, success.
- `leanchecker --fresh -v`: Dist.Basic exit 0 (45 s), Dist.Witness61 exit 0 (56 s), Dist exit 0 (56 s).
- Gap: the link between the sparse `rowsOf` rows and the indicator-function `dot` is not formalised. It is the
  standard identification, and Python and C++ check the same condition.

## Hygiene receipts
- Python under `-I -B`, `-I -O -B` and `-I -B -W error`: both scripts exit 0 with identical stdout hashes. 0 `assert` in any `.py` file.
- C++: `g++ -std=c++17 -O3 -Wall -Wextra -Werror` clean. Index products use `size_t`. Every search run was capped at 120 s or less.
- Deliverable: no `/home/` paths, no internal IDs, no vendor names (grep clean).
