## What this adds

A new study at `studies/witt-golay-rank23-duality-cert` with two certified results and full reproduction receipts.

## Result 1: exact symmetric tensor rank 23 in pure-Init Lean 4.37.1

An explicit symmetric binary 3-tensor on ten variables, given by 23 bitmasks, is proved to have symmetric rank exactly 23 over F2. The development uses only the core `Init` library: zero Mathlib, zero `sorry`, zero added axioms, zero `native_decide`.

Main theorems: `srank_lower`, `srank_upper`, `srank_eq_23`, `layering` (an 8+8+7 independent layering), and `depth_lower` (any independent-layer partition needs at least 3 layers). 113 theorems total across `Strike06Core/Sums.lean`, `Strike06Core/Bits.lean` and `WittGolay/Rank23.lean`.

Verification: `lake build` exit 0 (12 jobs) and `leanchecker --fresh WittGolayDualityCert` exit 0.

`#print axioms` on every main theorem reports only `propext`, `Classical.choice`, `Quot.sound`.

## Result 2: unconditional d_UB(98, 16) over F4 lowered from 61 to 60

An exact zero-float Python verifier proves that no [98, 16, 61] linear code over F4 exists. The proof splits on the rank of the Hermitian form restricted to the code (0, 1, or at least 2), an intrinsic case split that needs no table cell.

Each branch is closed by an exact integer Farkas certificate against the classical Delsarte-MacWilliams inequalities; all three certificates verify column by column with strictly negative objectives.

This removes the extension-license dependency of the earlier bound, which relied on one pinned table cell at length n+1.

Honest scope: the Lean formalization covers Result 1 only. The branch theorems of Result 2 are verified by exhaustive finite enumeration (every subspace of F4^n for n up to 4, all coset parity splits for slice dimensions 1 and 2, all rank-1 forms in dimension up to 3) plus elementary general arguments documented in the verifier header; they are not yet formalized in Lean.

## Novelty tags

- [98, 16] over F4, 61 to 60: N1 (strict improvement over every table checked; no matching earlier result in the recorded searches; not a claim of first publication).
- [116, 7] over F4, 83 to 82: N0 (already in prior lp-dual change logs); its three certificates are re-verified here for completeness.

## Receipts

- Python verifier under `-I -B`, `-I -O -B`, `-I -B -W error`: all exit 0, byte-identical stdout, SHA-256 `40bf20e509184b94d7b9cb0986d20d61c130e79c214b719f8d23906d3f614576`, zero stderr, zero bare asserts, zero floats.

- The verifier independently re-derives every kernel-evaluated finite fact of the Lean file and recomputes every Krawtchouk entry two independent ways.
- `SHA256SUMS` covers every file in the study directory.

> Posted via an automated research workflow on behalf of ahrazzle.
