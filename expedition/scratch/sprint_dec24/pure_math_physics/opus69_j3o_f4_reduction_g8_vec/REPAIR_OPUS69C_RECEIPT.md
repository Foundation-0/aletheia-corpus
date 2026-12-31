# Micro-fix receipt: remaining 1 P0 + 3 P2 of the delta audit

All four findings were confirmed before editing, and all four are closed. No constant, bound or classification changed.

Files: M = `MANUSCRIPT.md`, O = `OPUS69_MATH0_523_REPORT.md`, V = `verify_f4_glennie_reduction.py`, U = `mutate_f4_glennie_reduction.py`, R = `run_r4.py`. Line numbers refer to the final files.

## 1. Closed items

| ID | Confirmation before editing | Fix |
|---|---|---|
| P0.5 | Separate rational rank computation for m ≤ 3, r ≤ 6: arbitrary forms have nullity max(0, r−2). Forms symmetric in the labels have a smaller one in several cases, e.g. 0 instead of 1 at (m,r) = (1,3). F = disc(C)+Q₈·det(C₀) has collision order 1, and at A = B = 0 it takes the value 4 at every spin-1 label | M:296–304 and O:40 state the count as exact for arbitrary binary residuals (homogeneity and divisibility alone) and as an upper bound for invariants at a specified pair and frame, with F as the example. r ≤ 2 is unchanged. V:1631 has the scope comment; V:1653 is a new exact check of F and of both kernels |
| P2.3 | Diagonal A, B with simple C: stabiliser dimension 28, and Spin(8) fixes the diagonals and preserves slot norms, so the representative is unique. For A = 0, an explicit octonion automorphism e₁ → e₂ (tested on all 64 products) changes g₁₁ from 0 to 1 | O:15 now reads "injective on the open stratum and potentially redundant elsewhere", with both examples. It says that A = 0 *can* have several representatives, since A = B = 0 has only one |
| P2.7 | Both mutants survived the full old verifier (exit 0, 82 checks) | V:1113: the tangent iM must map to nine zeros and 3 Re δ. V:1631: the multipliers must equal 2^m, (−2)^m, (−2)^m. Regression mutants M044 and M100; both are killed by the assigned check |
| P2.10 | arXiv:2211.01073v3 was downloaded and read. The sharp bound is Theorem 6.3, equation (6.11), on p. 18 | M:393 and O:60 corrected; tag N1 kept. The statement "Theorem 6.1" in `REPAIR_OPUS69B_RECEIPT.md` §3 was wrong. That file is left as it was |

One related sentence was also qualified: M:296 applied the count n−2 to any "objective"; it now says arbitrary form, with an upper bound for invariants.

## 2. Counts

| | before | after | change |
|---|---:|---:|---|
| Checks | 82 | 83 | new `S.invariant_restrictions_can_have_a_smaller_kernel` |
| Items | 2669 | 2682 | +1 tangent iM, +3 multipliers, +9 new check |
| Mutants | 158 | 162 | +2 survivors (M044, M100), +2 for the new check (M102, M103) |

Mutants by class: mathematics 144, workload 11, guard 7. Killed 162, survived 0, misattributed 0, killed only by an exception 0. The constants in R and the numbers in M §9 and O were updated.

## 3. Replay

`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 LC_ALL=C python3 -I -B run_r4.py --write --jobs 4`: exit 0. The same command with `--check`: exit 0, output

```
ALL PASS: 83 of 83 checks, 2682 items; full certificate
mutants 162 (mathematics 144, workload 11, guard 7): killed 162, survived 0, misattributed 0, killed only by an exception 0; checks with a mutant 83
R4 check: 3 modes, identical output, empty stderr; gate passed
```

`sha256sum -c SHA256SUMS.txt`, after `--check`: exit 0, 6 of 6 OK

```
MANUSCRIPT.md: OK
OPUS69_MATH0_523_REPORT.md: OK
R4_RECEIPT.json: OK
mutate_f4_glennie_reduction.py: OK
run_r4.py: OK
verify_f4_glennie_reduction.py: OK
```

```
ad7cc5a9cefd21d38fb899642d95fe5c6c541ed858d7a79bdddfb8c3450c09c6  MANUSCRIPT.md
996a72353cdd380764fbba63c255799d690f0ff9c6f06cca5ad78f3d28f869c0  OPUS69_MATH0_523_REPORT.md
64d79e325ba7a91c0384f9aaf6bde1d2506b8c99c4418b1ffd8161366d2c1ced  R4_RECEIPT.json
981b213d70242b80f3d76abe3c5b796ce90fba18a7351fb779b39b4e0fc92b68  mutate_f4_glennie_reduction.py
f39a10e04d5e8a8fd714f1f1342103970586620710f9cb4b15e4dca2a1d6201b  run_r4.py
a6d61f6d2ae131c87400e0d457f6d14ab33091a87b1483fe852f8f370466eeb6  verify_f4_glennie_reduction.py
```

Hygiene: 0 embedded 64-hex digests in M and O, 0 bare `assert` statements, 0 `__pycache__` or `.pyc`, and 0 host paths or tool names in the contents of the six files. The prefix `OPUS69_` occurs only in the report's own file name, and hence in `SHA256SUMS.txt`.

## 4. Limits

- The P0.5 and P2.3 confirmations used the verifier's evaluator for Q₈, disc, stabilisers and octonion products; only the kernel ranks were computed with separate code. The delta audit's evaluator was independent.
- The repair has not been audited externally. The connecting arguments remain written proofs, and all novelty tags remain provisional.
