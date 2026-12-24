# Receipt: Schur measurement scores and S5 obstruction, Lean PR

- PR: https://github.com/Foundation-0/math0/pull/323 (`OPEN`, `MERGEABLE`; merge waits for a required review; two code-scanning jobs pending when last read)
- Branch: `feat/schur-eig-and-s5-chirality-lean4`, one commit, no attribution trailers
- Commit: `1cbf63bcd7129bdadbec89643e17689e2e0a4244`; 29 new files, no existing file changed
- Path: `certificates/schur_eig_and_s5_chirality/`, Lean 4.37.1, zero Mathlib, `warningAsError = true`

| Check (fresh GitHub clone) | Result |
|---|---|
| `SHA256SUMS` | 28/28 |
| `lake build --wfail` | RC=0, 47 jobs, 11 s |
| `Audit.lean` | RC=0, 305 theorems: ExactMatrix 99, SchurEig 124, S5Chirality 82 |
| Axioms | only `propext`, `Classical.choice`, `Quot.sound` |
| `leanchecker --fresh` | RC=0 on all three libraries (45 s, 47 s, 93 s) |
| Python oracle | 39/39; three modes identical, `65fb39b5ed33...` |
| Planted faults | 40/40 rejected: 21 Lean, 19 Python |
| Total replay time | 129 s including the clone |

- 305 = 290 `theorem` statements + 15 proof fields and instances.
- `apros` gate: 0 failures on README and on the published PR body; 2 paragraph-length warnings each.
- Part B main theorem: every hom S5 -> GL4(K), char K = 0, all determinants 1, is trivial on A5. No orthogonality assumed.
- Part A is proved for any number of sensors, targets and readings (product rule); two-sensor model in closed form.

## Where the brief or treatise was corrected
1. Sensor `e_2` alone scores exactly 0, not O(1/M^2). That rate belongs to the direction (rho, 1).
2. 500.75x and 8000.8x are rounded: exactly 1002001/2001 and 400050001/50001. 2002x is exact.
3. At `hat_sig2_crit` less than half the score is lost, not >99%. >99% is proved for h >= 100 (rho=1, M=10, s=1/10).
4. Orthogonal A5 in SO(4) needs sqrt(5) here; over Q the library gives rotations of the form I+J.

- Not done: no literature search for the two-sensor formulas (no priority claimed); logarithms and probability not formalized.
- Cleanup: `/tmp/wt_math0_schur_chirality`, the fresh clone and scratch files removed after the push was confirmed.
