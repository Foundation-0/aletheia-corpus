# Receipt: Foundation-0/exact-obstructions v1

- Repo: https://github.com/Foundation-0/exact-obstructions (public, Apache-2.0, created after guard: allowed, 2/10 today)
- `main`: `599e240` (LICENSE only). Code scanning default setup: `not-configured`, so `ci.yml` does not conflict with it
- PR: https://github.com/Foundation-0/exact-obstructions/pull/1 (`OPEN`, `MERGEABLE`), branch `feat/exact-obstructions-v1`
- Commit: `ca12e9708af590f9bee3cb88f80dfeed41bb9f16` (37 files, no attribution trailers)
- Lean 4.37.1, zero Mathlib, `warningAsError = true`, four `lean_lib`s under `ExactObstructions.*`

| Check (fresh GitHub clone of the PR branch) | Result |
|---|---|
| `SHA256SUMS` | 33/33 OK |
| `lake build --wfail` | RC=0, 59 jobs |
| `Audit.lean` | RC=0. 397 theorems: ExactMatrix 101, SchurEig 124, Chirality 82, Sos2Sat 90; std-3 axioms only; 0 sorry, 0 native_decide |
| `leanchecker --fresh` | RC=0 on all four: 41 s, 43 s, 52 s, 45 s |
| Oracles (3 R4 modes identical) | schur_eig 30/30, chirality 9/9, sos_2sat_bridge 81/81; 0 bare asserts; 0 `__pycache__` |
| Planted faults | 58/58 rejected: 27 Python + 31 Lean (18 new on Sos2Sat: 8 Py, 10 Lean) |
| Replay time | about 270 s (clone, build, audit, oracles 28 s; leanchecker 181 s; faults 57 s) |
| GitHub Actions `ci` | success (run 51614223413: lean 3m13s incl. leanchecker, oracles 44s) |
| `apros` gate | README 0 failures, 0 warnings; live PR body 0 failures, 1 paragraph-length warning (bullet list); 0 em dashes |

Sos2Sat theorems: `unsat`, `linf_bound`, `frobenius_bound`, `frobenius_strict`, `ratio_lt_eight`, `least_of_linf_eq` (any n); `book_least`, `book_ratio` (8T/(T+8)), `book_linf_exact` (T >= 2), `eight_is_sharp` (every C < 8 refuted); `k6_exact`, `k8_exact`, `k33m_exact` (Linf equality, k* = 6, 12, 3); `c4_unsat`, `c5_unsat`, `k33m_unsat`.

Where the brief was changed or extended:
1. Strictness is proved for every assignment, not only the minimiser, by a shorter route than the brief's: equality in Cauchy-Schwarz plus `Z x = 0` makes row i of `Z x` positive at a frustrated edge. The brief's gauge argument was not used.
2. k* lower bounds come from the certificates themselves (`least_of_linf_eq`, `unsat`). There is no 2^n enumeration in Lean; the oracle enumerates.
3. Strictness needs `Zᵀ = Z` as a hypothesis (PSD is defined by the quadratic form).
4. Oracle: dropped B200 and very large books from matrix builds (runtime); constants 7.9 to 7.999 are checked by closed form only.

- Cross-links: Foundation-0/math0#323 (source of SchurEig/Chirality, proofs unchanged) and Foundation-0/quotient-lp-bounds#29 (C4, C5, K33 duals).
- Cleanup: `/tmp/src_math0_323`, `/tmp/exact_obstructions_build`, `/tmp/replay_exact_obstructions` deleted.
