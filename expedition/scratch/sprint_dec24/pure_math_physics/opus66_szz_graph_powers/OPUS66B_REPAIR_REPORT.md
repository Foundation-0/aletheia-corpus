# Repair Report: Surgical Fixes and Verification Hardening

## Closure table

| ID | Finding | Fix | Status |
|---|---|---|---|
| B1 | Lemma 6 trace encoding false for w in A (K_2 counterexample) | Restricted encoding to w notin A; added \|A\| for w in A; bound now (K_0 r + 1)\|A\|; Lemma 7 and Theorem 5 induction confirmed verbatim | CLOSED |
| B2 | Mutation/R4 fail on read-only filesystem | mutate_szz_powers.py now 100% in-memory via stdin; run_r4.py validates rc/stderr before JSON parse, catches JSONDecodeError, pins mutation inventory | CLOSED |
| B3 | Fixed-r universality quantifier ambiguity; missing necessary threshold | Prop 9 quantifiers stated as forall delta exists r exists C; new Prop 10 proves delta >= 1/(r-1) necessary with full counting proof; Prop 9 attains threshold | CLOSED |
| W1 | Infeasible partitions b > C(a,2) not discarded in Case 2 | Explicit discard before defining X; a=1,b>=1 edge case eliminated | CLOSED |
| W2 | Asymptotic speed family meaning unclear | Stated optimal order for O((n!)^{1+eps}) with finite K, not K=1; noted 6^{1+eps} < 7 at n=3 | CLOSED |
| W3 | 6 weak/vacuous verifier checks; 6 auditor mutations survive | All 6 checks strengthened (auxiliary, forest_bound, closure, case_two, dyadic_sum, exp_bounds); new fixed_r_threshold check added; all auditor mutations now killed | CLOSED |
| W4 | Outer interpreter flags not propagated; weak CLI handling | sys.flags.optimize and -W error propagated to child mutants; strict CLI exits 2 with zero traceback | CLOSED |
| W5 | Provenance/file inventory inaccurate | sources/ inventory lists only actual files; Zenodo claim qualified as local rec.json, not independently verified | CLOSED |

## Verification results

- Verifier: **18 checks, 240172 cases, ALL PASS** (RC=0)
- Mutations: **60/60 KILLED, 0 SURVIVED, 0 MISATTRIBUTED, 0 CRASHED, 0 BAD_ANCHOR** (RC=0)
  - 43 semantic + 17 pinned-count + 1 manifest... see R4_RECEIPT.json for exact breakdown
  - Every check has at least one semantic mutant
- R4 3-mode parity (plain/-O/-W error): **byte-identical stdout**
  - verify --json sha256: `331837d44630daabe51bf71386cd5f122f4b41101e6ba2bbfac722b09ce5c845`
  - mutate --json sha256: `a137f8d7d134a8ca550a0b3c10d401083cf7ef630a7ba4a38eedbbb416cec6a1`
  - verify text sha256: `19657efd5230e05a...` (552 bytes)
  - mutate text sha256: `6dbb7b1c1f9c45ff...` (99 bytes)
- R4 --write: PASS (RC=0); R4 --check: PASS (RC=0)
- AST hygiene: 0 asserts, 0 complex, 0 floats, 0 float_calls, 0 true_division across all 3 .py files
- Unknown flag exit: 2 for both scripts, zero traceback
- **Read-only copy test: PASS** (verify, mutate, run_r4 --check all exit 0 under chmod -R a-w)
- __pycache__ directories: 0
- /home/ path leaks: 0

## Deliverable SHA-256

```
32affc6cf37fd710304cd081028d4b14bfddfdf3f2dc3d29b909271fda36fec3  MANUSCRIPT.md
e9c1d4331bccae8b3b56667285cb0ae26b5d31b30bdacd8af269b6d38d6289e2  OPUS66_SZZ_POWERS_REPORT.md
17aef6236528d8da63faa4ff975714df4eb60b957b334d7f6e74d7a43ae80381  R4_RECEIPT.json
0001e2dd1701a11bd1a951a2f809a7c6d23b3663b048f5ffd58e0de0e7113bc8  mutate_szz_powers.py
8d9890ca8d348c4e5ad1fa8ec95dc7b7468f140d04aeed4086b3bea8cba2aadb  run_r4.py
69b2955c14e301d45885a3f0c5cb83c173989bd2273c907d46eb8c1cb69839ec  verify_szz_powers.py
```

`sha256sum -c SHA256SUMS.txt`: **RC=0** (all 6 files OK).
