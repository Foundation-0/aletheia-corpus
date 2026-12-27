# Statement-bound certificates, a versioned evidence board, and upstream patches

Python 3.9+ standard library only, CPU only.

```sh
sha256sum -c SHA256SUMS
sh run_modes.sh            # both suites, three Python modes, about 25 s on 6 cores
```

`run_modes.sh` rewrites the six files in `results/`. Their bytes match the recorded ones on
Python 3.12 to 3.14. On 3.9 to 3.11 the suites also pass, but `exp1` records fewer acceptances
for the two upstream verifiers, because `Fraction` accepts fewer strings there.

| Path | Content |
|---|---|
| `statement_bound_cert/statement_bound_verifier.py` | Verifier and enclosure functions |
| `statement_bound_cert/independent_oracle.py` | Second implementation, no shared code |
| `statement_bound_cert/run_exp1_suite.py` | Experiment 1 |
| `statement_bound_cert/baseline/` | Upstream verifier (MIT), unmodified and with the round 1 patch |
| `versioned_evidence_board/evidence_board.py` | Board and commit gate |
| `versioned_evidence_board/model_check_board.py` | Exhaustive interleaving check |
| `upstream_pr_openstriker/` | Two patches, PR draft, logs, and the patched tree `repo_copy/` |

## Statement format theta-v1

A manifest has exactly these keys: `schema` ("theta-v1"), `variables` (column labels), `order`
(row labels), `A`, `b`, `c`, `sense` ("max"), `bound`, `units`, `sha256`. It asserts
max { c.x : A x <= b, x >= 0 } = bound. Numbers are JSON integers or strings `p` or `p/q`, q > 0.

The digest is SHA-256 of the object without `sha256`, as ASCII JSON with sorted keys, no spaces,
and rationals as strings in lowest terms. The caller passes the expected digest with `--pin`.
It must come from a source the witness author does not control. Otherwise the check only shows
that the witness proves some statement.

A witness is an ordinary upstream certificate: `A`, `b`, `c`, `primal_x`, `dual_y`,
`claimed_optimum`, and optionally `problem`, `variables`, `order`, `sense`, `units`,
`statement_sha256`. `problem` is free text and is never checked.

Exit codes: 0 ACCEPT, 10 MATH_REJECT, 11 SCHEMA_REJECT, 12 BINDING_MISMATCH, 13 EXEC_ERROR.
Treat any other code as EXEC_ERROR.

## Limits

- Both implementations and the format were written by the same AI agent. They share no code, but
  could share a misreading.
- The board lives in memory in one process. Crashes, persistence and several hosts are not modeled,
  and the lock was not stress-tested with real threads.
- The upstream logs have absolute paths replaced by `.`.
