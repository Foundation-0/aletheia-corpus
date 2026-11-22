Closes #7

### Summary

Extends `tests/test_independent_rejection_branches.py` (`test_09_issue7_guard_subconditions_and_boundary_accepts`) to cover all nine guard sub-conditions identified in #7 without modifying `verify_independent.py`, `verify.py`, `certificate.json`, `SHA256SUMS`, or CI workflows.

### Coverage Added (All 9/9 Rows of #7 + 4 Same-Length List-Type Guards)

| # | Guard (`verify_independent.py`) | Mutation Tested | Separating Input Added | Observed Verdict |
|---|---|---|---|---|
| 1 | `n <= 0` (line 84) | `n <= 1` | Valid 1-vertex certificate (`num_vertices=1`, `goals=[0]`, zero lists, no edges, objectives `0`) | Accepted (`ok`), mutation killed |
| 2 | `den <= 0` (line 59) | `den <= 1` | Valid 2-vertex certificate with explicit `"1/1"` edge weight, `primal_h`, `dual_edge_y`, and objectives (`parse_q("1/1") == 1`) | Accepted (`ok`), mutation killed |
| 3 | `isinstance(gi, bool)` (line 226) | condition removed | `goal_phi_indices=[True]` and `[False]` with `phi_values=[0, 0]` | Rejected (`nonzero_or_invalid_goal_phi`), mutation killed |
| 4 | `gi < 0` (line 226) | condition removed | `goal_phi_indices=[-1]` with `phi_values=[0, 2, 0]` | Rejected (`nonzero_or_invalid_goal_phi`), mutation killed |
| 5 | `gi < 0` (line 226) | `gi < -1` | Same `goal_phi_indices=[-1]` with `phi_values=[0, 2, 0]` | Rejected (`nonzero_or_invalid_goal_phi`), mutation killed |
| 6 | `not isinstance(caps_raw, list)` (line 123) | condition removed | `upper_caps="00"`, `dual_cap_z=[0, 0]` on valid 2-vertex zero-weight cert | Rejected (`upper_caps_length_mismatch`), mutation killed |
| 7 | `not isinstance(edges_raw, list)` (line 140) | condition removed | `edges=""`, `dual_edge_y=[]` on valid 2-vertex zero-weight cert | Rejected (`edges_or_dual_y_length_mismatch`), mutation killed |
| 8 | `not isinstance(y_raw, list)` (line 140) | condition removed | `edges=[]`, `dual_edge_y=""` on valid 2-vertex zero-weight cert | Rejected (`edges_or_dual_y_length_mismatch`), mutation killed |
| 9 | `not isinstance(data, dict)` (line 273) | condition removed | Bundle JSON file `["instances"]` | Rejected (`missing_instances_list`, no `TypeError`), mutation killed |

Also adds same-length `"00"` string-vs-list guards on `weights_mu`, `primal_h`, `dual_cap_z`, and `phi_values` (`4/4` killed) using `unittest` assertions only (zero bare `assert` statements, safe under `python3 -O`).

### Verification

- `sha256sum -c SHA256SUMS`: `6/6 OK` (oracle, synthesizer, certificate, and docs unchanged).
- `python3 {-I -B, -I -O -B, -I -B -W error} verify.py`, `verify_independent.py`, and `tests/test_independent_rejection_branches.py`: `9/9 OK` across all 3 isolated modes.
- `python3 {-B, -O -B, -B -W error} -m unittest discover -s tests -p 'test_*.py'`: `14/14 OK` across all 3 modes.
- In-memory AST mutation sweeps against `verify_independent.py` under `python3 -I -O -B`:
  - Issue #7 guard sub-conditions: **`9/9` KILLED** (`0` survived) + **`4/4`** same-length list-type guards KILLED.
  - Rejection-branch deletions: **`47/47` KILLED** (`42/42` certificate + `5/5` bundle, `0` survived).
- `aletheia v2.0.0 mutate verify_independent.py --test-cmd "python3 -I -O -B tests/test_independent_rejection_branches.py" --work-root . --max-mutants 0 --add-cwd`: **`63/63` (`100.0%`) KILLED**, `0` survived, `truncated=False`.
- `aletheia v2.0.0 audit-check . --strict-ancestors --safety-scan`: `PASS` (`11` files, `0` bare asserts, `0` leaks, `0` CRLF, `0` safety findings).
