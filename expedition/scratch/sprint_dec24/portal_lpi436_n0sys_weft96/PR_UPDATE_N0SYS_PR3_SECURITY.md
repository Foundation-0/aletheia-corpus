Commit `e64a9aa` unifies this branch with the hardened Phase 0 and Phase 1 adjudication core while preserving and hardening `n0sys/state.py` (`adjudication_state_hash` and `adjudication_transfer_state_hash`).

## Security fixes landed

The earlier commit (`9309ba9`) kept the unpatched Phase 0 adjudication core, leaving six soundness bugs live on this branch. Every bug is now closed and covered by regression tests and implementation mutants:

| Issue | Previous behaviour (`9309ba9`) | Fixed behaviour (`e64a9aa`) |
| --- | --- | --- |
| Numerical observation as sole proof support | Promoted to `verified` | Blocked at write time (`unsupported_promotion`) |
| Forged ray node used as downstream support | Downstream promotion `verified` | Rejected (`rejected_unsupported_promotion`) |
| Certificate unbound from node statement | `9/2` cert verified statement claiming `4` | Blocked at write time (`promotion_statement_mismatch`) |
| Countered refuter masking uncontested refuter | Abstained (`abstain_unresolved_conflict`) | Refuted (`refuted`) |
| Hidden `assumptions_required` on `supports` edge | Unconditional promotion `verified` | Blocked at write time (`incompatible_assumptions`) |
| Circular proof ancestry via promotion record | Integrity passed and `verified` | Blocked at write time (`proof_cycle`) |
| Verifier raising `TypeError` with node context | Retried without context and `verified` | Single fail-closed call (`rejected_unsupported_promotion`) |

## Live state hash hardening (`n0sys/state.py`)

`adjudication_state_hash` and `adjudication_transfer_state_hash` now evaluate inside a single validated graph snapshot (`_snapshot` and `_check_snapshot`) and bind the full conflict context used by the hardened adjudicator:

- Canonical claim-identity refutations across re-recorded nodes sharing `[subject, statement, domain_tag, assumptions, structured_claim]`.

- Transitive attacker and counter-attacker proof closures, so withdrawing an attacker's proof premise invalidates cached state keys.

- Promotion-path withdrawals, parallel support rescoping, target withdrawal on transfers, and edge metadata changes, while keeping unrelated graph appends as cache hits.

## Verification

| Check | Result |
| --- | --- |
| `verify_phase0.py` / `mutate_phase0.py` | 67/67 checks PASS; 112/112 mutants KILLED |
| `verify_phase1.py` / `mutate_phase1.py` | 63/63 checks PASS (incl. F8 state-hash suite); 94/94 mutants KILLED (5 on `n0sys.state`) |
| `independent_checks.py` | 27/27 checks PASS (standard library only) |
| F8 timeline scorecard (24 live queries) | Proof-hash cache: 12 stale approvals; live state-hash cache: 24/24 matches, 0 stale approvals |
| `run_r4.py --check --jobs 6` (`-I -B`, `-I -O -B`, `-I -B -W error`) | Byte-identical stdout (`b3d8228a124e`), 34/34 `SHA256SUMS.txt` OK, 0 lint or cleanliness violations |
| All 8 standalone exploit reproductions | 8/8 blocked or rejected |
