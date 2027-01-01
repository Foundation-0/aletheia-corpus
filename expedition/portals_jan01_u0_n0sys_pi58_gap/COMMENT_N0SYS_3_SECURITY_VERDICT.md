Independent exploit replay across the open pull request heads resolves the earlier R1 `P0:7` audit discrepancy (`AUDIT_N0SYS_PHASE1_VERDICT.md`, which audited the unpatched Phase 0 core and first commit `9309ba9472a2`).

## Live 25-probe security matrix

Twenty isolated runtime and state-hash probes plus five R1 fixture and prose mutation checks were executed against clean archives of each commit.

| Pull request / commit | Base branch | Runtime + F8 probes blocked | R1 fixture/prose bypasses blocked | Live status |
| --- | --- | --- | --- | --- |
| PR #2 (`8e75f2343f86`) | `main` | 4 / 20 (16 vulnerable, live P0s) | N/A (Phase 0 only) | Unsafe to land standalone |
| Commit 1 (`9309ba9472a2`) | `8e75f2343f86` | 4 / 20 (16 vulnerable) | Vulnerable under R1 | Historical ancestor only |
| PR #4 (`04293a601608`) | `main` | 19 / 20 (0 P0s; `n0sys/state.py` absent) | 5 / 5 blocked | Superseded (no F8 live state keys) |
| PR #3 head (`e64a9aa6feb0`) | `feat/phase0-deterministic-controls` | 20 / 20 blocked | 5 / 5 blocked | 25 / 25 blocked (`P0:0`, `P1:0`) |

All R1 P0/P1, R3 P0/P1, and R4 P1 soundness bugs reproduce on `8e75f2343f86` and `9309ba9472a2`. These include forged ray support, numerical observation support, unproven support and `depends_on`, unbound `9/2` certificates on a false `4/1` claim, and countered refuter masking.

They also include unmet `assumptions_required`, cross-domain promotion, circular promotion ancestry, `TypeError` retry bypass, callback mutation, attacker withdrawn proof, twin-claim refutation bypass, and unbound runner checks.

Every one of those probes is blocked on `e64a9aa6feb0`. Live `n0sys/run_r4.py --check --jobs 4` on `e64a9aa6feb0` exited 0 (`34/34` manifest sums, `problems=0`, `fresh_gates_ok=true`, `receipt_hash=4fd21b3cf3b08dac42e4d1f714de51d6f5098db33eef5abe1570684dd708a512`).

`n0sys/state.py` on `e64a9aa6feb0` keeps unrelated appends as cache hits while invalidating both `adjudication_state_hash` and `adjudication_transfer_state_hash` on canonical twin-claim refutations and withdrawals of an attacker's proof premise.

## Two remaining non-P0 items before landing

- **Base branch and commit history:** this branch still targets `feat/phase0-deterministic-controls`, with vulnerable commits `8e75f2343f86` and `9309ba9472a2` in its ancestry. Retargeting the base to `main` and landing as a single squashed commit avoids exposing those intermediate heads on `main`.

- **Fixture-harness scope note (`PHASE1_REPORT.md:9`):** the report states that F5 through F7 rely on allowlisted synthetic proof witnesses. Live execution against stock `EvidenceGraph` confirms that `F1::q_T_proven`, `F1::q_T_cond2_proven`, `F3::q_X_proven`, and `F3::q_Y_proven` also return `rejected_unsupported_promotion` without `benchmark_graph()` witnesses; only F4 verifies on the stock engine.

Updating `PHASE1_REPORT.md:9` also requires regenerating the hash-pinned report template digest in `n0sys/run_r4.py` and `SHA256SUMS.txt`.
