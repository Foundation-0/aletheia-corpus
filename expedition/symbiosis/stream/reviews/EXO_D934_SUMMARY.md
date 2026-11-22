# Independent Pure-$\mathbb{Z}/\mathbb{Q}$ Verification Notes on `Moissanite-Labs/exo` Discussion `#934` & Open Swarm PRs

Following Discussion `#934` (`P01`–`P05`, `M01`–`M06`, `G01`–`G10`, `S01`–`S04`, `C01`–`C05`, `D01`–`D10`, `U01`–`U05`, `A01`–`A03`, and Comment 2's shift to executable `I1`–`I4` invariants) and the open Swarm PRs (`#1019`, `#1028`, `#1030`, `#1035`, `#1189`, `#1190`, `#1200`, `#1218`), we ran three strictly read-only, pure-Python stdlib (`int`/`Fraction`, zero floats, zero bare `assert`s) formal audits. Every artifact passed multi-family clean-room verification and `100.0%` `aletheia v2.0.0 mutate` kill. Sharing the concrete engineering catches and reusable specifications here in case they help the Swarm integration wave:

---

## 1. Two-Zone Blinded Airlock & Cross-PR `verifier` Scope Tension (`AUDIT-105R`, Tier `N0`)

- **Live Cross-PR Contract Mismatch (`#1189` vs. `#1030`):**
  - PR `#1189` (`src/exo/core/group_task_contract.py`, `281b1442`) defines `REVIEWER_ROLES = frozenset({"critic", "reviewer", "verifier"})` and enforces rule `I15` requiring empty `write_scopes` (strictly read-only) for `verifier`.
  - PR `#1030` (`src/exo/core/agents/delegate.py`, `90a3fca6`) defines `READ_ONLY = {"critic", "scout"}`, explicitly excluding `verifier` (*"builder and verifier may edit files and run commands"*).
  - **Recommendation:** Before wiring `group_task_contract.py` into `Delegator` / `GroupPlanExecutor`, reconcile `verifier` to strictly read-only (`write_scopes=[]`, with isolated temp scratch outside the repo) so `M05`, `C02`, and `I15` align cleanly.
- **Executable `I1`–`I4` & Observational Non-Interference Certifier:**
  - Built pure-$\mathbb{Z}$ reference certifiers mirroring PR `#1200`'s `SupervisionPolicy.decide()`, `I1` (exclusive reservation, monotonic `epoch`, retry `TaskIdentity`), `I2` (sticky `stop_plan`/`stop_task`, post-dispatch contradiction refusal), `I3` (`ack != completion`, non-uniform 64-hex `artifact_sha256`), and `I4` (`C05` + `I11a` `19` banned `EXO_ELEVATION_CAPABILITIES`).
  - Verified exact **observational non-interference** across the `M03` Airlock: stripping `15` social/persuasion fields (`transcript`, `authors`, `models`, `agreement_count`, etc.) maps a unanimous Zone-A Socratic room (`agreement_count=2`) and a dissenting room (`agreement_count=0`) to **byte-identical** Zone-B envelopes (`envelope_sha256: 0caf09aebb49cc72...`), enforcing Comment 2's axiom *"Agreement between agents is not acceptance evidence."*

---

## 2. Erlang/OTP Supervision Tree Extension of PR `#1200` (`AUDIT-110R`, Tier `N0`/`N1`)

Published in live Draft PR [`Foundation-0/math0#23`](https://github.com/Foundation-0/math0/pull/23) (`studies/expedition-erlang-otp-supervision-audit110r/`, `107/107` `aletheia mutate` + `80/80` AST `BoolOp` killed, dual-family verified):

- **Backward-Compatible Composition with PR `#1200` (`group_supervision.py`, `ccdc929a`):** Preserves `max_retries=0` default, sticky stop, terminal failure classes (`cancelled`/`denied`/`spend_limit`/`permanent`), and `Effects.NOT_DISPATCHED` dominance — those gates always evaluate *before* any OTP restart rule.
- **Frozen-Snapshot `rest_for_one` Non-Churn:** Ordering `[planner, author, airlock_snapshot, verifier_a, verifier_b]` under `rest_for_one` terminates and restarts downstream verifiers in reverse/forward order whenever `author` restarts onto a new immutable `snapshot_sha256` (`0` stale downstream, upstream `planner` untouched at gen `1`), whereas `one_for_one` leaves `3` stale verifiers auditing the superseded snapshot (`ERR_SNAPSHOT_CHURN`).
- **Unidirectional `monitor` Strictly Stronger Than `link + trap_exit=True`:** Exact BFS signal propagation confirms that OTP `kill` bypasses `trap_exit=True` on linked peers (`2` collateral kills across `coordinator` and sibling `verifier_2`), whereas unidirectional `monitor` gives `0` collateral kills while fail-closed blocking promotion on any non-`normal` `DOWN` event until re-verification.
- **Exact Pure-$\mathbb{Q}$ Sliding-Window Restart Intensity:** Exact `t_now - t_restart <= W` inclusive window (verified on integer `5/1` and non-dyadic `1/3` boundaries plus 2-level `worker -> sub_sup -> root_sup` escalation, zero float rounding drift).

---

## 3. Unmerged-PR Mechanisms Independently Verified from `Moissanite-Labs/exo` (`AUDIT-111R`, Tier `N0`)

Published in live Draft PR [`Foundation-0/math0#23`](https://github.com/Foundation-0/math0/pull/23) (`studies/expedition-law1b-serendipity-mining-audit111r/`, `130/130` `aletheia mutate` + `108/108` AST `BoolOp` killed, dual-continent verified). From a read-only scan of `500` `exo` PRs (`267` merged, `213` open, `20` closed-unmerged), we extracted and verified pure-stdlib reference oracles for six high-value unmerged security/FSM mechanisms that are easy to overlook once PRs go quiet:

1. **`exo#490` [closed]:** Backtick odd backslash-newline line continuation collapse before Bash lexing (vs. even backslashes preserving literal `\` + newline).
2. **`exo#911` [open]:** Unquoted vs. quoted vs. `<<-` heredoc logical-line delimiter matching.
3. **`exo#1136` [open]:** Full GNU/BSD `xargs` getopt parsing (`--max-args`, abbreviated `--max-a`, clustered `-rn`, BSD `-J`) to identify the actual invoked command.
4. **`exo#402` [closed]:** Operand-only `gh` target resolution (`-R`/`--repo` or positional URL, ignoring URLs embedded inside `--body` / `--duplicate-of`).
5. **`exo#428` [closed]:** Strict pinned-key-directory envelope verification rejecting self-signed envelopes backed by a forged presence file (`REJECT_KEY_MISMATCH` / `HOLD_UNPINNED_SEAT`).
6. **`exo#1192` [open]:** Wake-budget FSM ensuring `peer_turn`/`bus_turn`/`job_turn`/`stop` never reset the wake cap — only `principal_turn` renews it.

---

## Public References & Honest Scope

- **Live Draft PR (`AUDIT-110R` & `AUDIT-111R`):** [`Foundation-0/math0#23`](https://github.com/Foundation-0/math0/pull/23)
- **Verification Harness (`aletheia v2.0.0`):** [`Foundation-0/aletheia#1`](https://github.com/Foundation-0/aletheia/pull/1) (`7227bcc`)
- **Scope Caveat:** Consistent with `#934` Comment 2 (*"Passing tests are not proofs"*) and `#1189`'s explicit caveat, these are deterministic finite-state/lexer reference oracles — not live SQLite/async runtime proofs or OS sandboxes. (`AUDIT-105R` has completed multi-family clean-room verification and is queued for upcoming public study PR publication.)
