# Brief: council-soko-prs

Role: Blinded multi-arch external-CLI council router (`SOP-11`) auditing 3 conflict-free local PR branches + `apros` PR package staged for PI's public repository `ahrazzle/soko` before pushing or opening PRs (`$0` push/PR).

## Mandatory Profiles & Rules
- Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md`.
- Enforce **H4 (0 Claude)** — run 2 independent non-Claude external CLI architectures via `scripts/ext_worker_run.py` (Tier-P1: `hermes` + `vibe`).
- **Clean-Prompt Rule:** ZERO model/vendor/tier/CLI names inside the blinded prompt sent to external auditors!
- Snapshot diffs/files for all 3 branches from `$HOME/Projects/expedition/worktrees/soko-pr-prep` (`pr/hygiene-guards-license @ e27a5101`, `pr/formal-lean4-packed24-flowcut @ 5f730cb9`, `pr/rescue-confident-euler @ 7f30d25b` vs `main @ 0e3b454d`) + `$HOME/Projects/expedition/scratch/SOKO_PR_PACKAGE.md` into `$HOME/.cache/aletheia-snaps/soko_prs_audit/` (remove snapshot cleanly after verdict).

## Audit Scope
Verify ALL 3 PRs + PR `#64` review comment adversarially:
1. **PR 1 (`pr/hygiene-guards-license @ e27a5101`, `11` files):** Apache-2.0 `LICENSE`, `oracle.py:872` `assert -> FAILED_BASELINE` (no bare `assert` regressions, clean error semantics under `-O`), `compiler`/`harvester` `numpy` guards, `3x -I` tests (`78/78` + `9/9`).
2. **PR 2 (`pr/formal-lean4-packed24-flowcut @ 5f730cb9`, `11` files):** `formal/` Lean `4.36.0` (`200/200 []`, `leanchecker --fresh RC=0`, `0` forbidden axioms/sorry/admit), exact-Q verifier, C11 `ASan+UBSan` scalar+AVX2 3-way golden parity (`c0afe527`), `DOT_LAKE=0`/`ELF=0`/`PYCACHE=0`.
3. **PR 3 (`pr/rescue-confident-euler @ 7f30d25b`, `66` files):** Cleanliness & safety of the 7-commit cherry-pick of `dvn/confident-euler-k73fiz` + `plan.py`/`test_route_lineage` portability fix: check EVERY file for ANY host paths (`[REDACTED_SECRET:unix_home_path]`, `[REDACTED_SECRET:macos_users_path]`, etc.), secrets, binaries, unverified stubs, or merge conflicts with PR 1 / PR 2!
4. **Public Hygiene & `apros` (`SOP-24`):** Check `SOKO_PR_PACKAGE.md` PR titles/bodies & PR `#64` review comment for ZERO internal IDs (`Track *`/`EXP-*`/`SOP-*`/`CS-*`/`AUDIT-*`/`#6xxx`), ZERO host paths/secrets (especially make sure the PR `#64` comment points out the leak WITHOUT repeating any secret/private path!), and authentic `apros` tone.
5. **Verdict:** Emit per-PR `P0 | P1 | P2` counts AND per-PR verdict (`CLEAR_FOR_PUBLIC_PR` or `FIX_REQUIRED`) so clean PRs can ship even if one branch needs a minor fix!

## Deliverable
- Write full blinded audit report to: `$HOME/Projects/expedition/verification/reports/AUDIT_SOKO_PRS_R1_DEC05.md`
- Append verdict record to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
- Clean up `$HOME/.cache/aletheia-snaps/soko_prs_audit/` post-verdict.
- Final turn: `post_message` (`<=8L / <=1,500 B` `[done]` with report path, SHA-256, per-PR `P0|P1|P2` & verdicts) + `swarm_wait`.
