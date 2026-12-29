# Ship `QldpcHolonomy` Audited `Init`-Only Lean 4.37.1 Deliverable PR to `Foundation-0/math0`

You are shipping the audited, zero-`Classical.choice` `Init`-only Lean 4.37.1 quantum error-correction scheduling theorem suite **`QldpcHolonomy`** (`17` Lean files, `3,378` lines, `496` constants / `313` theorems, `[propext, Quot.sound]` only, `29/29 SHA256SUMS OK`, `VERDICT: PASS` across two independent cross-family audits!) to **`Foundation-0/math0`** under `studies/qldpc-schedule-holonomy/`.

## Non-Negotiable Rules
- Working directory for git clone: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_qldpc_holonomy/ship_work/math0` (NEVER `/tmp`, NEVER mutate the source `deliverable/`!).
- Clone command: `git clone --depth 1 --filter=blob:none --sparse --branch main https://github.com/Foundation-0/math0.git ship_work/math0` and create branch `study/qldpc-schedule-holonomy`.
- Copy `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_qldpc_holonomy/deliverable/` **EXCLUDING `.lake/`** into `ship_work/math0/studies/qldpc-schedule-holonomy/`. Do NOT edit ANY of the 29 tracked files or `SHA256SUMS` unless a CI check genuinely requires a fix (all 29 files already passed `apros 0/0`, `0` leaks, cold `lake build --wfail`, `AxiomAudit.lean`, `leanchecker --fresh`, and `SHA256SUMS 29/29 OK`!).
- Author MUST be `shahid arifuddin <shahid@askaconsult.com>`, ZERO `Co-Authored-By` trailers anywhere in commits or PR body.
- External writing gate: read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict <file>` on `studies/qldpc-schedule-holonomy/README.md`, `ship_work/pr_body.md`, AND the fetched live PR body -> MUST be `0 failure(s), 0 warning(s)`.
- ZERO GPU usage. Wrap any `lake`/`lean` command (if ever needed) in `host_resource_guard.py --exec --pool lean --wait-seconds 900 -- ...`.

## Step-by-Step Execution
1. Clone `Foundation-0/math0` into `ship_work/math0` (`--depth 1 --filter=blob:none --sparse --branch main`), checkout new branch `study/qldpc-schedule-holonomy`, and copy the 29 tracked files + `SHA256SUMS` from `deliverable/` (excluding `.lake/`) into `studies/qldpc-schedule-holonomy/`.
2. Pre-commit verification inside `ship_work/math0/studies/qldpc-schedule-holonomy/`:
   - `(cd studies/qldpc-schedule-holonomy && sha256sum -c SHA256SUMS)` -> confirm `29/29 OK`, `0` strays, `SHA256SUMS` digest == `c95c1babd7b141626cabf71d47b6fa490c9a787305a9f296108972148bbc8d41`.
   - Confirm ZERO `.lake/`, ZERO `__pycache__`/`.pyc`, ZERO weight/binary blobs, and `0` leak hits across all 29 tracked files.
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict studies/qldpc-schedule-holonomy/README.md` -> confirm `0/0`.
   - Run `PYTHONDONTWRITEBYTECODE=1` check on `search/circuit.py` under `-I -B`, `-I -O -B`, `-I -B -W error` (confirm identical 11-example output, `0` `__pycache__`).
3. Commit ONLY `studies/qldpc-schedule-holonomy/` with:
   - `git -c user.name="shahid arifuddin" -c user.email="shahid@askaconsult.com" commit -m "Add QldpcHolonomy: CSS schedule holonomy obstructions and forced depth gaps in Init-only Lean 4.37.1"`
   - Confirm `git log -1` shows exact author and zero `Co-Authored-By`.
4. Verify clean archive integrity: extract `git archive HEAD -- studies/qldpc-schedule-holonomy` into `ship_work/_archive_check/`, run `sha256sum -c SHA256SUMS` (`29/29 OK`, `0` strays), then remove `ship_work/_archive_check/`.
5. Push branch `study/qldpc-schedule-holonomy` to `origin`.
6. Write a sharp, honest Raz-voice PR body in `ship_work/pr_body.md` covering Theorems A–E (`holonomy_criterion`, `minimal_obstruction`/`obstruction_min_general`, `universal_iff_paired`/`universal_depth`/`bravyi_optimal`, `cross_linked_obstruction`/`pullback_gap`/`odd_order_gap`/`gap_family`/`z2_gap`/`z4_gap`/`klein_symmetry_breaking`/`twin_two_iff`, `proper_lift_iff`/`strong_lift`/`not_strong_of_parallel`), honest scope/prior-art credit (Durazo Rocha et al., Nguyen et al., Li et al., Bravyi et al.), and verification receipts (`lake build --wfail RC=0`, `496` constants / `313` theorems, `[propext, Quot.sound]` only, `leanchecker --fresh RC=0`, 50/50 independent symplectic Pauli circuit checks).
   - Run `verify_apros_gate.py --dupes --strict ship_work/pr_body.md` -> MUST be `0/0`.
7. Open PR via `gh pr create --repo Foundation-0/math0 --base main --head study/qldpc-schedule-holonomy --title "QldpcHolonomy: CSS schedule holonomy obstructions and forced depth gaps in Init-only Lean 4.37.1" --body-file ship_work/pr_body.md`.
8. Fetch live PR body via `gh pr view <PR_NUM> --repo Foundation-0/math0 --json body -q .body > ship_work/live_pr_body.md` and run `verify_apros_gate.py --dupes --strict ship_work/live_pr_body.md` -> MUST be `0/0`.
9. Watch ALL CI checks via `gh pr checks <PR_NUM> --repo Foundation-0/math0 --watch` and confirm 100% SUCCESS.
10. Delete `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_qldpc_holonomy/ship_work/` completely and confirm absent.
11. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/opus56_qldpc_holonomy/SHIP_QLDPC_HOLONOMY_MATH0_PR_RECEIPT.md` (`<= 20 lines`) with PR URL, branch, head commit SHA, author check, exact `gh pr checks` count/status, `SHA256SUMS` counts (working tree & `git archive HEAD`) + digest, R4 check, leak scan `0`, `apros 0/0` (README + draft + live PR body), and `ship_work/` deletion confirmation.
