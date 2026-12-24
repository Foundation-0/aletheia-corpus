# Brief: `math0-eim1-pr` — Package Opus 5.6 Verified EIM-1 Discrete Coding Bounds into `Foundation-0/math0` PR (`SOP-11b/14/24`)

## Source Package (Already Verified `LEAN_RC=0` & `188,445` Exact Checks!)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_pure_math_opus56/Eim1CodingBounds.lean` (`13/13` Pure-`Init` Lean 4 theorems, `0 sorry`, `0` custom axioms, `0 native_decide`)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_pure_math_opus56/verify_eim1_pure_math.py` (`188,445` exact checks in `21` groups, 3-mode R4 byte-identical)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_pure_math_opus56/PROOFS_AND_BOUNDS.md` (`34K` full mathematical proofs & self-audit)

## Steps
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first (mandatory `SOP-24` external writing gate for README + PR description!).
2. Inspect `[REDACTED_SECRET:unix_home_path]/Projects/math0` (or locate the local clone of `Foundation-0/math0` via `find [REDACTED_SECRET:unix_home_path]/Projects -maxdepth 3 -name 'math0'`; check `git status` & recent PR layout — e.g. how PR #324 was structured!).
3. Create a clean feature branch from up-to-date `origin/main` (e.g., `feat/sparse-event-bitfield-coding-bounds`), add a self-contained subfolder (e.g., `sparse_event_coding_bounds/` — mirror PR #324's exact convention!) containing:
   - `Eim1CodingBounds.lean` (rename namespace/file if appropriate OR keep `Eim1CodingBounds.lean` cleanly; verify standalone `$HOME/.elan/bin/lean Eim1CodingBounds.lean` exits `0` AND if `math0` has a `lakefile` that builds Lean packages, check whether PR #324 hooked into `lake` or stayed standalone — follow `math0` repo conventions cleanly!),
   - `verify_eim1_pure_math.py` (re-run 3-mode R4 `-I -B`, `-I -O -B`, `-I -B -W error` inside the repo dir to verify byte-identical `188,445` checks!),
   - `PROOFS_AND_BOUNDS.md` (sanitize any local `/home/` host paths or internal IDs if present — keep all mathematical rigor intact!),
   - `README.md` (written cleanly in Raz's voice per `apros` skill, ZERO internal IDs like `LPI-*`/`KG-*`/`SOP-*`/`CS-*`/`EXP-*`, ZERO `/home/` paths, ZERO secrets, explicit Law-4 scope tags!),
   - `SHA256SUMS` (generated via `sha256sum` over the files in the folder).
4. Validate `README.md` and the PR body text with:
   `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes <file>` (`RC=0`!).
5. Check `0` secrets, `0` `/home/` paths, `0` internal IDs across the diff, commit cleanly, push branch to `origin`, and open a PR on `Foundation-0/math0` using `gh pr create`.
6. Post a compact (`<= 8` lines, `<= 1500 B`) `[done]` receipt on the board with PR URL, commit SHA, Lean RC, R4 check count, and `apros` RC, then park on `swarm_wait`.
