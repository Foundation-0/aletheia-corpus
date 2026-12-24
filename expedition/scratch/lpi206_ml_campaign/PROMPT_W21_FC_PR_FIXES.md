You are fixing three open Lean 4 pull requests on `google-deepmind/formal-conjectures` that received `CHANGES_REQUESTED` reviews from `bocowgill` on 2026-12-21T04:21-04:23Z.

Read the verbatim review dossiers first:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/pr_reviews/fc_10793.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/pr_reviews/fc_10794.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/pr_reviews/fc_10795.md`

### Workspace & Git Rules
- Reuse the local mirror/cache at `[REDACTED_SECRET:unix_home_path]/.cache/0thernes-mirror/formal-conjectures` (do NOT corrupt the mirror itself; clone or add a clean worktree at `[REDACTED_SECRET:unix_home_path]/Projects/fc-pr-fixes` with shared git objects and reuse `.lake` oleans if compatible, or `lake exe cache get`).
- Check git remotes (`ahrazzle/formal-conjectures` fork vs `google-deepmind/formal-conjectures` upstream) and inspect each PR head cleanly via `gh pr view <num> --repo google-deepmind/formal-conjectures`.
- Set git author/committer on all commits:
  `GIT_AUTHOR_NAME="Ahraz Arifuddin" GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com" GIT_COMMITTER_NAME="Ahraz Arifuddin" GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"`
- Run Lean builds sequentially (one branch at a time, never parallel `lake build` processes).
- Never use `sorry` where a complete proof is intended; ONLY use `sorry` on statement-only declarations tagged per `formal-conjectures` `CONTRIBUTING.md` (specifically `#10793` where `bocowgill` explicitly requested retaining statements and linking external proofs via `formal_proof` / Palomar, or `#10794` ONLY if it cannot cleanly be shortened under 50 lines).

### Exact Requirements Per PR

1. **PR #10795 (`feat/beal-finite-of-abc`):**
   - `bocowgill` requested:
     a) Fold the conditional statement and proof into `FormalConjectures/Wikipedia/BealConjecture.lean` alongside the existing open conjecture (delete the separate solved-only module `FormalConjectures/Wikipedia/BealOfABC.lean` and remove any references to it in root/imports if any).
     b) Rebase cleanly on current upstream `main` if needed.
     c) Shorten the proof using `bocowgill`'s exact suggestion: assume the finiteness form `ABC.abc` at `ε = 1/12`; once the radical bound is established, every Beal counterexample has `rad(A^x B^y C^z)^(13/12) <= (C^z)^(143/144) < C^z` since `C^z >= 2`, so the desired set is a subset of the finite abc-exception set. Aim for a clean, idiomatic, complete proof well within the 25-50 line `CONTRIBUTING.md` limit!
   - Verify with `lake --wfail build FormalConjectures.Wikipedia.BealConjecture` (and any repo style/lint scripts) with ZERO warnings and ZERO errors.

2. **PR #10794 (`feat/fermat-catalan-of-abc`):**
   - `bocowgill` requested:
     - Either shorten the proof development from ~80 lines down to fit the `CONTRIBUTING.md` 25-50 line guidance (preferred if clean, readable, and complete without `sorry`!), OR retain the conditional statement with its source citation and host the full proof externally via `formal_proof` / Palomar.
   - Try golfing/simplifying cleanly to `<= 45` added proof lines first (e.g., using `ABC.abc` directly as in `#10795`!). If you can get a clean, readable complete proof `<= 48` added lines passing `lake --wfail build`, do that! Otherwise, host the full verified proof cleanly in a PR/branch on `Foundation-0/math0` and link via the exact `formal_proof` / Palomar convention used elsewhere in `formal-conjectures`.
   - Verify `lake --wfail build` on the target module with ZERO warnings and ZERO errors.

3. **PR #10793 (`feat/erdos-936-factorial-and-sub-one-of-abc`):**
   - `bocowgill` explicitly requested:
     a) Retain the three conditional statements in `936.lean` (matching CrowdMath and Cushing-Pascoe on erdosproblems.com/936), remove the 158-line inline proof from `formal-conjectures`, host the verified proof externally, and link the exact conditional results using `formal_proof` / Palomar syntax (inspect existing `formal_proof` usages and `CONTRIBUTING.md` in the `formal-conjectures` repo so the exact attribute/URL/doc format matches!).
     b) Fix the CI failure completely so `lake --wfail build` passes on `936.lean` with ZERO warnings and ZERO errors!
     c) Check whether the full verified Lean 4 proof is already hosted on `Foundation-0/math0` (check `[REDACTED_SECRET:unix_home_path]/Projects/math0` or `gh pr list --repo Foundation-0/math0`). If not already on `Foundation-0/math0` `main` or a stable branch/PR, verify the full proof compiles cleanly and commit/push it to a clean branch/PR on `Foundation-0/math0` so the external link resolves honestly! (Note: inspect `formal-conjectures` for how `formal_proof` URLs are formatted, e.g. Palomar / GitHub permalink, and follow repo conventions strictly.)

### External Writing & Hygiene Gate (MANDATORY)
- Before pushing or posting any PR comment / PR body edit, follow `apros` + `clean-writing` v1.9.2:
  - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/clean-writing.md`.
  - ZERO em dashes (`—` or `--` used as em dash) in PR titles, PR bodies, PR comments, and new docstrings!
  - ZERO internal IDs (`LPI-*`, `SOP-*`, `Track S*`, `EXP-*`, `KG-*`, `W20`) and ZERO `/home/` local paths!
  - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes <textfile>` on every PR comment/body text before posting (`rc=0`).
- Push each fixed branch to the PR head branch on the fork (`ahrazzle/formal-conjectures`), update PR bodies if needed, and post a brief, accurate, polite response to `bocowgill` on each PR (`#10793`, `#10794`, `#10795`) detailing what changed and the exact `lake --wfail build` verification.

### Output Report
Write a concise report (`<= 60` lines) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_FC_PR_FIXES.md`
containing for each of `#10793`, `#10794`, `#10795`: old head SHA, new pushed head SHA, line counts, exact `lake --wfail build` result, external proof link (if used), and posted comment URL.
