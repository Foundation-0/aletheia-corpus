# Brief: soko-prs-prep

Role: Codebase engineer preparing clean, verified, atomic PR branches and `apros`-compliant PR descriptions for PI's public repo `ahrazzle/soko` (DO NOT push or open GitHub PRs yet — stage locally & verify for blinded council audit first, because `ahrazzle/soko` is `isPrivate: false`!).

## Context
- Prior excavation receipt: `$HOME/Projects/expedition/scratch/SOKO_PORTAL_EXCAVATION.md` (`42363b0f`).
- Verified Lean 4 + C11 proof work already passed blinded R2 (`AUDIT_SOKO_PACKED24_R2_DEC05.md`) and lives in `Foundation-0/aletheia-frontier-specs` (`Packed24Ternary.lean` `96/96 []`, `FlowCutConservation.lean` `104/104 []`) plus local `expedition/` C11 tests.
- Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` and `$HOME/.agents/skills/apros/SKILL.md` + `$HOME/.agents/skills/apros/references/source-examples.md` (`SOP-24` mandatory for ALL PR titles/bodies/comments!).

## Tasks
1. Locate or clone `ahrazzle/soko` into `$HOME/Projects/expedition/worktrees/soko-pr-prep` (check existing local copies first; leave `main` untouched). Verify `gh repo view ahrazzle/soko --json isPrivate,defaultBranchRef,licenseInfo`.
2. Inspect all actionable improvements from `SOKO_PORTAL_EXCAVATION.md` directly against `origin/main`:
   - **PR 1 (`pr/hygiene-guards-license`):**
     - Add Apache-2.0 `LICENSE` if absent (verify repo intent/copyright header with existing files — check if another license is referenced in README/pyproject first!).
     - Fix `oracle.py:872` bare `assert` (and scan for any other bare `assert`s in production/oracle code so `python3 -O` does not silently disable checks).
     - Fix `compiler.py:479` missing `numpy` guard (and check clean error message / optional dependency handling).
     - Add focused regression unit tests passing `3x` under `-I -B`, `-I -O -B`, and `-I -B -W error`.
   - **PR 2 (`pr/formal-lean4-packed24-flowcut`):**
     - Port our verified `Packed24Ternary.lean` (`96/96 []`) + `FlowCutConservation.lean` (`104/104 []`) + minimal Lean `4.36.0` `lakefile.toml`/`lean-toolchain` + C11 `ASan+UBSan` parity harness into a clean self-contained subdirectory (e.g., `formal/` or matching `soko`'s existing layout — check existing proof directories first!).
     - Run `lake build` (`-j2` max — host has `6.4 GiB` MemAvailable!), `leanchecker --fresh`, and C11 `ASan+UBSan` + C↔Py bit-exact tests. Ensure `DOT_LAKE=0` / `ELF=0` / `PYCACHE=0` in git status!
   - **Triage & PR Review Drafts (in `scratch/SOKO_PR_PACKAGE.md`):**
     - Inspect open public PR `#64` for the exact path leak and draft a clean, minimal `apros` review comment (and/or fix patch) without leaking anything further.
     - Inspect orphan branch `dvn/confident-euler-k73fiz` (`66` files, no PR) and verify which changes are already superseded vs uniquely valuable (`mcproof-holdout-cap`, etc.) — draft an explicit PR recommendation or staged branch `pr/rescue-confident-euler` if clean and non-conflicting.
3. Run `audit-check --safety-scan` on all new/modified files (`0` internal IDs like `Track *`/`SOP-*`/`AUDIT-*`/`CS-*`, `0` `[REDACTED_SECRET:unix_home_path]`, `0` secrets, `0` compiled binaries/`WEIGHTS=0`).
4. Write exact branch names, commit SHAs, test receipts, and full `apros`-polished PR titles/bodies/comments to:
   `$HOME/Projects/expedition/scratch/SOKO_PR_PACKAGE.md`

## Constraints
- DO NOT `git push` or run `gh pr create` / `gh pr comment` yet (local staged commits ONLY until blinded council PASS).
- Stay `<350K` context (`rg -n`, `<=120L` slices).
- Final turn: `post_message` (`<=8L / <=1,500 B` `[done]` with receipt path, SHA-256, branch SHAs, test counts) + `swarm_wait`.
