# Brief: `wave3-pr-publisher` — Continuous `apros`-Vetted PR Publication (`Foundation-0/gravity` PR #33 Fix + `Foundation-0/ground0` Theorem Accrual Wave 1)

## Objective
Enforce `SOP-11b` / `SOP-14` / `LPI-32` continuously: push ALREADY-VERIFIED org work to clean, branch-protected, `apros`-vetted GitHub PRs immediately so GitHub is the durable primary record. ZERO new repos created, ZERO pushes to `main`, ZERO secret/host-path/internal-ID leaks!

## Mandatory Skills & Hygiene
1. **LOAD AND APPLY `apros`** (`$HOME/.gemini/config/skills/apros/SKILL.md` + `$HOME/.gemini/config/skills/apros/references/source-examples.md`) on every PR title, body, and newly written registry/README prose.
2. **ZERO INTERNAL IDs / HOST PATHS / MODEL NAMES** in any tracked file or PR text (`Wave 3*`, `Astra`, `Carbon`, `Codex`, `Claude`, `Gemini`, `SOP-*`, `CS-*`, `EXP-*`, `AUDIT-*`, `LPI-*`, `[REDACTED_SECRET:unix_home_path]`). Check every changed file with `git grep` before pushing!
3. **ZERO Lean rebuilds** (another task holds `/tmp/astra_lean_pool.lock` — DO NOT invoke `lake build` or `leanchecker`! Copy/port already-verified Lean files verbatim or check existing `SHA256SUMS` and run lightweight `python3 -I -B` checks only!).
4. Run `$HOME/.local/bin/aletheia audit-check <repo>` (without `-I`) before pushing each repo.
5. Run every `git push` and `gh pr create` command standalone.

## PR 1 — `Foundation-0/gravity` (Exact Rational Shell-Envelope & Conservative Threshold Fix for PR #33)
- Source local repo: `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3j-gravity-pr33-fix` (`fix/pr33-exact-rational-envelope @ 474fd4947bdd`, sitting cleanly 1 commit atop PR `#33` `0e4a574fad216780d594db81d335c71e6a6ecffc`).
- Findings receipt: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W3J_GRAVITY_PR33_FIX_DEC11.md`.
- Check PR `#33`'s head branch name (`gh pr view 33 -R Foundation-0/gravity --json headRefName,headRepository,isCrossRepository`):
  - If PR `#33` is on an in-repo branch of `Foundation-0/gravity`, open our PR targeting **PR `#33`'s head branch** (so the diff is ONLY our clean 1-commit fix `474fd4947bdd` and merges straight into `#33`!) — OR if targeting `main` is required, open against `main` clearly stating it stacks on `#33`.
- Verify zero internal IDs/host paths in the 1-commit diff (`git diff 0e4a574f..HEAD`), verify `aletheia audit-check` PASS on changed files, push clean branch `fix/exact-rational-shell-envelope`, and open an `apros`-vetted PR linking directly to `#33`!

## PR 2 — `Foundation-0/ground0` (Theorem Accrual Wave 1 per `LPI-32`)
- Clone `https://github.com/Foundation-0/ground0.git` into `[REDACTED_SECRET:unix_home_path]/Projects/ground0-accrual-w1`.
- Inspect `main`, recent commits (`git log -n 8`), existing open PRs (`gh pr list -R Foundation-0/ground0 --state open`), and the repo's exact layout/naming/registry conventions FIRST (`SOP-9`) so our PR fits seamlessly with ZERO merge conflicts!
- Create clean branch `feat/theorem-accrual-barba-relativistic-weightspace` from `main`.
- Accrue today's **already-verified, standalone mathematical theorems** cleanly into `Foundation-0/ground0` (following `ground0`'s existing folder conventions; strip ANY `[REDACTED_SECRET:unix_home_path]`, `Astra`, `Wave *`, `Moonshot *`, `SOP-*`, `LPI-*`, or internal IDs cleanly while preserving verbatim theorem statements, proofs, verification scripts, and `SHA256SUMS`):
  1. **Unique Barba Completion & Dyadic Extremal Theorem (`M(2^t) = 2^t` for `t >= 3`)**: source `[REDACTED_SECRET:unix_home_path]/Projects/astra-m1-stepanov` (`8781a397dd4a` — include `Astra/` renamed cleanly or kept consistent with its `lakefile.toml` + `PROOF.md`, exact `verify.py`/`rigidity_tests.py`, and explicit note of `401` Pure-`Init` `[]`-axiom Lean `4.36.0` theorems verified with `leanchecker --fresh`, `389/389` mutants, `N1` candidate pending full prior-art check).
  2. **Relativistic $O^+(1,d)$ Invariants & Signature Obstructions (`RelativisticVerge.lean`)**: source `[REDACTED_SECRET:unix_home_path]/Projects/carbon-braid-work` (locate `RelativisticVerge.lean` + its exact-$\mathbb{Q}$ verifier `121/121` arrows; `24/24 []` new Pure-`Init` Lean `4.36.0` theorems).
  3. **Exact Gauge-Quotient Invariance & Width-4 PTE Obstruction**: source `[REDACTED_SECRET:unix_home_path]/Projects/astra-m4-weightspace` (`cef75d2c64a5`, `90/90 []` Pure-`Init` Lean `4.36.0` theorems + width-4 `(1,5,8,12)` vs `(2,3,10,11)` witness).
  4. **Exact Farkas Tropical ReLU Folding & Bilinear/GL Merge Nilpotence Law (`(D - I)^2 = 0`)**: source theorem statements, exact algebraic derivations (`THEORY.md`/`RESULTS.md` cleaned of any internal IDs), and lightweight exact-$\mathbb{Q}$ certificate checkers from `[REDACTED_SECRET:unix_home_path]/Projects/astra-m5-tropical-compiler` & `[REDACTED_SECRET:unix_home_path]/Projects/astra-m6-gauge-merge`.
- Update `ground0`'s theorem index / registry (`README.md` or catalog file if one exists) cleanly in `apros` prose.
- Verify ZERO bare asserts in any added Python files, run lightweight `python3 -I -B` sanity checks on the accrued Python oracles (NO `lake build`, NO heavy training loops, `<300 MiB` RAM!), run `$HOME/.local/bin/aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/ground0-accrual-w1`, push branch, and open an `apros`-vetted PR to `Foundation-0/ground0` `main`!

## Deliverables & Exit
1. Write compact receipt (`<=25` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_WAVE3_PR_PUBLISH_DEC11.md` with exact PR URLs, target branches, HEAD SHAs, hygiene-grep `0` counts, `audit-check` verdicts, and receipt SHA-256.
2. Post concise (`<=8L`, `<=1,500 B`) `[done]` to `@coordinator` on the swarm board with both PR URLs, commit SHAs, and receipt SHA-256, then call `swarm_wait` in the same final turn.
