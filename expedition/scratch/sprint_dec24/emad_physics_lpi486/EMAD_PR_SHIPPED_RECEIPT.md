# Shipped receipt: emad-ii/physics PR #4

## Live PR

- URL: https://github.com/emad-ii/physics/pull/4
- Title: Signed clocks, spherical horizons, mirror row-sum criterion, and hidden current rank 59
- State: OPEN
- Base: `main` on `emad-ii/physics`
- Head: `ahrazzle:proofs/signed-clock-horizons-mirror-kernel`
- Commit SHA: `25c20f4b01e1a0e4102f8acca74bac4001ff9a7a`
- Commit message: "Prove signed clock, horizon trichotomy, mirror row-sum, and hidden current rank 59"
- Base commit: `b073039c750e2f1dab7c817eacd229f091495a7a` (upstream/main at branch point)

## Diff stat

`4 files changed, 380 insertions(+), 32 deletions(-)`

- `Derivations/Alike.lean` (+91/-0)
- `Derivations/ClockProjection.lean` (+95/-32 net across hunks; 95 changed lines)
- `Limits.lean` (+76/-0)
- `Physics/Cascade/EightCurrent.lean` (+150/-32 net across hunks; 150 changed lines)

`git status --short` after apply showed only the four modified `.lean` files. `git apply --check` exited 0 before apply.

## Hygiene audit of EMAD_PR_PATCH.diff (pre-push)

- `/home/` paths: 0
- Secrets / tokens / keys: 0
- Internal tracking IDs (`LPI-*`, `SOP-*`, `K-*`): 0
- AI vendor / model / CLI names: 0
- `sorry` / `admit` / `axiom` / `native_decide` additions: 0
- Non-ASCII: only standard Lean math symbols inside code (no prose punctuation)

## apros gate results

Command (both runs): `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict <file>`

- Staged body `./EMAD_PR_BODY.md`: PASS, 0 failures, 0 warnings, exit 0
- Live read-back `./EMAD_PR_LIVE_READBACK.md` (fetched via `gh pr view ... --json body --jq '.body'`): PASS, 0 failures, 0 warnings, exit 0
- Staged vs live diff: identical content; GitHub appends one trailing blank line in the rendered body

## Verification receipts cited in the PR body

- Lean 4.35.0, `-DwarningAsError=true`
- Integrated dependency-cone build: 46/46 modules, rc=0, FAILURES=0, 712.88s, including all 4 modified modules and direct consumers `Determination`, `Derivations.Gravity`, `Derivations.EventMoments`, `Derivations.SignedLimit`
- `#print axioms`: all 19 audited declarations depend only on `[propext, Classical.choice, Quot.sound]`; AXIOM_AUDIT_RC=0
- Full repo `Checks.lean` / `Replay.lean` not run locally; noted in the PR body as runnable in CI
