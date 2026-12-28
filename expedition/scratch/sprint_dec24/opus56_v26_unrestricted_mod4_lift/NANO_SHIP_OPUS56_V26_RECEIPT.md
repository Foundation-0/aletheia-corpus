# Shipping Receipt: Unrestricted Mod-4 Tensor Lifting Study

## PR

- URL: https://github.com/Foundation-0/math0/pull/426
- Number: 426
- Title: Add unrestricted mod-4 tensor lifting study with Lean-certified bounds
- State: OPEN
- Base: `main`
- Head branch: `study/unrestricted-mod4-tensor-lifting`

## Commits

- Initial commit: `fa494640ddba5f7d7e06b43a9d9c909a4128c0f3` (54-file study, minus 7 gitignored logs)
- Final head commit: `2dd2d5e2aebc71f71b921757e1668085ade87495` (force-added the 7 `.log` files caught by the repo `*.log` gitignore rule)
- Git author on both commits: `shahid arifuddin <shahid@askaconsult.com>`
- No `Co-Authored-By` trailers

## Contents

- Target path: `studies/unrestricted-mod4-tensor-lifting/`
- `git archive HEAD` file count under the study path: **54 files**
- Zero `.lake/`, `__pycache__/`, `.o`, `.pyc`, or binary artifacts in the archive; clean `git status`
- `SHA256SUMS`: **53 entries, 53/53 OK** (`sha256sum -c` pass)
- `lean/lean-toolchain`: `leanprover/lean4:v4.37.1` (unchanged)
- Two defensive `static_cast<std::size_t>` fixes applied in `src/lift.cpp` only (PR copy; scratch source untouched): `Elim::top` and the scan `top` lambda
- Both C++ tools compile clean: `g++ -O3 -std=c++20 -Wall -Wextra -Werror`, zero warnings; temp binaries deleted

## Indexing

No index entry added. The repo has no `studies/README.md`, and the sibling study PRs #424 and #425 each added only their study directory with no index edit. This PR follows that same pattern. The root `README.md` was left untouched.

## Prose Gate (apros)

- Staged study `README.md`: 0 failures, 0 warnings
- Staged PR body: 0 failures, 0 warnings (`--dupes --strict`)
- Live PR body read-back via `gh pr view 426 --json body`: 0 failures, 0 warnings (`--dupes --strict`)
- Footer `> Automated posting by agentic team with human oversight.` appears exactly once
- Zero em dashes, zero internal IDs, zero home paths, zero vendor or CLI names in PR title and body

## CI + CodeQL (final head `2dd2d5e`)

| Check | Result | Duration |
|---|---|---|
| Analyze (actions) | pass | 43s |
| Analyze (python) | pass | 1m4s |
| CodeQL | pass | 1s |

All checks GREEN. No failures at any point; the only rework was the gitignore log fix before the final green run.

## Cleanup

- `/tmp/math0_pr99_mod4_lift` removed
- `/tmp/math0_pr99_fix` removed
- `/tmp/pr99_body.md` removed
- `/tmp/pr99_live_body.md` removed
- Compile test binaries removed
