# Shipping Receipt — Laver Inverse Limit SOA Study

## PR

- PR: #427, https://github.com/Foundation-0/math0/pull/427
- Title: Add Laver inverse limit study defining second-order arithmetic in Lean
- Base: `main` <- `study/laver-inverse-limit-second-order-arithmetic`
- Path: `studies/laver-inverse-limit-second-order-arithmetic/`
- Note: the planned number #101 was not available; the repo assigned #427 (next after sibling PRs #424, #425, #426).

## Commit

- SHA: dff0259356e7e5a74b3b78ac0c7c7fda8c0d2b2b
- Author: shahid arifuddin <shahid@askaconsult.com>
- 23 files changed, 3112 insertions, zero `Co-Authored-By` trailers.

## PR-copy polish applied (in /tmp clone only, deliverable untouched)

1. Study-local `.gitignore` added: `lean/.lake/`, `__pycache__/`.
2. `README.md` Reproduce section: added sentence that `reproduce.sh` needs `leanchecker` on `PATH`.
3. `Concrete.lean`: doc comments on `stored_row_one_four` / `stored_row_one_five` now state `stored` is illustrative, not proved equal to `laverMul`, and supports no headline theorem.
4. `lean/lean-toolchain` kept at `leanprover/lean4:v4.37.1`.

## Verification results (in /tmp clone before commit)

- `lake build --wfail`: Build completed successfully (23 jobs), exit 0.
- `lake env leanchecker --fresh -v LaverInverseLimit`: exit 0.
- `lean/.lake/` deleted cleanly after the build.
- `py/verify_laver.py` under `-I -B`, `-I -O -B`, `-I -B -W error`: all exit 0, byte-identical stdout, zero stderr, zero bare asserts.
- `SHA256SUMS` regenerated: 22 entries (all study files except itself, including `.gitignore`), `sha256sum -c` 22/22 OK.
- apros gate `verify_apros_gate.py --dupes --strict`: `README.md` 0/0, `MATHEMATICS.md` 0/0, PR body draft 0/0.

## git archive purity

- `git archive HEAD studies/laver-inverse-limit-second-order-arithmetic`: 23 files, zero `.lake/`, zero `__pycache__/`, zero binaries (all text/JSON).
- `sha256sum -c SHA256SUMS` inside the extracted archive: 22/22 OK, exit 0.
- Root `README.md` not touched.

## CI / CodeQL (final `gh pr checks 427`)

```
Analyze (actions)   pass  35s  https://github.com/Foundation-0/math0/actions/runs/52207271512/job/161442582445
Analyze (python)    pass  59s  https://github.com/Foundation-0/math0/actions/runs/52207271512/job/161442582233
CodeQL              pass  2s   https://github.com/Foundation-0/math0/runs/161442799394
```

## Live read-back

- `gh pr view 427 --json body` fetched live; body matches the approved draft (GitHub appended one trailing newline).
- apros gate on live body `--dupes --strict`: 0 failures, 0 warnings, exit 0.
- Footer `> Automated posting by agentic team with human oversight.` present exactly once.

## Cleanup

- `/tmp/math0_pr101_laver`, `/tmp/pr101_body.md`, `/tmp/live_body.md`, `/tmp/archive_check`, and temp stdout/stderr files all removed; confirmed absent.
- No file under `opus56_v27_laver_inverse_limit_soa/` was modified except this receipt.
