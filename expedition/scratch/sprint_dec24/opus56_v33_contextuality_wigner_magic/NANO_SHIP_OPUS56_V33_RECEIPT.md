# Ship receipt: contextuality / Wigner / magic-thresholds study

- PR: #61, https://github.com/[REDACTED_SECRET:private_org_ref]/pull/61 (OPEN, ready, not draft; matches #60 state)
- Repo: [REDACTED_SECRET:private_org_ref], base `main`
- Branch: `studies/contextuality-wigner-magic-thresholds` (fresh, off latest `origin/main`, temp workdir removed after push)
- Commit: `c2d1166d71ee1b0b8f35b09ffd125bef7d61843f`
- Author & committer: shahid arifuddin <shahid@askaconsult.com>, zero `Co-Authored-By` trailers
- Target path: `studies/contextuality-wigner-magic-thresholds/` (28 tracked files: 27 hashed + `SHA256SUMS`, `.gitignore` is one of the 27)

## Verification in staged repo (before commit)

- R1 `.lake/` absence: 0 `.lake` dirs anywhere in the target; source `deliverable/.lake` also confirmed absent
- `sha256sum -c --status SHA256SUMS`: exit 0, 27/27 files, re-checked after Python runs, still exit 0
- `git check-ignore`: none of the 28 files ignored; `git ls-files` lists all 28, no `-f` needed
- Hygiene: 0 `.pyc`/`__pycache__`, 0 ELF binaries, 0 weight files, 0 `/home/` paths, 0 internal IDs, 0 agent/vendor names, 0 em dashes, 0 `sorry`/`admit`/`axiom`/`native_decide`/`noncomputable` in `.lean`
- `verify_apros_gate.py --dupes --strict`: `README.md` PASS 0/0, `FINDINGS.md` PASS 0/0
- `verify_independent.py` all three modes (`-I -B`, `-I -O -B`, `-I -B -W error`): exit 0, byte-identical receipts (`81b3ff94d9b0613c…`), 0 `__pycache__` created, no tracked file dirtied

## PR body and live read-back

- Local body gate `--dupes --strict`: PASS 0 failure(s), 0 warning(s)
- Live read-back (`gh pr view 61 --json body` to `/tmp/pr_def_live.md`): gate PASS 0/0; body identical to local except one trailing newline; `Automated posting` footer appears exactly once

## CI and CodeQL

- `gh pr checks 61`: `verify` (hunt-verify workflow, run 52221081516) PASS in 7s
- CodeQL: no CodeQL workflow or config exists in the repo (verified via workflow list and `.github/` on `main`); nothing to wait on
- Other listed workflows have no file on `main` and do not trigger on `pull_request`

## Cleanup

- Temp workdir `/tmp/tmp.eQAkVzOUNY` removed; source `deliverable/` untouched (read-only copy)

Final status: SHIPPED_CI_GREEN
