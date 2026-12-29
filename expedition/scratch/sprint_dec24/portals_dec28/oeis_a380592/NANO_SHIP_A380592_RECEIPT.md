# NANO SHIP RECEIPT: OEIS A380592 double round-robin

- PR: https://github.com/Foundation-0/math0/pull/443 (#443), base `main`
- Branch: `feat/oeis-a380592-double-round-robin`
- Final commit: `4b43ff45159590327a6f2fafcdba0ad10f6e5f2c`
- Author/committer: shahid arifuddin <shahid@askaconsult.com>, zero Co-Authored-By
- Commit message: "Add OEIS A380592 double round-robin study: a(9)-a(12) and prime congruence"

## Package

- Path in repo: `studies/oeis-a380592-double-round-robin/` (26 files committed)
- Staged `SHA256SUMS` verify: 25/25 OK (recomputed after Gate-7 caveat polish, LC_ALL=C sort, self excluded)
- `git archive HEAD:studies/oeis-a380592-double-round-robin` extracted verify: 25/25 OK (scratch subdir removed after)

## CI / CodeQL (PR #443)

- CodeQL `Analyze (python)`: pass (1m0s)
- CodeQL `Analyze (actions)`: pass (40s)
- CodeQL summary check: pass
- No other workflows matched the changed paths (all others are path-scoped to other studies)

## apros gate (`verify_apros_gate.py --dupes --strict`)

- `README.md`: PASS, 0 failures, 0 warnings
- `RESULTS.md`: PASS, 0 failures, 0 warnings
- `BOUND.md`: PASS, 0 failures, 0 warnings
- PR body draft: PASS, 0 failures, 0 warnings (after splitting one 427-char paragraph)
- Live PR body read back via `gh pr view --json body`: PASS, 0 failures, 0 warnings

## Pre-commit hygiene

- Zero `.lake/`, `__pycache__/`, `.pyc`, `.o`, executables; zero CRLF
- Zero host paths (`/home/`, `/Users/`), zero secret patterns, zero internal IDs
  (LPI-, SOP-, AUDIT-, Track S, EXP-Q, KG-, CS-, OPUS, ASTRA, CLAUDE, CODEX)

## Caveats disclosed

- Caveat 1: a(9)/a(10) provenance stated explicitly in README.md, RESULTS.md and PR body
  (independently announced on X / OEIS A380592 discussion; verified here by two C++
  algorithms and 5-prime CRT). a(11)/a(12) newly computed here; a(12) scope stated as
  deterministic multi-limb GMP C++ + 60 modular rotation checks + prime congruence and
  no-draw checks, not full multi-prime CRT.
- Caveat 2: `src/Blocks.lean` disclosed as standalone Init-only Lean 4.37.1 file verified
  by direct `lean` invocation (0 warnings, 0 sorryAx, 0 Classical.choice), not a Lake
  package with leanchecker oleans yet (README.md and PR body).

## Cleanup

- `ship_work/`, `ship_a380592_pr_body.md`, `ship_a380592_pr_body_live.md` removed
- Source `deliverable/` re-verified untouched: `sha256sum -c SHA256SUMS` 25/25 OK
