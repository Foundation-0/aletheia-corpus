# MATH0 Deletion Covering PR Receipt

## PR

- URL: https://github.com/Foundation-0/math0/pull/497
- Repo: Foundation-0/math0
- Branch: feat/binary-deletion-covering-m8
- Commit SHA: ac249e6b4b8200fe61f9ff34dc0d11e69016c637
- Study path: studies/binary-deletion-covering/

## Results shipped

- Exact M(2..7) = 2, 2, 6, 10, 16, 24
- M(8) bracket: 35 <= M(8) <= 44 (witness period 44, ratio 11/8)
- 9 files committed (README.md, SHA256SUMS, verify_deletion_covering.py, 2x C source, 4x Lean source)

## Python verifier (3x R4 parity)

- Modes: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`
- All RC=0, 0-byte stderr on all three
- Byte-identical stdout SHA-256: d5ba018dae8de8a961b48aecb24f91abb2b322e116eb9e1f3090c3cf9f7b8c89
- 4633 checks, RESULT PASS
- Confirmed identical in both original working directory and fresh clone

## Lean 4.37.1 (pure Init)

- `#print axioms`: only propext, Classical.choice, Quot.sound (zero sorryAx, zero Lean.ofReduceBool)
- Original lean_clean: leanchecker --fresh RC=0, 108s elapsed
- Fresh clone: lake build RC=0 (12s, zero warnings), leanchecker --fresh RC=0 (83s elapsed)
- All Lean runs under `flock "$HOME/.cache/aletheia-pools/lean.lock"` with host guard (MemAvailable >= 10 GiB, GPU < 200 MiB)

## SHA256SUMS

- 8 entries covering all distributed files (excludes SHA256SUMS itself)
- Fresh-clone `sha256sum -c SHA256SUMS`: 8/8 OK

## apros gate (--dupes --strict)

- README.md: 0 failure(s), 0 warning(s)
- PR body (staged): 0 failure(s), 0 warning(s)
- Live PR body (re-fetched via `gh pr view 497 --json body`): 0 failure(s), 0 warning(s)

## Staging cleanup

- Removed: ~/.cache/pr_stage/math0_deletion_covering
- Removed: ~/.cache/pr_stage/math0_deletion_covering_verify
- Removed: ~/.cache/pr_stage/math0_binary_deletion_covering (stale)
- Verified: no math0* dirs remain under ~/.cache/pr_stage/
