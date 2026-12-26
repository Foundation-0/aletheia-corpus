# PR Receipt — Effective abc consequences (Silverman, Hall, Pillai, Brocard)

- PR: https://github.com/Foundation-0/math0/pull/196
- Branch: `feat/effective-abc-silverman-hall-pillai-brocard` (pushed to origin)
- Commit: `2590e1597a7489f0bcb7bd87cfedc3366139df6b` on `origin/main` @ `094890e`
- Staged files (SHA-256):
  - `lean/WieferichCount.lean` — `25096c197cd59a98efbe403822ce0821e1c35b8e60ff4ed2d14d8710f49bc3fb`
  - `lean/HallPillai.lean` — `14d8c5ac00bc452ce09b9dcac3bc28ee6bd48f9f415c8bb6660b0c2dfb098420`
  - `lean/BrocardBound.lean` — `238bbc8fe73ef42d8373da5c083d5814143fcb909bf1fa95bf531de4ff55e65d`
  - `scripts/verify_wieferich_threshold.py` — `f25ff89b1cca3f441be7abcca5cd483b8de23b60a57ac6313aa24e8b4808b3e1`
  - `scripts/verify_brocard_bound.py` — `60650c45ed786bfd60dd5a48ead7158b600271828a88d423baa3e955c9d8865b`
  - `README.md` — `2c68d57460cc89c85acc5f3525efd852d815f6e81e9579c1566a6e0b7d01ad51`
- 3× R4 (in worktree, both scripts): `-I -B` exit 0, `-I -O -B` exit 0, `-I -B -W error` exit 0 — 6/6 PASS
- Leak scan (`rg -i` over internal IDs, paths, model names): 0 matches
- No `.olean` / `.lake` / `__pycache__` staged; `FermatCatalanBeal.lean` excluded (PR #190)
- Worktree `/tmp/wt_math0_effective_abc` removed after push
