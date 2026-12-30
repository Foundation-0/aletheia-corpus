# MATH0 OPUS S02 PR Receipt

## PR
- URL: https://github.com/Foundation-0/math0/pull/493
- Title: Study: Laver A_3 tensor rank is 13 over every field
- Base: main
- Head: feat/laver-a3-tensor-rank-bounds

## Commits
- Original study commit: `1e4ba5cf3e438f04cac75b42644b9a9f9e390f9f`
- Build-files fix commit (HEAD): `0490b4e431cefb60508ecd8d169d5a3387891b74`

## Study Path
`studies/laver-a3-tensor-rank-bounds/`

## Files
- `LaverTensorRank.lean` (proof, imports only `Init`)
- `verify_laver_a3_tensor_rank.py` (exact zero-float verifier)
- `README.md`
- `SHA256SUMS`
- `lakefile.toml`, `lean-toolchain`, `lake-manifest.json`, `.gitignore` (added in fix commit)

## Verification Results (fresh clone at `0490b4e4`)

### SHA256SUMS
- RC=0 (all 7 files OK)

### 3x R4 Parity (Python verifier)
- `python3 -I -B`: RC=0
- `python3 -I -O -B`: RC=0
- `python3 -I -B -W error`: RC=0
- MD5 (all three identical): `70d99131f1de130f8460fd8b5b77af82`

### Lean Build
- `lake build`: RC=0 (Lean 4.37.1)
- `lake env leanchecker --fresh LaverTensorRank`: RC=0

### Axioms
- `#print axioms LaverRank.laver3_rank`: [propext, Classical.choice, Quot.sound] (standard only)

### Forbidden Keywords Scan
- `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`implemented_by`/`partial`: 0 matches

### Theorem Count
- 44 theorems/lemmas in `LaverTensorRank.lean`

### Apros Gate
- Study `README.md`: PASS (0 failures, 0 warnings)
- PR body (staged): PASS (0 failures, 0 warnings)
- PR body (live): PASS (0 failures, 0 warnings)
- Live body ends with: "Posted via an automated research workflow on behalf of ahrazzle."

## Notes
- The original commit `1e4ba5cf` was missing `lakefile.toml` and `lean-toolchain`,
  causing `lake build` to fail. Fixed in `0490b4e4` by adding the Lake build
  configuration files, updating `README.md` and `SHA256SUMS`.
- PR body was updated to reference the new build files and to use the required
  ending line.
