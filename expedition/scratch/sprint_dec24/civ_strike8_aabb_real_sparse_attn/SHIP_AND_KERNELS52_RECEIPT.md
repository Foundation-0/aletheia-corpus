# SHIP AND KERNELS52 RECEIPT

## Task 1: Sealed study PR (Moissanite-Labs/kernels)
- PR: https://github.com/Moissanite-Labs/kernels/pull/62 (base `main`, head `feat/certified-sparse-attn-hqk`)
- Commit: `f5956cb55833d57fa384db4a7dc7dbdc307b417e` (single commit, 60 files, no trailers)
- Payload: 9.8 MB total (heads.csv 4.5 MB + explorer.html 1.3 MB); zero `.pt`, zero `__pycache__`
- `sha256sum -c SHA256SUMS`: 100% pass in source deliverable and in-repo copy
- MD hygiene: 0 `/home/` paths, 0 internal IDs, 0 em-dashes in all 3 `.md` files
- `py_compile` on all `.py`: 0 errors; apros gate on both FINDINGS `.md`: 0 failures
- CI: `gh pr checks` reports no checks configured on this repo
- PR body apros gate (`--dupes --strict`): local 0/0, live fetched body 0/0

## Task 2: kernels#52 cross-silicon reply
- Comment: https://github.com/Moissanite-Labs/kernels/issues/52#issuecomment-8111912113
- Footer rule: `ahrazzle` already posted the footer earlier in thread; footer NOT duplicated
- Covers quant#225 acknowledgment, M1 Max VERIFIED audit thanks, PR #62 receipts
  (298,939 tokens x 3 models; 0.52% -> 32.23% rotated 4-bit jump, 4.78B FP64 checks,
  0 violations; b* = -2.52 GQA obstruction), HF flagship link, 3 M1 Max directives
- apros gate (`--dupes --strict`): local 0/0, live fetched comment 0/0

## Cleanup
- `/tmp/ship_kernels_hqk` and all `/tmp/kernels*` artifacts removed
