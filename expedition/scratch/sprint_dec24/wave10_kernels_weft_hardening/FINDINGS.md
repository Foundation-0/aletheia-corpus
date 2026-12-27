# Wave 10 Hardening Findings

## kernels#56 (feat/wd-csd-v6)
- Commit: `a6c287fe84bcfaf5cb27c423c6a415dd99713503`
- D5: dtype/contiguity/device/aliasing guards on all 15 workspace tensors
- D6: 5 asymmetric cases killing 6 core-math mutants + 9 negative controls
- Premature log moved to `__main__` after all checks pass
- 3x R4 stdout SHA-256: `e13a81fbd7e3830154440b4f52d7c7cb141a559dad77493c6a50bdc40fe454e3` (all 3 modes identical)
- SHA256SUMS SHA-256: `6364fcffacf3a90d6ffa0584f9bcb351bd6cfab3e086dd13bdfe6a69a32be76f` (8/8 OK)
- Bare asserts: 0
- Comment: https://github.com/Moissanite-Labs/kernels/pull/56#issuecomment-8109720454 (apros 0/0 pre-post + live)

## weft-loom#57 (feat/exact-q-zonotope-verifier)
- Commit: `f4326e44a25a745d7158d234627dbdf6ffc1f6e0`
- F8: ctx field + monotonic allocators, fail-closed on context mismatch
- Constructor: type-check before int(), bool/string rejection
- condense(x)-x and (x-x)+x now succeed with sound bounds
- Digest: per-layer step_scale/stream_iv/diff_bound in payload
- check.sh pins stdout SHA-256 and payload SHA-256
- Guard mutants: 12+ new regression tests
- 3x R4 stdout SHA-256: `6639df1e6761118c1d2d2f4d1ea3898428507674352019d9bef3c220ff68b89d` (all 3 modes identical)
- Payload SHA-256: `4d61affacc2743b9ed5a5b9afd878578c4e9de894f5314523dc3e3b461d6d743`
- SHA256SUMS SHA-256: `3f667e7593dd5da53b2d91c2a7eef7caefc7ba5bf2bb0e0cf72c3923adc5b5c7` (3/3 OK)
- Bare asserts: 0
- Comment: https://github.com/Moissanite-Labs/weft-loom/pull/57#issuecomment-8109721163 (apros 0/0 pre-post + live)
