# SHIP RECEIPT: math0 curve389 all40

**PR:** https://github.com/Foundation-0/math0/pull/590
**Commit:** `5545ceec8737f714882df35689a70234f4fd4806`
**Branch:** `studies/arithmetic-tensor-curve-operator-index-and-shadows`
**Folder:** `studies/arithmetic-tensor-curve-operator-index-and-shadows/`

## Deliverables (4 files)
- `ARITHMETIC_TENSOR_CURVE_OPERATOR_INDEX.md` (40 manuscripts: 29 numbered + 10 lettered + Guide)
- `verify_arithmetic_tensor_curve_shadows.py` (80 exact checks, 8 parts)
- `README.md`
- `SHA256SUMS.txt` (sha256sum -c PASS)

## Verification
- 3-mode parity: `python3 -I -B`, `-I -O -B`, `-I -B -W error` all RC=0, byte-identical stdout (6429 B), 0 B stderr, PYCACHE=0
- stdout SHA-256: `6d98eff11b12c71bfa8e9b623b288afa60d6ab8cb30c760d29ceb361bb98e4c3`
- Checks: 80 PASS, 0 FAIL across parts I, II, IV, V, VII.A, XII/XIII, XVIII, XX
- apros gate (`--dupes --strict`): README 0/0, index 0 failures (43 A8 paragraph-length warnings, always-warning class), live PR body 0/0
- Scrub: 0 em/en dashes, 0 spaced double hyphens, 0 internal IDs, 0 host paths, 0 model/vendor names (retained `openai/math` as upstream provenance only)
