# NANO_REVIEW_MATH0_367_RECEIPT

- **PR**: Foundation-0/math0#367
- **Comment URL**: https://github.com/Foundation-0/math0/pull/367#issuecomment-8117622732
- **Date**: 2024-12 (sprint_dec24)

## x86_64 test results

| Check | Result |
|---|---|
| `sha256sum -c SHA256SUMS` | 36/36 OK |
| `./python/verify_all.sh` (3-mode parity) | PASS, stdout hash matches PR claim |
| `lake build` (Lean v4.36.0) | 24 jobs, 0 warnings |
| Axiom receipt diff | Exact match |
| `CheckSignatures.lean` | exit 0 |
| Fault suite numbers | 77/77/41/23896/336535/1.000000000000 all match |
| PR body SHA256 hashes | 7/7 match |
| `/home/` path scan | 0 hits |
| Banned Lean tokens | 0 outside CheckSignatures.lean |
| `leanchecker --fresh` | TIMEOUT at 60s (scope limit, noted in comment) |

## Bugs/caveats found

None. All claims verified. One scope limit: `leanchecker --fresh` timed out at 60s.

## apros gate results

- Pre-post: `0 failures, 1 warning` (paragraph length), exit 0
- Live read-back: `0 failures, 1 warning` (paragraph length), exit 0
- Content match: yes (trailing newline only)
