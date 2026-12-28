# NANO SHIP LOCAL9 RECEIPT

## shipment: constant-weight code records w7 -> Foundation-0/math0

- **PR**: #391 https://github.com/Foundation-0/math0/pull/391
- **Branch**: `study/constant-weight-code-records-w7` (from `main`)
- **Commit**: `049763a` "Add seven certified constant-weight code lower bounds A(37..43, 8, 7) with zero-axiom Lean proofs"
- **Path**: `studies/constant-weight-code-records-w7/`
- **Files**: 33 (32 checksummed + SHA256SUMS)

## verification chain

| step | result |
|---|---|
| source `sha256sum -c` | 32/32 OK |
| source junk scan (.lake, __pycache__, .pyc, .o, .html) | clean |
| source host-path scan (/home/, /Users/, C:\\) | clean |
| source internal-ID scan | clean |
| destination `sha256sum -c` after `cp -a` | 32/32 OK |
| `git archive HEAD:...` extraction `sha256sum -c` | 32/32 OK |
| apros gate on staged PR body (--dupes --strict) | 0 failures, 0 warnings, exit 0 |
| apros gate on live PR body (--dupes --strict) | 0 failures, 0 warnings, exit 0 |
| source `sha256sum -c` after shipment | 32/32 OK (untouched) |

## CI checks (all pass)

- Analyze (actions): pass, 32s
- Analyze (python): pass, 1m17s
- CodeQL: pass, 1s

## cleanup

- `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/pr50_math0_brouwer7/` removed
- `/tmp/pr50_brouwer7_body.md` removed
- `/tmp/pr50_brouwer7_live.md` removed
- `/tmp/git_archive_check/` removed

## content shipped

Seven lower-bound improvements on Brouwer's live table (d=8, w=7, checked 27 Dec 2026):
A(37,8,7)>=924, A(38,8,7)>=1099, A(39,8,7)>=1308, A(40,8,7)>=1561, A(41,8,7)>=1861, A(42,8,7)>=2181, A(43,8,7)>=2297.
Seven zero-axiom Init-only Lean 4.37.1 theorems (Records.A37_8_7..A43_8_7).
Dual-oracle Python verification over 9,847,111 pairs, three interpreter modes.
Quantization: beat scalar signs 28/28; beat entropy scalar 7/7 Gaussian, lost 7/7 Laplace.
