## Summary

Add-only research study contributing a pure-Python stdlib, zero-float **Conway-canonical Lazy Incremental Brouwer–Zimmermann Relative-Rank Minimum-Distance Certifier** (`AUDIT-113`) under `studies/expedition-gfq-distance-audit113/`.

This complements open distance-checker PRs `#9` (exhaustive $q^k$ word enumeration) and `#10` (zero-coordinate subspace rank checks) by closing their high-rate/large-$q^k$ scalability gap while leaving all existing `tools/`, `tests/`, `codes/`, `results/`, and `.github/` files completely untouched (`sha256sum -c tools/SHA256SUMS` remains `2/2 OK`).

## Why Relative-Rank Zimmermann Complements `#9` and `#10`

Evaluated across the `15` best-known linear codes in `Foundation-0/math0#4` (`best/*.txt`):

- **PR `#9` (`8123f058`, default `1,000,000`-word cap):** certifies `14/15` codes and exceeds its default budget on `GF(5)[18,9,7]` (`5^9 = 1,953,125` words).
- **PR `#10` (`b1f32e53`, default `1,000,000`-subset cap):** strictly exceeds `1,000,000` subsets *before even reaching $|S|=n-d$* on **`5/15`** codes (`GF(3)[23,8,10]` `>1,698,159`, `GF(3)[24,9,9]` `>1,271,625`, `GF(4)[22,6,12]` `>2,449,867`, `GF(4)[23,7,11]` `>2,842,225`, `GF(4)[24,8,11]` `>4,540,385`).
- **`#9` + `#10` together:** only `9/15` codes sit inside both checkers' default `1M` limits (`6/15` overflow at least one).
- **`AUDIT-113` (this study):** certifies **all `15/15` codes exactly in `14,526` total enumerations** (zero floats, pure `int`/`Fraction`), strictly dominating naive disjoint Brouwer–Zimmermann (`11` strict wins, `4` ties, `0` losses vs. `24,721` enumerations; `1.7018×` aggregate reduction, up to `5.197×` on `GF(5)[17,6,9]`).

## What Is Added (`6` Add-Only Files Under `studies/expedition-gfq-distance-audit113/`)

- `gfq_distance_oracle.py` — Pure-$\mathbb{Z}/\mathbb{F}_q/\mathbb{Q}$ Conway-canonical fields $\mathbb{F}_2\dots\mathbb{F}_9$ (matching `codes/README.md:29-30`, including exact `36/81` mul-table contrast vs. non-Conway $x^2+1$ over $\mathbb{F}_9$), lazy incremental Zimmermann relative-rank exact distance certifier, MacWilliams identity verifier in $\mathbb{Q}$ (ternary Golay `[11,6,5]` vs. dual `[11,5,6]`), independent exact Krawtchouk verifier for all `4/4` `GF(7)` Delsarte upper-bound certificates on `main`, $\mathbb{F}_{2^5}$ binary Goppa primal-shortening witness (`[24,9,7] -> [21,6,7]`), and canonical matrix parser.
- `gfq_distance_audit.py` — Offline `--standalone`, on-disk `--live --intake-dir`, and fail-closed `--check` CLI.
- `test_gfq_distance_r5.py` — Assertion-free (`-O`-safe) `9`-test adversarial & negative-control suite (`157/157` `100.0%` `aletheia v2.0.0 mutate` + `84/84` `100.0%` AST `BoolOp` kill rate).
- `gfq_distance_certificate.json` — Frozen canonical JSON certificate (`payload_sha256: dbc1c5145ef7e15ff12c4805920d14231ce18c58140ab3a4499e6c2067e1a767`, `certificate_sha256: a66fbb0f5d2ed872910768473aaffda586a2a64fc9485c3cdb0571cc6403922a`).
- `GFQ_DISTANCE_AUDIT_REPORT.md` — Full three-pillar audit report.
- `README.md` — Concise quickstart, replay commands, and scalability table vs. `#9`/`#10`.

## Verification Receipts

- **4-Mode Isolated `-I` Standalone Parity** (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONHASHSEED=42 -I -B`): bit-identical SHA-256 `ce12182025e55b0ffee723bf478c82b4f7b8ece7d8296825d2c1ca454101e763`.
- **Fail-Closed `--check` (`3` `-I` modes):** `OK AUDIT-113 mode=live_portal_intake payload_sha256=dbc1c5145ef7e15ff12c4805920d14231ce18c58140ab3a4499e6c2067e1a767 certificate_sha256=a66fbb0f5d2ed872910768473aaffda586a2a64fc9485c3cdb0571cc6403922a`.
- **Adversarial Suite (`test_gfq_distance_r5.py`):** `9/9 OK` across `-I -B`, `-I -O -B`, and `-I -B -W error`.
- **Base Integrity:** `sha256sum -c tools/SHA256SUMS` `2/2 OK`; `0` modifications outside `studies/expedition-gfq-distance-audit113/`.
- **Honest Novelty Classification:** Classical prior art (`N0`: Conway polynomials, Brouwer–Zimmermann 1996 / Grassl 2006, MacWilliams 1963, Delsarte 1973, Goppa 1970) packaged as an independent zero-float stdlib Checker #2 bridge (`N1`).

## Replay Commands

```bash
python3 -I -B -W error studies/expedition-gfq-distance-audit113/gfq_distance_audit.py --standalone --json
python3 -I -B -W error studies/expedition-gfq-distance-audit113/gfq_distance_audit.py --check studies/expedition-gfq-distance-audit113/gfq_distance_certificate.json
python3 -I -O -B -W error studies/expedition-gfq-distance-audit113/test_gfq_distance_r5.py
```
