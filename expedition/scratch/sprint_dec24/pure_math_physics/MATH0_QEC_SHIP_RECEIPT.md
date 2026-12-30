# MATH0 QEC Ship Receipt

**PR:** https://github.com/Foundation-0/math0/pull/508
**Branch:** `feat/quantum-error-detection-bounds` (from `origin/main`)
**Commit:** `e9d46a85fca8ba3bbf878aa4de4d7def317d9e0c`
**Study dir:** `studies/quantum-error-detection-bounds/` — 34 files, 207,308 bytes (276K on disk)

## Audit fixes applied (verdict PASS_WITH_FIXES, all three)

- **B1** — all seven transcripts regenerated from the final patched files (`verification.txt`, `independent_recheck.txt`, `mutation_audit.txt`, `boundary_audit.txt`, `comparisons.txt`, `balance.txt`, `parity.txt`); portfolio digest in `verification.txt` matches the sealed certificates (no stale log).
- **B2** — JSON-intake hardening in `verify_quantum_codes.py`: malformed UTF-8, BOM, trailing garbage, empty input, deep nesting and huge integers are re-raised as the checker's own `Invalid`. Boundary suite: 62 tests, 0 unexpected, 0 uncontrolled rejections.
- **B3** — honest priority accounting everywhere (README, REPORT, PRIOR_ART, PR body): final tally **3 N2 / 0 N1 / 11 N0** (not 9 N2). Prior art cited: Xiang aiXiv 2612.03867 v2 Table 2; Physics Commons issue 4203 (general 108 at n=9, N0); Z. Nie v2.0 (108, 444, 1815, 7379, 29879, 120669 at n=9..19, N0); Physics Commons issue 12435 (pure/low-bias only). Provisional N2: n=21 K<=490,511 (-260), n=23 K<=1,973,833 (-885), n=25 K<=7,934,974 (-3,057) vs Xiang.

## Verification results (staging and fresh clone)

- Certificates: **14/14 PASS, 212 PSD blocks**, portfolio_sha256 `64223806cd629bc147486d1e95a753b708e0f2fa158a0b56958ea0bf2a2eda7d`.
- Independent zero-shared-code recheck: **14/14**, all 212 blocks match.
- Mutation suite: **3645/3645 killed, 0 survivors (100%)**.
- Boundary tests: **62/62, 0 uncontrolled exceptions**.
- Stress test (full run): **2,640 checks, 0 failures** (negative control correctly rejected); `--quick` sanity: 1,968 checks, 0 failures.
- AST purity: `verify_quantum_codes.py` and `independent_quantum_codes_recheck.py` have 0 float literals, 0 true-division operators, 0 bare asserts, stdlib-only imports; 0 bare asserts across all 9 `.py` files.
- 3x R4 (`-I -B`, `-I -O -B`, `-I -B -W error`): byte-identical stdout, 0 stderr, all six logged scripts. stdout SHA-256 (identical across modes, staging and fresh clone):
  - verify_quantum_codes.py `891d27c400678666476840af77a71f032be85c4b70af94c51f0f1bd13334bdb0`
  - independent_quantum_codes_recheck.py `a15bb087e657b2eae0ee8362d9df7324e0c712d5c0a9bac4e5160d4b95b2fff8`
  - mutate_quantum_codes.py `d39c771830eb68e210b20174993440ae10058e1c60f504cb436ad9dddcd1629f`
  - check_boundaries.py `6b74f242827899636b2b40b8d4d46b31cb4148485c20ac53d8fa1e4fed63e4cf`
  - audit_comparisons.py `1244cc2cd78ca52dc1243e0afe7cde45c9975dbe45182b712464cb4518bb72a5`
  - crosscheck_balance.py `13c757cf55fa449c7aa08db8aeb65eab210af88ae05f0c65257567e60653c56f`

## Gates

- apros gate (`verify_apros_gate.py --dupes --strict`): **0 failures, 0 warnings** on README.md, REPORT.md, PRIOR_ART.md, the staged PR body, and the re-fetched live PR body.
- Zero-leak scan across all 34 staged files + PR body: **0 hits** (no host paths, no username, no internal IDs, no em/en dashes, no @-mentions in .md, no `__pycache__`; `WEIGHTS=0` present). Note: the `CS-` pattern was applied in its internal-ID form (CS- followed by a digit) so the required public `physics-commons` citation URLs are not false positives.
- Schema renamed `ASTRA37-v1` -> `QEC-v1` across checker, generator, mutant suite and all 14 regenerated certificates; all hardcoded snapshot paths replaced with `Path(__file__).resolve().parent`.
- PR body ends with the exact line `Posted via an automated research workflow on behalf of ahrazzle.`

## Seal, push, fresh clone, cleanup

- `SHA256SUMS` sealed (LC_ALL=C sorted, relative paths, excluding itself): **33/33 OK** in staging and in the fresh clone.
- Fresh clone (`--depth 1 --branch feat/quantum-error-detection-bounds`): seal 33/33 OK; 3x R4 on verify, independent recheck, mutate and boundaries all byte-identical to the digests above, rc=0, stderr=0.
- Both staging directories (`~/.cache/pr_stage/math0_qec`, `~/.cache/pr_stage/math0_qec_verify`) **deleted** after verification.
- Commit message carries no internal IDs (the default agent co-author suffix was omitted to satisfy the zero-leak requirement).
