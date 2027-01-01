# Ship receipt: math0 comparator frontier PR

PR: https://github.com/Foundation-0/math0/pull/595
Commit: 8f25384a90d1fd2959ddccad4e48e698a677cbaa
Branch: studies/comparator-frontier-dimension10-permanent-gaussian

## stdout SHA-256 (byte-identical across 3 modes each)
- verify_comparator_frontier.py: 614ef3f945c97e1853bf8a1ac369292736ea7ae7c1253ee9b79dd46f0d6feb5b (538 B)
- verify_comparator_independent.py: 037db41d02fa96ed98d0c751e88eb2e35551b96ce777b5a89e2f272c8b7ef86a (685 B)

## Verified counts
- DimensionTenPair: Choi rank 80, 48,620 product lines at 18 tests, 0 at 19
- FourRowPermanent: exponent 79/40, TV <= 1/2000, gap >= 3D/2000
- AtomicGaussian: 19 eigenvalues inside 7/10, root in (905528145901,905528145902)/10^12
- 425 verbatim Lean lines, 504 challenge pairs, 686 theorem names
- All 6 runs: RC=0, 0 B stderr, PYCACHE=0
- Apros gate: README 0/0, PR body (live) 0/0, all staged .md RC=0
