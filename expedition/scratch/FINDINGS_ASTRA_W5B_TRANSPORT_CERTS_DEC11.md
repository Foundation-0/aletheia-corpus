# Exact discrete transport certificates

- Local repository `[REDACTED_SECRET:unix_home_path]/Projects/astra-w5b-transport-certs` on clean `main`, intended for `Foundation-0/transport-certs`.
- Commit `506faa261d994afb664652ab08f1e990d7a0d205`. MIT licence.
- `SHA256SUMS` SHA-256 `2e92c241f0e2e85a5d422b9bd599630ab8f207e574e81f19a42f8b24963b102b`. All 39 entries verified.
- 18 witnesses agree in Python and standalone C11. Every LP has zero primal–dual gap and no negative support cycle.
- Signed 3×4 Kantorovich optimum 5893/37800. Quantile and LP values agree at W₁ = 67/72 and W₂² = 431/432.
- Square-root cost gives 7/2 in order versus 5/2 optimal. Bad two- and three-cycles save 4 and 1. All swaps worsen the latter.
- Planar Brenier cost 19/15, map (0,0,1,1,2), minimum Fenchel slack off the map 1/2, no proper transverse crossing.
- Birkhoff orders 3–8 returned 5, 10, 17, 26, 37, 50 terms, meeting the size bound. No minimality claim.
- Halves to thirds admit no Monge map and cost 1/6 fractionally. Separate feasible case gives 3/2 versus 1/2, gap 1.
- Uniform Sinkhorn orders 2 and 3 use ratios 1/3 and 1/4. Linear excesses are 1/4 and 1/2.
- Product-KL self-costs are log(3/2)/log(3) and 3/4. Both self-divergences vanish exactly.
- Each of Python, C `-O3` and C ASan/UBSan killed 177/177 indexed source mutants and rejected 295/295 distinct corrupted files.
- 14 tests passed, zero skipped. All 28 extra valid controls passed in each verifier. No sanitizer diagnostics.
- Three isolated byte-identical reports, also matched with `-I -O -B -W error`. SHA-256 `3400f5f251610e1ccd3f7a537b38dba1e3fa1572034d5826a9d9f12ca9fe1777`.
- Median of three 1,800-document batches including reads gave C 36,828 documents/s and Python 1,297 documents/s (about 28×).
- Largest process peak RSS across replay and builds was 102,316 KiB. Checked C arithmetic rejects out-of-range intermediates.
- CPU only, one thread, WEIGHTS=0. No network, push, PR or Lean build.
- N0 for the mathematics. N1 priority unclaimed for the implementation and tests. No external prior-art search.
