# PAL, historical corrections and CPU benchmarks · 12 December 2026

- [Bayt #31](https://github.com/Foundation-0/bayt-al-hikma/pull/31) is open, one commit `8011484651e417a2529742ae0296744cb5cbdcda` from main `fe53f834801a31975d594799f936d6f78cf35574`. All six checks passed.
- The original reader accepted 9,886/11,299 fragments and rejected 1,413. Exactly 708 U+2028 separators split 705 records. Physical LF gave 85/85 catalog + 10,506/10,506 folios = **10,591/10,591 valid**, zero errors. Data stayed read-only.
- Hist0ria’s three open, unreviewed branches shared the initial commit. Merged in the order below.
- [#1](https://github.com/Foundation-0/hist0ria/pull/1) `e15f72f2d7382a19b29959e715e54d81b7c0fc7e` → [34debebe017ef2f2daba6e5568fa8cf001349ea9](https://github.com/Foundation-0/hist0ria/commit/34debebe017ef2f2daba6e5568fa8cf001349ea9)
- [#3](https://github.com/Foundation-0/hist0ria/pull/3) `8cf981e0e0c3093fea4365cfd04b7ea88206b8fc` → [46236489f8c41fcd55cfff4b3ae48f6aad1b6224](https://github.com/Foundation-0/hist0ria/commit/46236489f8c41fcd55cfff4b3ae48f6aad1b6224)
- [#4](https://github.com/Foundation-0/hist0ria/pull/4) `57620dcd26a563d9349cea07aca751f1dca68a2a` → [4fc6909ccc11a4b150edf1ff651cc2b75d1039e1](https://github.com/Foundation-0/hist0ria/commit/4fc6909ccc11a4b150edf1ff651cc2b75d1039e1)
- [Main corrections and CI](https://github.com/Foundation-0/hist0ria/commit/7dd59e9af7887196326c1851cc3fb31957a08e53) `7dd59e9af7887196326c1851cc3fb31957a08e53` landed directly. [All three modes passed](https://github.com/Foundation-0/hist0ria/actions/runs/49008652908).
- All four certificates replayed byte-for-byte before and after. Payload SHA-256 prefixes were `dab4cd2247b2`, `f34fc4b878e3`, `6d61c67e7868` and `a321df63ae47` in merge order.
- Jing Fang, printed commentary p. 108, image 113, already proposes 20→109103 and 30→121089. At 44 it gives 106187 against two 106188s. Cost 13 ties four paths, with 44→106186/106187 and edits at 49 or 50. F6 remains withdrawn.
- Āryabhaṭa’s cumulative rounding minimum is 11 misses at D = 1166/5, entries 5–15. The half-unit scan gave 14. Hayashi (1997), §5, rounds differences and lowers K₆ by one for 24/24. Authorship remains unresolved.

[Hist0ria #5](https://github.com/Foundation-0/hist0ria/pull/5) is open at `efe62ab7e732b85c017c420bf6857d5a39345915`. [All three CI checks passed](https://github.com/Foundation-0/hist0ria/actions/runs/49009622837). [Methods and tables](https://github.com/Foundation-0/hist0ria/blob/efe62ab7e732b85c017c420bf6857d5a39345915/benchmarks/README.md).

- **1 WIN against grids.** For 4,608 probes per law at 4/16/32 KiB, all 9 passed. Smallest max-error gain was 2,181.816253× (pressure, 32 KiB, 1.90046430636e−11 → 8.71046910425e−15). Direct formulas won overall. Control minor 81/256, Pappus forces 1 where the answer is 3.
- **2 OBSTRUCTION.** 8,192/8,192 exact signed GEMM outputs. Minimum 8/17 byte lanes at 64/128 bits. End-to-end throughput 0.022371–0.254270× binary, below 4×. At 128 bits CRT/multiply fell from 1.75845 at K=6 to 0.90946 at K=24. Encoding dominated K=384.
- **3a OBSTRUCTION for atan.** Corrected K=3 gives 161/205, π/4 error 3.23097389117e−5 vs 0.041386619386 raw K=6. Eight-operation grid maxima were 0.00352083873805 vs Padé 0.00108443790725 and Chebyshev 0.00009186739801. The extension’s continuous peak is 0.00352095057003.
- **3b WIN near the fold.** 128 rays, ±5% index and slope, 121 settings. MSE 2.0894046679e−5 → 8.1181968712e−6 (−61.145885%). Worst −72.719202%, independent jitter −46.987216%, 109/121 clear 15%. Full-field mean worsened 78.923639%.
- One i9-11900H CPU, Python 3.14.8, GCC 16.2.1. All 17 tests and benchmarks took 17.227 s total across `-I -B`, `-I -O -B`, `-I -B -W error`. Both `aletheia audit-check --safety-scan .` runs passed with zero leaks and caches.
