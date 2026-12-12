# MTP verification receipt · 2026-12-11
[Moissanite-Labs/multi-token-prediction-mtp-draft-certs](https://github.com/Moissanite-Labs/multi-token-prediction-mtp-draft-certs) is public under Apache-2.0.
Remote main and local HEAD both equal `2de754f0d2222528a38b5db0c3fd023bd25138fc`.
- Fresh anonymous clone in `/tmp` passed `make check` in 14.398 s with OMP_NUM_THREADS=1 and peak child RSS 147,384 KiB. The clean clone was removed.
- All seven scripts passed `python3 -I -B`, `python3 -I -O -B` and `python3 -I -B -W error` with zero warnings.
- SHA256SUMS and regeneration passed for 2,327 JSONL rows (781 prefix, 637 depth, 784 rejection, 125 Markov).
- Exact expectation residual and corrected output TV were both zero. Acceptance equaled 1 − TV throughout.
- Direct target fallback distorted 648 unequal pairs and preserved 108. Greedy proposal argmax shifted 756 pairs.
- Markov bias was positive in 30 cases, negative in 30 and zero in 65. Equal-marginal witnesses gave ±1/8.
- A binary32 gap of 10⁻⁸ vanished, producing 0/0 = NaN. Separate normalization gave −2⁻²⁴ and overlap summation gave rejection mass −2⁻²³.
- At c=1/10, α=4/5 peaked at k=6 with 61741/25000 = 2.46964×. The seventh draft lost 46561/2125000.
- At c=1/10, α=9/10 peaked at k=10 with 68618940391/20000000000 = 3.43094701955×.
- Training passed 15 cases and 1,277 gradient components with exact difference zero and k-fold lower peak logit storage.
- Strict C11 scalar, AVX2 and AVX-512F agreed bitwise over 4,099 cases × 21 fields. All 86,079 Fraction comparisons matched.
- ASan + UBSan passed. The optimized and sanitized dumps were byte-identical.
- All injected faults were caught (29,632 certificate entries, 60 training faults, 8 source mutations, 3 file corruptions and 8,131 native faults).
- Median kernel time per case was 12.921 ns scalar, 5.289 ns AVX2 (2.443×) and 3.985 ns AVX-512F (3.242×).
- `aletheia audit-check` PASS, including separate script and host-hygiene checks. WEIGHTS=0. No bare asserts, caches, host paths, secrets, internal IDs or model/vendor names in public source.
