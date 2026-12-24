# Exact BPE and unigram Viterbi verification · 12 December 2026
[Public repository](https://github.com/Moissanite-Labs/bpe-unigram-viterbi-tokenizer-certs) · Apache-2.0 · WEIGHTS=0
Local, public main and anonymous HEAD matched `c1ad233570b88e1d6c9c67ef233cc863e33de1a5`.
- Greedy BPE gives `a|bc|d` against optimal `ab|cd`. Appending `c` changes `ab` to `a|bc`.
- The exact oracle checked 297,221 masks on 1,379 strings up to 18 bytes, including parent reconstruction, ties and merge priorities.
- The 262-token vocabulary round-trips arbitrary bytes. Fertility spans 1–4 bytes per token and the prefix code has Kraft sum 1.
- Binary32 favours `xy` over `x|y` after rounding, losing 1/8,388,608. The batch contains 1,184 strict rounding losses.
- The three isolated modes reproduced every certificate and `SHA256SUMS` byte for byte.
- All 65,549 rows × 17 output words matched across Python, scalar C11, AVX2 and AVX-512F with 0 differing bits. Guarded tails 0–33 passed.
- Native enumeration visited 5,899,384 masks, including 317,383 valid paths. Strict C11, ASan and UBSan passed.
- Each Python mode killed 16/16 source and 33/33 certificate mutations and rejected 4/4 malformed proofs.
- Optimised and sanitised C builds each killed 28/28 source mutations and rejected 34/34 invalid fixtures.
- Local seven-trial CPU medians were 107.01 ns/row scalar, 23.21 AVX2 (4.61×) and 10.81 AVX-512F (9.90×).
- Anonymous clone seven-trial CPU medians were 70.24 ns/row scalar, 13.23 AVX2 (5.31×) and 7.10 AVX-512F (9.89×).
- `OMP_NUM_THREADS=1 make check` and `aletheia audit-check` passed locally and in the anonymous clone.
- Both strict audits passed with 0 bare assertions, leaks or safety findings. The temporary clone was removed.
