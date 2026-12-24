# LoRA rank certificates

[Public repository](https://github.com/Moissanite-Labs/lora-rank-certs) · Apache-2.0 · WEIGHTS=0
Local and remote `main` match at `ffecdb89c930b7cce5c9f9ccc0f532872deaac8a`. Working tree clean.

- Verified 33 certificates (13 LoRA, 6 merges, 3 scaling, 7 PiSSA, 2 DoRA, 2 absorption). Rejected 4 explicit forgeries.
- All 34 tests passed in each of the three isolated Python modes. Killed 122/122 source mutations and rejected 2,008/2,008 distinct corruptions.
- LoRA forward residuals were zero. RREF ranks agreed with pivot minors, including deficient and zero updates.
- Factor averaging gave squared defect 5/2. Block concatenation was exact. Orthogonal adapters had zero overlap but still showed averaging error.
- At α = 1 and ranks 1, 4, 16, 64, 256, rsLoRA variance stayed at 1 while standard scaling fell to 1/256.
- PiSSA split 35 = 25 + 10 with zero overlap and forward change. Squared residual 10 attained the rank-one lower bound.
- DoRA squared magnitudes were (4, 9/4, 49), with all direction cosines 1.
- bf16 and fp16 merges erased 4/4 entries each. Separate evaluation recovered [2, −2] exactly in both formats.
- Scalar C11, AVX2, AVX-512F and auto matched Python on 105 cases and 1,820 output words per path. The C verifier rejected 105 single-bit flips.
- At 512 × 1,024 and rank 16, AVX2 fused took 35.02 µs/vector, 571.17× Python, 6.66× scalar C and 5.57× premerged AVX2 dense.
- AVX-512F fused took 40.99 µs/vector, 5.69× scalar C. Median of seven warmed batches, one thread, peak benchmark RSS 54.80 MiB.
- `make check` and `aletheia audit-check` passed. All 13 Python files passed strict parity. No leaks, bare assertions or bytecode caches.
- SHA-256 verified all 21 tracked files other than the manifest itself.
