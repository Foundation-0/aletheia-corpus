# Casting solidification and riser feeding · 12 December 2026
[Public repository](https://github.com/aska-physical/casting-chvorinov-riser-solidification-certs) · Apache-2.0 confirmed · WEIGHTS=0
Local, public and anonymous HEAD on main matched `be42f85e5c544d850b60bccde511c630ca646639`.
- Local and anonymous `OMP_NUM_THREADS=1 make check` and `aletheia audit-check .` passed. Clean trees passed the safety scan and isolated oracle audit. Temporary clone removed.
- All three isolated modes regenerated six certificates, SHA256SUMS and the table byte for byte. Zero bare assertions or leaks.
- Batch SHA-256 `65e7641f99625c8f88f36aa0d89c0f5f86a452fc3bfb53a0e7bda97c30de00e1`.
- Exact rational reference, scalar C11, AVX2 and AVX-512F agreed on 262,143 rows, all 936 masks and 97 suffix lengths. Zero differing bits. ASan and UBSan clean.
- R5 killed 28/28 Python source, 12/12 rehashed certificate and 1/1 manifest mutations, plus 44/44 native mutations in each of the optimised and sanitised builds.
- Rejected 159/159 invalid reference inputs and, per build, 87/87 malformed tables and 11/11 false answers.
- Seven single-threaded CPU-time trials over the full table gave local medians of 14.2817, 3.8908 and 3.4962 ns/row for scalar, AVX2 and AVX-512F (3.67× and 4.08×).
- Anonymous full-table medians in the same order were 14.8583, 5.3712 and 3.8257 ns/row (2.77× and 3.88×). Repeated 384-row blocks gave 4.78× and 7.33×.
- The exact Caine shortfall of 1/48435261 disappears in binary32. Both sides become 0x3f9c0088. The timing, feed and path tests pass.
- With an adiabatic base and cooling top, halving wall loss moves the optimum from H/D = 1/2 to 1. Insulating the top alone leaves no finite optimum.
- The certificates establish the stated mathematical criteria. Actual porosity also depends on alloy and process conditions.
