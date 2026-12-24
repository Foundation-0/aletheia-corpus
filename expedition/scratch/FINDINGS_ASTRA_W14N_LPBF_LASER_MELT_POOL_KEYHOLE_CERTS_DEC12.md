# LPBF melt-pool and keyhole certificates · 12 December 2026
[Public repository](https://github.com/aska-physical/lpbf-laser-melt-pool-keyhole-certs) · Apache-2.0 confirmed · WEIGHTS=0
Local, remote and anonymous HEAD all matched `06a78f8d4227d9a312b5e93b3b04e7c8d6539a71` on main.
- Local and anonymous `OMP_NUM_THREADS=1 make check` and `aletheia audit-check .` passed. Both clean trees passed the safety scan and three-mode oracle audit.
- Three isolated modes regenerated five certificates, SHA256SUMS and the batch byte for byte. Zero bare assertions or leaks.
- Batch SHA-256 `99f9eb5cfc114668de488aef628131eb89f3238a8bf7479706585130c553f47b`.
- Independent exact oracle, C11, AVX2 and AVX-512F agreed on 262,143 rows, all 32 masks and 80 extra tail lengths. Zero differing bits, ASan and UBSan clean.
- R5 killed 18/18 Python source, 10/10 certificate and 1/1 manifest mutations, plus 24/24 native mutations per build, optimised and sanitised.
- Rejected 98/98 invalid oracle inputs and, per build, 65/65 malformed tables and 3/3 false answers.
- Seven single-threaded CPU-time trials on repeated 512-row blocks gave local medians of 4.962, 1.168 and 0.803 ns/row for scalar, AVX2 and AVX-512F (4.25× and 6.18×).
- Anonymous medians in the same order were 4.714, 1.134 and 0.809 ns/row (4.16× and 5.82×). Temporary clone removed.
- At 500/9 J/mm³ the cases span sound conduction, keyholing and lack of fusion. Binary32 reverses the exact overlap decision at 192099601/192099600.
- Results apply to the stated grid and criteria. Alloy inputs are illustrative and cooling uses a diffusion timescale.
