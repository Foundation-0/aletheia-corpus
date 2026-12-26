# Tutte polynomial verification · 2026-12-11
[Foundation-0/graph-tutte-chromatic-flow-certs](https://github.com/Foundation-0/graph-tutte-chromatic-flow-certs) · PUBLIC · Apache-2.0
Remote main `9964479806f03d61eb31f0a520858170d2c83596` matched local main and the anonymous HTTPS clone.
Fresh clone in `/tmp` passed `make check` in 7.32 s with OMP_NUM_THREADS=1 and peak RSS 157,784 KiB (154.09 MiB).
The checkout stayed clean. The temporary clone was removed. Local main is clean.
Regeneration and SHA256SUMS PASS for 298 records in 6 JSONL files.
39 graph records, 309 nonzero Tutte coefficients, 5,358 orders and 12 embedded dual pairs yielded zero coefficient discrepancies.
All edge orders through six edges were tested. The README proves order independence in general. Additional checks exhaust 250 small multigraphs.
195 evaluations PASS against 48,029 subsets, 48,029 orientations and exact reduced Laplacian determinants.
195 colouring and 195 flow counts for k=1..5 PASS against enumeration. Both full polynomials match inclusion–exclusion.
Petersen has 2,000 trees, 16,680 acyclic orientations, zero proper 3-edge-colourings and 0, 0, 0, 240 flows at k=2..5. All 240 witnesses PASS.
Five bridge cases, three loop cases, three equivalent trees, a 2-connected equivalent pair and four binary64 failures verified.
Python PASS under `-I -B`, `-I -O -B` and `-I -B -W error`. Native input streams are byte-identical.
Strict C11, ASan and UBSan PASS. Scalar, AVX2 and AVX-512F differ by 0 bits on 11,427 Tutte, 3,516 dual, 40,404 colour and 40,404 flow cases per engine.
Rejected 15,319 Python mutations per mode, 6,726 C faults per engine per build and 15 corrupt streams per build.
Petersen kernel medians over five runs follow in Horner, colour, flow order, with 293 grid points and 259 k=5 rows.
Scalar took 30.410, 13.172, 19.328 ns/case.
AVX2 took 19.365 (1.57×), 1.516 (8.69×), 3.298 (5.86×) ns/case.
AVX-512F took 13.080 (2.32×), 0.957 (13.77×), 1.951 (9.91×) ns/case.
`aletheia audit-check` PASS. Additional safety, host-hygiene and three-mode script audit PASS. WEIGHTS=0.
All 26 tracked files are text. Zero leaks, host paths, secrets, internal IDs, model/vendor names, bare asserts, warnings or bytecode caches found.
