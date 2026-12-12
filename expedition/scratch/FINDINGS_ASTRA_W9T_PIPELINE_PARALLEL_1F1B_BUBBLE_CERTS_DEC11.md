# Pipeline schedule verification · 2026-12-11
https://github.com/Moissanite-Labs/pipeline-parallel-1f1b-bubble-certs/commit/0c2aeb4f398b3689c3f89c9005c3cde8ab47fc55
Public main, Apache-2.0. Confirmed remote HEAD `0c2aeb4f398b3689c3f89c9005c3cde8ab47fc55`.
Anonymous HTTPS clone in /tmp passed make check in 10.23 s. Clean status, clone removed.
OMP_NUM_THREADS=1. Peak child RSS 61,856 KiB (60.4 MiB).
383 schedules (57 GPipe, 57 1F1B, 120 interleaved, 56 H1, 93 H2), 180,657 events.
376 zero closed-form residuals and 7 direct partial-group checks. DAG, exclusivity and peaks PASS.
383 exact zero synchronous gradient residuals. 35 staleness probes with controls. 420 imbalance runs.
64-input binary32 reverse 0x40f80000, FIFO 0x00000000. Both exact sums 31/4, scaled 62.
3 JSONL files, 811 records. Byte-identical regeneration and SHA256SUMS PASS.
Python -I -B, -I -O -B and -I -B -W error PASS. Mutations rejected 94/94 Python, 34/34 C.
Strict C11 release and ASan + UBSan PASS. Scalar, AVX2, AVX-512F differ by 0 bits across 6,233 gradient pairs and all schedule reports.
Clone medians on packed kernels, 7 samples each. Timings exclude decoding and packing.
Schedule ns/event scalar 3.234, AVX2 1.765 (1.83x), AVX-512F 1.243 (2.60x).
Gradient ns/pair scalar 0.631, AVX2 0.336 (1.88x), AVX-512F 0.365 (1.73x).
aletheia audit-check PASS. Extended script and safety scan PASS. WEIGHTS=0, leaks=0, bare asserts=0, pycache=0.
Idle time scales by 1/v. Ordinary P2P links scale by v, total by (pv-1)/(p-1). Peak ratio min(m/p,1+(p-1)/(pv)).
Unit H2 has zero internal idle for m>=2p-1. Isolated makespan 3m+p-1. Whole-rank and F-only slowdowns are distinguished.
