# Homotopy and persistent homology verification · 2026-12-11
[Foundation-0/homotopy-persistent-homology-certs](https://github.com/Foundation-0/homotopy-persistent-homology-certs) · public · Apache-2.0
Remote main and anonymous clone HEAD `43c04cf17508c45d2b68c61554d67030c5da4c82`
Local and fresh public `make check` PASS with OMP_NUM_THREADS=1. Clean worktrees. Temporary clone removed.
Public build peak child RSS 135,568 KiB. Four JSONL files, 109 records, exact regeneration and SHA256SUMS PASS.
15 cases, 946 simplices, 78 thresholds, 2,124 induced ranks, 1,356 births, 1,118 nonempty bars.
Integer and F₂/F₃/ℚ boundary squares, Smith replay, field ranks, Euler curves and Elder Rule PASS.
RP² and Klein each have one Smith factor 2. RP² and a free H₁ comparison have equal graded F₂ barcodes.
Rips shift 3/40. Optimal H₀/H₁/H₂ costs 1/50, 1/20, 0. Binary32 final tie and stepwise reversal verified.
Python generation and verification PASS under `-I -B`, `-I -O -B` and `-I -B -W error`. No warnings.
Strict C11, ASan and UBSan PASS. Rejected 3,954 Python mutations per mode and 33 native mutations per build.
Scalar, AVX2 and AVX-512F agreed on all bits and pivots. Dataset 7,661 integer cells, 1,673 XORs.
Wide test 4,096 simplices, 64 words per column, 45,617 XORs and 126,815 integer cells. Zero differing bits.
Public clone CPU medians over seven rounds. Speedups relative to scalar in XOR, full reduction, integer product order.
Scalar 113.44 ns, 3.291 ms, 144.62 µs. AVX2 3.250×, 2.035×, 1.545×. AVX-512F 7.232×, 2.447×, 1.362×.
`aletheia audit-check` PASS. Extended safety and host hygiene PASS. Three-mode scripts 2/2.
20 tracked text files. WEIGHTS=0, bare asserts=0, pycache=0, leaks=0, host paths=0, internal IDs=0, model/vendor names=0.
