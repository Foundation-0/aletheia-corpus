# Pillar C T0 Repair Receipt

- SOP-26 used the LPI-477 raw `glibc244.pdf` Table 3. Both the PDF and the byte-identical `pdftotext -layout` extraction matched the receipt SHA-256.
- Verified 192 cells across 48 functions and four libraries using PDF column coordinates. Both Python report digests match the source table.
- CUDA `hypot` is `1.89` ulp. LLVM `cosh` and `tanh` are blank. All nine active CUDA errors clear the strict budgets, with a minimum margin of `0.92u`.
- Restored finite glibc `sinh` and CUDA Bessel errors, glibc `pown/rootn`, CUDA `pown/rootn` omissions, and the LLVM `pow` infinite-error guard.
- Pillar B raw metadata confirms `2,548` cells and two elimination ranges. The two block options record `c=4/25`. The prefix leaves the actual row count, `n_-`, `c0`, and 13-stage interpretation unverified.
- K-06 Lean build, fresh kernel check, and all 192 source-cell proofs passed with `RC=0`, zero warnings, and zero custom axioms. Removed `/tmp/strike3r_lean`.
- Both exact Python verifiers returned `RC=0` with empty stderr and byte-identical stdout in all three R4 modes.
- The artifact manifest covers the analysis, Lean source, both verifiers, Strike 3 receipt, and this repair log.
