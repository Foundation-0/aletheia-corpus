# Strike 3 Receipt — Buckmaster Audit Gap Closure

- **SOP-26 raw T0 repair** synchronized all 48 Table 3 rows across GNU libc 2.44, CUDA 13.3.1, LLVM libc 22.1.8, and IML 2026.1.0 in Lean and both verifiers. [LPI-477 PDF, page 10](../buckmaster_ns_full_t0/zimmermann_glibc244/glibc244.pdf#page=10)
- **Pillar C** proves all nine active CUDA measurements strictly clear `3.1u`/`5.1u`. The narrowest margin is `0.92u` for `tan`. The 106-bit runtime reference gate supplies per-call enclosure under its stated hypotheses.
- **Raw column corrections** include CUDA `hypot 1.89` (ROCm `1.21`) and blank LLVM `cosh`/`tanh` cells (MSVC `cosh 1.42`, Apple `tanh 0.613`).
- **Rejection guards** cover finite glibc `sinh 1.94e19`, CUDA Bessel `3.08e20/1.73e21/1.18e21/1.17e21`, CUDA `pown/rootn` omissions, and LLVM `pow Inf` error from a returned `-Inf`.
- **Pillar B** retains the `65,536`-row cap, H200 overflow witness, Schur and coercivity proofs, and pivot-guard counterexamples. The T0 prefix confirms `2,548` cells and block option `c=4/25`. The actual row count, `n_-=48`, `c0=3/50`, and a 13-stage interpretation remain unverified by the prefix.
- **Pillar A** covers algorithm-agnostic enclosure, the checked Gram-diagonal bridge, bilinear transfer, exact Ozaki and CRT accumulation, and the Strassen and complex-3M counterexamples.
- **Residual trusted computing base** includes IEEE-754 basic operations, exact integer ALU, ECC and PTX memory semantics, compiler environment hygiene, FLINT/Arb, and host OS/filesystem integrity.
- **Lean 4.37.1** uses only `import Init` with zero Mathlib, `sorry`, `admit`, custom axioms, or `native_decide`. K-06 `--pool lean` compilation and `leanchecker --fresh AuditGapClosure` each returned `RC=0` with zero warnings. All 192 source-cell checks passed and `/tmp/strike3r_lean` was removed.

## R4 three-mode parity

- Each verifier returned `RC=0` with empty stderr and byte-identical stdout under `-I -B`, `-I -O -B`, and `-I -B -W error`. The verifiers use zero shared code, bare asserts, or floats.
- Primary stdout SHA-256 `5890c87abba9fcec3fb945f9d34c95e1b5f802e4b5d65edfc6a40cbce44e1553` and payload SHA-256 `e177dc87fbdc838f3d7eb81ade611d0581eac5de4acc240a2c8d999f4bd45841`.
- Independent stdout SHA-256 `e2062b29b5572affa25414dd5b3bc6cd0e84c7269676668de64f3c0a0be5bdaa` and payload SHA-256 `f29c46cf3a6de55288abbc429a829dd5ec0ac6603fba6c3e169211cd4eeef643`.
- Both report the same canonical Table 3 SHA-256 `b9a1437e0f53d3569c42f12da6f95aad6891f03420db52484ce9464d78fb9f9f`. [Artifact manifest](SHA256SUMS.txt) · [Repair log](PILLAR_C_T0_REPAIR_RECEIPT.md)
