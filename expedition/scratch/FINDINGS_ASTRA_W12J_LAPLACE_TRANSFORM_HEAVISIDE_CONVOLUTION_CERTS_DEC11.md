# Laplace transform verification · 2026-12-11

[Foundation-0/laplace-transform-heaviside-convolution-certs](https://github.com/Foundation-0/laplace-transform-heaviside-convolution-certs) · public · Apache-2.0
Remote main and clean local HEAD match `86e31679274255b20035de9d7abc96efe700dfba`.

- Local and anonymous public clone `make check` PASS. The clone stayed clean and was removed.
- Six deterministic JSONL files, 268 cases. Byte regeneration and all SHA256SUMS PASS.
- 29 transform tables, 82 derivative checks, 29 shifts, 29 time powers and 163 convolutions. Zero polynomial residuals.
- 39 factored images, 149 Laurent coefficients through multiplicity 12. Both residue methods and reconstruction agree.
- 24 additional quadratic-factor cases. Across 63 images, 26 were BIBO stable and 37 passed the FVT condition.
- Eight ODEs, 20 initial values and 96 further derivatives agree. Five obstruction witnesses PASS.
- Binary32 at t = 1/1024 gave 0x00000000 by subtraction and correctly rounded 0x3a7fc008 by Taylor correction.
- Python PASS in `-I -B`, `-I -O -B` and `-I -B -W error`. Each rejected all 830 mutations.
- Strict C11, ASan and UBSan PASS. Scalar, AVX2 and AVX-512F agree on 104,204 grid rows and 104,384 quartics with zero differing bits.
- Native checks caught 1,250,448 grid faults and 130,480 quartic faults per engine. All 16 tail lengths passed.
- Clone benchmarks used nine rotating samples of 2,048 passes, OMP_NUM_THREADS=1. Peak child RSS including compilation was 146,028 KiB.
- Reconstruction and product medians in ns/row were scalar 8.194, AVX2 1.406 (5.83×), AVX-512F 1.294 (6.33×).
- Hurwitz and FVT medians in ns/row were scalar 2.352, AVX2 0.717 (3.28×), AVX-512F 0.444 (5.30×).
- `aletheia audit-check` PASS, including a second run with verifier, safety and host checks. WEIGHTS=0, no leaks, bare assertions, cache files or hygiene findings across 25 tracked files.
