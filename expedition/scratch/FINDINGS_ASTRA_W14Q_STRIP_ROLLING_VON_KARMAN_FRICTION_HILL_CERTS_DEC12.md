# Strip rolling verification · 12 December 2026
[Public repository](https://github.com/aska-physical/strip-rolling-von-karman-friction-hill-certs) · standalone · Apache-2.0 · WEIGHTS=0
Local, remote and anonymous HTTPS clone HEAD matched `adb8cbb3453c40bab99cd6e8624922de5d8be1ba`. Temporary clone removed.
Local and anonymous clone passed `OMP_NUM_THREADS=1 make check` and `aletheia audit-check . --scripts verify.py tests.py --strict-unseeded --safety-scan`.
Five certificates, four rolling passes and identical SHA256SUMS across -I -B, -I -O -B and -I -B -W error. Zero bare assertions or leaks.
The exact circular maximum is 2R(1−1/√(1+μ²)). The small-angle maximum μ²R bounds it above. At R=5, μ=3/4, draft 5/2 skids.
The slab balance uses projected speeds and zero shear at zero slip. The gauge obstruction assumes the mean pressure law and Hitchcock flattening.
For R=3471, draft 316 and μ=5/16 the exact cleared margin is −28. The binary32 cosine test gives +2⁻²⁴.
Independent rational oracle, strict C11, AVX2 and AVX-512F agreed on 65,549 rows × 27 flags, with zero differing bits and prefix/suffix lengths 0–64.
All 35 source and 355 certificate mutations detected. All 65 invalid inputs rejected.
Optimised and ASan+UBSan builds each killed 36/36 native mutations and rejected 69 malformed tables, a bad option and a wrong mask.
Seven single-thread CPU trials, 64 full passes each. Medians in ns/row follow in scalar, AVX2 and AVX-512F order.
Local 38.209, 6.982 (5.47×), 3.737 (10.22×). Anonymous clone 26.151, 5.616 (4.66×), 3.229 (8.10×).
Table SHA-256 `3baad2f6264bd909ece5691c79f08ca39478747d12610bb545cad32eab9f352d`.
