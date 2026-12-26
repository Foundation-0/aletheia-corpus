# Clifford and stabilizer certification
Local repo `[REDACTED_SECRET:unix_home_path]/Projects/astra-w5j-clifford-stabilizer-certs` on clean `main`. No remote or push.
Commit `0bb6460c70b148f036259d8f9c94b19afdd015a9`
SHA256SUMS SHA-256 `c604d8a17cdfc24a4c8a8de53ce977240033cdd8738ba33f1af1090d6ecab1cc` with 29/29 files verified.
38 records, comprising 36 theorem certificates (14 ring, 6 Bell, 8 group, 8 state/code) and 2 benchmarks.
Sp orders 6 and 720, projective Clifford orders 24 and 11,520. H² = S⁴ = I and (HS)³ = ωI.
GHZ and square grids through 64 qubits. Five-qubit, Steane, Shor and rotated surface encoders have distance 3.
1,017 low-weight errors checked. 32 measurement branches, 24 postframes and 8 impossible outcomes.
Exact seven-T CCZ and Toffoli have zero matrix error. Seven is minimal in the three-wire phase-polynomial model.
T|+⟩ has stabilizer rank 2 and T cost 1. Two 16-T rotation witnesses have operator-norm error below 1/16.
All Born columns sum to one. After 100 HT steps the exact Gram residual is 0 versus binary64 about 3.14e−14.
Magic square 5/6 vs 6/6, GHZ Mermin 2 vs 4. Both CHSH facets checked on all 16 strategies.
Φ⁺ is the Bell witness for 2√2. The singlet is Ψ⁻. PR reaches 4 and violates the quantum bound.
Doubling the usual SOS leaves 1/√2 inside the squares. A separate three-square SOS proves 4√2 I − 2S over ℤ[√2].
Four isolated Python modes (±O and ±W error) and C11 O3 and ASan/UBSan gave byte-identical SHA-256
`34596d7bf75e65d842cab92fe361e06d1851aa8f3f98822f1a979a5a507d2557`
Scalar, AVX2 and AVX-512F matched every signed row at 64 and 256 qubits.
Mutants killed 118/118 (90/90 input, 14/14 Python source, 14/14 C source), 0 sanitizer errors.
Corrected the trailing-byte audit to compare the digest of the consumed prefix after disabling the EOF guard.
C speedups on three-run medians after warmup were 109.23× full, 66.52× at 64 and 223.51× at 256.
Peak RSS was 21,044 KiB in benchmarks and 30,360 KiB across verifier tests, below 250 MiB.
Law-4 novelty tag is N0 mathematics, N1 engineering candidate for independent cross-language exact certification. WEIGHTS=0.
