# Online softmax certificates · 11 December 2026

- Published [Moissanite-Labs/flash-online-softmax-certs](https://github.com/Moissanite-Labs/flash-online-softmax-certs) under Apache-2.0.
- Public main and clean local main match commit `48889458afb224adcb64e92198ec12bb60c4515c`.
- 63 exact records (54 nonempty, 9 empty), 5 failure witnesses and 26 passing unit tests.
- 2,268 forward reductions across 9 schedules, linear and split-K trees and 2 rational origins. Zero residual.
- All 2,924 ordered partition/tree checks agreed. Masks cover causal, window, sink and block-sparse intersections.
- All 1,944 nonempty runs met the convex bounds and matched the full Jacobian. D = ⟨dO,O⟩ and sum(dS) = 0.
- 324 empty reductions guarded. Unguarded 0/0 gives NaN. A forged dS leaves sum 1/49.
- Natural exp(100) overflows binary32 and bf16, giving ∞/∞ → NaN. The shifted output is 2.
- Both formats lose the 2⁻¹⁵¹ tail. bf16 errors at widths 4 and 16 are 4/559 and 16/559, straddling 1%.
- 128/128 source mutations killed and 726/726 corrupt certificates rejected. All 24 malformed native inputs rejected.
- C11 checked 64 rows × 8 schedules × 2 trees × 3 paths = 3,072 results, zero differing bits. ASan and UBSan passed.
- Scalar, AVX2 and AVX-512F measured 11.906, 24.173 and 37.005 million keys/s (1.000×, 2.030×, 3.108×).
- Benchmark used 2,048 keys, 128 lanes, width 8 and a linear fold. Native active score span is limited to 24.
- Clean `make check` peaked at 147,392 KiB RSS (largest child). OMP_NUM_THREADS=1 and WEIGHTS=0.
- `aletheia audit-check --json` passed. Fresh public clone passed all 10 scripts in all 3 isolated modes with identical stdout.
- No leaks, bare assertions or bytecode caches. SHA256SUMS verified all 19 other tracked files.
