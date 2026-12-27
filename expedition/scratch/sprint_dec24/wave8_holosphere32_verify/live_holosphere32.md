Independent Linux x86-64 verification of `99f0996`, run in an isolated checkout. All checks pass.

**Reproduced on this machine:**

- `sha256sum -c SHA256SUMS`: 10/10 OK.
- 3-mode R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`): all exit 0, empty stderr, byte-identical stdout SHA-256 `8c3d343027a6b34c75b10ef986ddedee592d2410d5997d0aaf60aae74afe27ac`. Fault injection: 22/22 corruptions caught.
- Hygiene: zero host path leaks, zero secrets, zero `__pycache__`, zero binary/weight blobs, zero bare `assert`s, zero CRLF.

**Headline numbers cross-checked against committed receipts:**

| Claim | Receipt value | Match |
|---|---|---|
| 12,960 evals, 100.00% CPU argmax parity | 12,960 / 12,960 | yes |
| W4-H64 99.65-97.05%, Plain W4 99.65-97.22% | per-T pooled means match | yes |
| Max gap vs FP32 <= 0.69 pp | 0.69 pp (Plain W4, T=256) | yes |
| Plain W4 leads W4-H64 by 0.87 pp at T=1024 | 98.61% vs 97.75% | yes |
| 216 sparse rows, 0 safe-FP32 violations | 216 rows, 0 violations | yes |
| FP16 env=1: 0 viols; env=2: 3,679 at m=6.5, 7,358 total | 0 / 3,679 / 7,358 | yes |
| 22/22 crossover rows, P6=1, 0 SMC fallbacks | 22 rows, all locked, 0 fallback | yes |
| 36 B/64-grp = 7.11x | 173,056 / 24,336 = 7.1111x | yes |
| 9 checkpoints, 45,958 params, 612/612 Q15.16 rows | 9 / 45,958 / 612 | yes |
| Shuffled null 43/864 = 4.98% collisions | 43 / 864 = 4.98% | yes |

**Metal shader:** `fwht64_simd` uses 5 `simd_shuffle_xor` stages (s=1,2,4,8,16) plus one local pair with 0.125 scaling, giving the full 6-stage Sylvester H_64 in registers with zero threadgroup memory. The offline verifier confirms 0 butterfly mismatches, 0 involution mismatches, 0 symmetry mismatches across all 4,096 rational entries.

Dequant arithmetic is sound: split-half nibble unpack to [-7,+7], FP32 accumulation, per-group FP32 scale applied after the dot product. `#pragma clang fp contract(off)` and `MTLMathModeSafe` prevent FMA-contraction and fast-math drift. The FP16 envelope hazard is correctly isolated to the final `half(ub_raw)` cast (env=2), with env=1 (half body, FP32 ub) producing zero violations across all 216 rows.

**Framing:** The PR honestly reports Plain W4 matching or slightly leading W4-H64 (98.61% vs 97.74% at T=1024) and attributes it to CBNorm64 already smoothing activations on this synthetic task. That is consistent with our SphereMap-v2 finding that Hadamard rotation helps when deep-layer SwiGLU `down_proj` carries outlier spikes but adds nothing when activations are pre-smoothed.

Two minor labeling notes. The accuracy ranges in the PR body (99.65-97.05% for W4-H64) are per-T pooled means across 9 checkpoints; per-checkpoint min/max is wider (92.19-100.00%). Labeling them as pooled means would prevent misreading.

The "864 shuffled null" count is unique shuffled inputs per precision mode; the CSV holds 2,592 total shuffled evals across 3 modes (864 x 3). The 4.98% collision rate uses the per-mode denominator, which is correct but worth a parenthetical.

