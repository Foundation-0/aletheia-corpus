# LPI-239 Stage 3A C++20 / AVX-512 build and verification

**PASS: 117/117 checks, zero failures.** Seed 23901, all arms, 4 threads for all three modes.

## Build

- Root `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/`, GCC 16.2.1 (20260810), clean `make clean && make` (exit 0, no warnings).
- Flags `-std=c++20 -O3 -fopenmp -fno-fast-math -ffp-contract=off -Wall -Wextra`.
- AVX-512 targeted dispatch `avx512f,avx512bw,avx512dq,avx512vl,fma`.
- Binary `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/tidepool` (793,776 B), SHA-256 `e1f7dd1b69b41e2054efb94ddf1241e87d9cad4c8b2a5dff89144e2067ba48b0`.
- File tree (relative to build root):
  - `Makefile`, `tidepool`
  - `src/`: `algebra_checks.hpp`, `checks.hpp`, `codecs.hpp`, `config.hpp`, `data.hpp`, `experiment.hpp`, `kernels_avx512.hpp`, `kernels_scalar.hpp`, `main.cpp`, `model.hpp`, `optimizer.hpp`, `pressure.hpp`, `quant.hpp`, `w4_kernels.hpp`

## Verification receipts

| Mode | Status | Passed | Failed | SHA-256 (JSON in `/tmp/tidepool_s3a_check/`) |
|---|---|---:|---:|---|
| `scalar_check.json` | PASS | 57/57 | 0 | `1ca135d32ed4721bd19806715c09739afb55e75614073b9b034f8e9a0191dabf` |
| `simd_check.json` | PASS | 52/52 | 0 | `7c5fcb34f9984e8eedaeb9414cd39ca6a172724e1cd9f1b384328e8945aa4f13` |
| `data_audit.json` | PASS | 8/8 | 0 | `a35de60f93a3a9d3042c2013b2cc33a51f2359d486db53de54ff1a6536f45ba9` |

| Arm | FP32 params | FP64 FD worst relative | FD mixed-tolerance ratio (<=1) | W4 payload B / scalar parity error |
|---|---:|---:|---:|---|
| tidepool | 98688 | 0.000014032866721742305 | 0.0024270457804386352 | 56832 / 0 |
| ar | 98688 | 0.0011102230378987497 | 0.0026205539038948161 | 56832 / 0 |
| mdlm | 98688 | 0.00055511151224806759 | 0.025012741373523308 | 56832 / 0 |

- Pressure FD mixed-tolerance ratio 0.0092891812909023271; exact rational LDL/FL/Schur errors 0. Sign-flip, radial wrong-still and rank-one negative fixtures all PASS.
- Byte round-trip errors 0, MDS collisions 0, adaptive certified flips 0.
- SIMD scalar-kernel max abs / relative L2 = 0 / 0; all three arms report zero logits, gradient and loss differences; gradients and updates bitwise equal at 1, 4, 6, 8 threads. Native W4 parity and text/image/text replay PASS.
- FMA probes FP64 / FP32 GFLOP/s = 58.812718250321623 / 123.6550102498411. Four tapes 10128640 B.
- Data manifest SHA-256 `b1b7a5b0ca2d14a1758ba03d1573d1621f7b2f59054f65a5709c5bae10b4653c`; train `(6799988, 524, 33059, 4096)`, val `(1199397, 93, 7282, 512)`, shared32 = 0, contributors 511 / 93, exclusions 8056, 11/11 hashes verified.
- FP32 stored circle clean visual MSE 2.4891757775911214E-17, PSNR 166.03944433828374 dB. `visual.perturb_excess` = 0 against `1e-12`.
- Data provenance review remains unresolved as stated in the manifest; data-audit certifies the implemented corpus checks.

## Preregistered circle-codec correction

- For `v=0.15`, `eps=0.2`, take `E=(0.15,sqrt(0.9775))` and perturb by `(-0.2,0)`. The norm is `sqrt(1-2 eps v+eps^2)=sqrt(0.98)<1`.
- After radial normalization, `vhat=-0.05/sqrt(0.98)` and `abs(vhat-v)=0.15+0.05/sqrt(0.98)=0.20050762722761056>0.2`. Symmetry gives the binary check at `v=-0.15`.
- For any perturbation of norm `eps<1`, the projected planar point lies in the radius-eps disk centered at E. Its ray from the origin has acute angle delta to E, since their dot product is at least `1-eps>0`. The perpendicular distance from E to that ray is `sin(abs(delta))<=eps`, with equality on a tangent ray.
- Hence `abs(vhat-v)=abs(cos(theta+delta)-cos(theta))<=abs(delta)<=asin(eps)` by the derivative bound for cosine. The angular bound is sharp.
- `asin(0.2)=0.2013579207903308`. Receipt `codec.circle.counterexample_error` retains raw value `0.20050762722761056` and limit `0.2013579207913308`.
- `checks.hpp` and `data.hpp` now aggregate positive excess above `asin(eps)` with the existing `1e-12` limit; grid excess `0`, staged-pixel excess `0`. Previous excess above eps was `0.00050762722761055201` and `0.00050765686321663228` respectively.
- Amendment precedes training in `verification/AUDIT_LOG.md` (2026-12-21T10:46Z). Only the three codec-bound expressions changed. All G1-G6 thresholds retain their locked values.
