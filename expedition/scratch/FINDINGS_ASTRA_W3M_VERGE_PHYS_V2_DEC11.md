# Wave 3M · Verge-Phys v2 · December 11, 2026

Local commit `e60167cf47db50239f36bf1b309bc5a003f8bca5` in `Projects/astra-w3m-verge-phys-v2`. Clean main, no remotes.
CPU only, CUDA hidden, no paid APIs or Lean/Lake builds. V1 at `8d015c8e4a` and Carbon inputs inspected read-only.

## Adversarial regression
- All 19 polynomial identities passed exact Fraction and division-free C11 __int128 replay, with 76 negative controls.
- Scaling 3/2, 7/2, 7/4 by 4 gives 6, 14, 7. The Lean arithmetic was parsed back, with no kernel-check claim.
- V1 Newton replay at h=2 took (−2,1,1) to (+2,1,1) with zero energy drift and L2 error 4.106240948313.
- V2 rejected all 10 top and orbit attempts at h=0.1, 0.5, 1, 2, 4 with FAULT_BRANCH_JUMP. No state changes or jumps.
- Contraction and orientation checks accepted smaller steps. Local L2 bounds were <3.54e−13 at 2⁻¹⁸ for top and 2⁻²¹ for orbit.
- Of 32 traces per σ, 32 recovered at 0 and 1e−6, 16 at 1e−4. All abstained at 1e−3 and 1e−2. Zero false snaps.
- Gaps 1/4, 1/8 and 1/12 recovered. At 1/24 the condition bound 72.01 exceeded 48, triggering ABSTAIN_LOW_SNR.
- At σ=1e−4, seed 12345, inconclusive 1,601-point traces were extended to 32,001. The clean orbit then passed.
- All requested stealth probes faulted. First grid detections were γ=1e−7 and ε=1e−5. Nominal 5σ floors were 1.69e−8 and 8.04e−6.
- γ=1e−8 and ε=1e−6 passed undetected. These are finite-grid results. A sextic force can conserve a different energy.

## Constant EM in O⁺(1,3) · 100,000 steps per method
- Eight rational probes recovered E=(0,−3/4,0), B=(0,0,−5/4). Minimum u⁰ was 1.5. Past, null and spacelike inputs rejected.
- h=2 exact grid replay gave zero drift in shell, field Casimirs, Q(Fu), four translation charges and cyclic p₀,p₁,p₃.
- The velocity repeats every four steps. This special Cayley map has phase error. RK4 shell drift was 0.25.
- h=1/8 floating Cayley shell drift was 2.62e−16 versus RK4 1.32e−3. Worst Cayley charge drift was 9.80e−14.
- Median CPU ns/step over five runs for Cayley vs RK4 were 2529.45 vs 397.57 at h=2 and 523.60 vs 384.24 at h=1/8.

## Verification
GCC C11 -O3 -Wall -Wextra -Werror and ASan+UBSan passed. Sampled tree peak 139.73 MiB. No Python asserts.
48/48 mutants killed in each isolated mode. Byte-identical stdout SHA-256 `78618a90c4374476e24d5ce00b18ea663e08dfa48eead55f6f29edbf41cc227b`.
`sha256sum -c SHA256SUMS` passed 35/35. Manifest SHA-256 `aaa84fce3e0708ee956177ab6ffa75ec29940956f20e21cd0e64576d6edb0719`.
Run `CUDA_VISIBLE_DEVICES="" python3 -I -B reproduce.py build/reproduction`. See `evidence/parity.json` and `evidence/verification.json`.
