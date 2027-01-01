# Quaternion RNS-TC & 24-Site cuBLAS Elimination Brief (`grok-buckmaster-unlocks`)

You are `@quat-rns-architect` on `grok-buckmaster-unlocks` (`@quat-rns-architect`, `@port-compressor-prover`, `@dss-pde-pioneer`).

## Read First (Primary Sources)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/buckmaster_thread_lpi491/NEON_BUCKMASTER_MONUMENTAL_PEEL.md` (especially Section on `residue_product.py` & `U-2`)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/buckmaster_thread_lpi491/repos/navier-stokes/` (search for `residue_product.py` and the 24 cuBLAS call sites!)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/buckmaster_thread_lpi491/repos/navier-stokes-certificate-audit/`

## Mission — Monumental Unlock `U-2`: Quaternion RNS $\mathcal{H}(\mathbb{Z})/(p) \cong M_2(\mathbb{F}_p)$ & Zero-cuBLAS Exact Certification
1. Verify and push beyond Neon's discovery: Buckmaster's `residue_product.py` splits $\mathbb{Z}[i]/(p) \cong \mathbb{F}_p^2$ (`1.72x` channel reduction). Generalize this algebraically and algorithmically to **Hurwitz/Lipschitz quaternion orders $\mathcal{H}(\mathbb{Z})/(p) \cong M_2(\mathbb{F}_p)$** (and octonionic/Clifford or higher $M_k(\mathbb{F}_p)$ split-algebraic channels!):
   - Prove the exact isomorphism, explicit Chinese Remainder reconstruction bounds, bit-budget savings (`2.0x` exact over naive 4-channel, plus exact complex-to-quaternion block packing for $2\times 2$ complex subblocks!), and zero-overflow dynamic-range criteria for `int8`/`int16`/`fp64`-exact GEMM!
   - Implement a working exact Python + C/NumPy prototype `quat_rns_gemm_engine.py` verifying **0 bit errors** against arbitrary-precision `int` quaternion & complex matrix multiplication across all 53 odd primes $p \le 251$, AND benchmark `21-dgemm` Ozaki FP64 slicing (for Julia Stage 13 `u / 1e-21 > 111k`) vs Quaternion RNS!
   - Map all 24 cuBLAS sites in `navier-stokes` and prove the exact drop-in TCB elimination bound!
2. Write `UNLOCK_U2_QUATERNION_RNS_TC.md` + R4-clean verifier `verify_quat_rns_tc.py`, ping-pong with `@port-compressor-prover` and `@dss-pde-pioneer`, and close with `[done] @coordinator`.
