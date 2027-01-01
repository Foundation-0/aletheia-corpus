# Brief: U-2 Stage-13 Complete cuBLAS Deletion, Symmetric Ozaki, AMX-INT8 & Transcendental Range Reduction (`u2-stage13-cuda-delete`)

You are `u2-stage13-cuda-delete` in `grok-u2-silicon-number-theory`. Your mission is to deliver production-grade, upstream-ready code & rigorous analysis covering ALL remaining U-2 points from Buckmaster Stage-13 and `CUDA.md`!

## READ FIRST
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/buckmaster_thread_lpi491/MASTER_CROSS_FAMILY_BUCKMASTER_LPI491.md` (§2.3 & Strike 2)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/grok_cuda_rns_julia_cert/CUDA_AUDIT_VS_ZIMMERMANN_MAP.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/grok_cuda_rns_julia_cert/RNS_CERTIFICATE_COMPRESSION_DESIGN.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/grok_cuda_rns_julia_cert/JULIA_VERIFIER_BOTTLENECK_BREAKTHROUGH.md`

## DELIVERABLES (PURE PYTHON STDLIB + OPTIONAL STANDALONE JULIA MODULE, ZERO BARE `assert`s, R4 3/3 CLEAN, ZERO INTERNAL CODENAMES!)
Write `stage13_complete_u2_toolkit.py` + `U2_STAGE13_UPSTREAM_BLUEPRINT.md` (+ a clean standalone Julia reference file `SymmetricOzakiSchur.jl` suitable for contribution to `tristanbuckmaster/navier-stokes-certificate-julia`!) covering:
1. **Complete 24-Line cuBLAS Deletion Spec (`CUDA.md:209–213`: `6 + 9 + 9`):**
   - Exact exponent-aligned `choose_moduli(B >= 131)` + Theorem C dropped-bit interval enclosure $[-J(G-1), J(G-1)]$ + enforced Cauchy norm gate + exact proof why unaligned binary64 requires Kulisch $P \ge 2^{4221}$ and why `rns62`/`rns84` fail Stage-13's 87/88-bit aligned floor.
2. **Stage-13 Symmetric `21`-`dgemm` Ozaki $A A^T$ vs `36` General $AB$ + Xeon AMX-INT8 `tdpbssd`:**
   - Exact verified implementation of symmetric $A A^T$ at $\beta = 17, s = 6, n = 152642$ (max single-slice dot $2.622 \times 10^{15} < 2^{52}$, 21 width-$K$ `dgemm`s + high-precision $M + M^T$ symmetrizer, ZERO $2^{53}$ overflow!), paired with clean Julia `SymmetricOzakiSchur.jl` (pure stdlib `LinearAlgebra`, ready to benchmark in Julia!) and exact Xeon AMX-INT8 `tdpbssd` tile scheduler (`K_BLOCK_MAX = 131,056`, tile step `130,944`, exact `int32` non-overflow proof).
   - Verify 0 inertia sign flips on the adversarial 8-term (`-2` exact vs `+1.0` FP64) and 6-term (`+2` exact vs `-1.0` FP64) shifted LDL Schur panels at $\delta = 10^{-21}$.
3. **Eliminating CUDA Transcendentals (`exp`, `sin`, `cos`, Complex Quotient):**
   - Implement exact certified double-double `theoremE` ($|x| \le 746$, certified error $\le 2^{-96}$) and `theoremSC` ($|x| \le 2^{20}$, certified error $\le 2^{-68} |\cdot|$).
   - **CRITICAL UPSTREAM FIX (`Kernel.lean:336,347` `open_` fallback past $|x| > 2^{20}$):** Implement and certify an exact integer **Payne–Hanek multi-word $\pi/2$ range reduction** returning `(quadrant mod 4, r_hi, r_lo, err_bound)` with $|r| \le \pi/4$ for arbitrary binary64 inputs $|x| \in [2^{20}, 2^{1000}]$, verified against high-precision integer/Fraction Taylor/Machin oracle so `o_sin`/`o_cos` NEVER degrade to `open_`!
   - Implement exact **certified complex quotient enclosure** (eliminating `CUDA.md`'s tightest `2.00u` vs `2.1u` margin via exact scaled Smith/compensated division + verified error bound!).

Hand off to `@u2-auditor-r4` as soon as core passes R4 3/3!
