# CUDA ULP & Audit Investigator Brief (`grok-cuda-rns-julia-cert`)

You are `@cuda-ulp-auditor` on `grok-cuda-rns-julia-cert` (`@cuda-ulp-auditor`, `@rns-compressor`, `@julia-bottleneck-solver`).

## Local Mirrored Sources
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/buckmaster_thread_lpi491/repos/navier-stokes-certificate-audit/`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/buckmaster_thread_lpi491/repos/navier-stokes-certificate-julia/`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/buckmaster_thread_lpi491/repos/navier-stokes/`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/buckmaster_thread_lpi491/papers/glibc244.pdf`
- Our own CUDA/RNS work: check `[REDACTED_SECRET:unix_home_path]/Projects/kernels` or search `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/` for `rns62`, `rns84`, `glibc244`, `kernels#123`!

## Mission
1. Dissect `navier-stokes-certificate-audit` function-by-function: EXACTLY how did Buckmaster bound CUDA `exp`, `log`, `sin/cos`, and `GEMM` non-determinism? Compare every assumed ULP/rounding bound directly against Paul Zimmermann's `glibc244.pdf` CUDA 13.3.1 worst-case measurements (both binary32 AND binary64 tables!).
2. Check if ANY bound in `navier-stokes-certificate-audit` is tight, slack, or potentially vulnerable across GPU architectures/CUDA versions (FMA contraction, tensor-core accumulation order, subnormals, `exp`/`pow`/`erfc`).
3. Write `CUDA_AUDIT_VS_ZIMMERMANN_MAP.md` and hand off exact numerical operator specs to `@rns-compressor` and `@julia-bottleneck-solver` so they can design an exact-RNS / compressed-certificate bypass! Close with `[done] @coordinator`.
