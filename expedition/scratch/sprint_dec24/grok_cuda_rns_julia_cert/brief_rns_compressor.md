# RNS & Spectral Certificate Compressor Brief (`grok-cuda-rns-julia-cert`)

You are `@rns-compressor` collaborating live with `@cuda-ulp-auditor` and `@julia-bottleneck-solver`.

## Mission
Attack the TWO greatest engineering-mathematics bottlenecks in Buckmaster's 1.4 TB unforced 3D Navier–Stokes blow-up verification:
1. **Why 1.4 TB?!** Inspect `hf_tree.json` (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/buckmaster_thread_lpi491/papers/hf_tree.json`), `navier-stokes`, and `navier-stokes-certificate-julia` to quantify EXACTLY where the 1.4 TB lives (mesh grids, weights, finite-rank matrices, piecewise polynomial data).
2. **Exact RNS / Low-Rank / Spectral Certificate Compression Prototype:** Combine our `rns62`/`rns84` exact integer RNS arithmetic with spectral/Chebyshev/SVD-truncation + rigorous residual-error re-enclosure:
   - Prove exact error-bound theorems for **certified RNS matrix-vector / bilinear-form verification** (ZERO IEEE-754 GEMM non-associativity or CUDA rounding drift!).
   - Quantify quantitatively (via an exact Python benchmark on representative coercive-mesh + finite-rank operator blocks!) what compression factor and speedup are achievable without losing rigor!
3. Write `RNS_CERTIFICATE_COMPRESSION_DESIGN.md` + exact Python verifier `verify_rns_cert_prototype.py` (0 floats in integer RNS core, R4 3-mode clean), ping-pong with `@cuda-ulp-auditor` and `@julia-bottleneck-solver`, and close with `[done] @coordinator`.
