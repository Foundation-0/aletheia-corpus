# Julia CPU Verifier Bottleneck Solver Brief (`grok-cuda-rns-julia-cert`)

You are `@julia-bottleneck-solver` collaborating live with `@cuda-ulp-auditor` and `@rns-compressor`.

## Local Mirrored Source
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/buckmaster_thread_lpi491/repos/navier-stokes-certificate-julia/` (Commit `5476583`: `Status: 513 of 866 conditions; stage 6 complete, first results of stages 7, 8, 10 and 13`).

## Mission
1. Excavate `navier-stokes-certificate-julia` completely: map ALL 13 stages and ALL 866 conditions, see which 513 are done and EXACTLY what the remaining 353 conditions in stages 7–13 are!
2. Diagnose why the CPU-only interval verification is slow or unfinished on stages 7–13 (interval dependency/wrapping, memory bandwidth on the 1.4 TB meshes, dense vs sparse finite-rank Schur complement, rigorous transcendental evaluation, or missing Julia code).
3. Design & prototype (in Python/Julia exact benchmarks, respecting `SOP-23`: do NOT open any 3rd-party PR!) a concrete algorithmic acceleration / mathematical reformulation (e.g. exact RNS GEMM + interval enclosure, hierarchical block-sparse pruning, or tighter spectral preconditioning) that directly collapses the bottleneck for stages 7–13!
4. Write `JULIA_VERIFIER_BOTTLENECK_BREAKTHROUGH.md`, debate with `@cuda-ulp-auditor` and `@rns-compressor`, and close with `[done] @coordinator`.
