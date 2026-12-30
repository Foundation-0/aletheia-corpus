# PR Ship Receipt: triton-causal-dilated-solve

- **PR URL:** https://github.com/Moissanite-Labs/kernels/pull/92
- **Commit SHA:** `fc62ef6` (branch `feat/triton-causal-dilated-solve`)
- **File count:** 11 files in `studies/triton-causal-dilated-solve/`
- **SHA256SUMS fresh-clone pass:** 10/10 OK (SHA256SUMS excludes itself)
- **3x R4 parity SHA-256:** `0febfe23e219112c4e0929a5ccbb17bde6768411c0ffb6e57d7cf2d8e7ae25d1` (byte-identical across `-I -B`, `-I -O -B`, `-I -B -W error`, both staged and fresh-clone)
- **Mutation kill count:** 142/142 killed, 0 survivors
- **apros gate:** README.md 0/0, REPORT.md 0/0, PR body (local) 0/0, live PR body (re-fetched) 0/0
- **Leak scan:** 0 `/home/` paths, 0 forbidden IDs, 0 vendor/model/CLI names, 0 bare `assert`s, 0 em dashes, 0 binary weights
- **Stage dir deletion:** `[REDACTED_SECRET:unix_home_path]/.cache/pr_stage/astra18_kernels_ship/` confirmed removed (`ls` returns "No such file or directory")
- **Preregistration provenance SHA-256:** `973a49793203341ffda38835990cb7f6fdaf7a774ed5de4a0dad3e86af4c270e` (cited in REPORT.md)
- **CPU-only:** all verification ran with `CUDA_VISIBLE_DEVICES=""`. No GPU, no Lean touched.
