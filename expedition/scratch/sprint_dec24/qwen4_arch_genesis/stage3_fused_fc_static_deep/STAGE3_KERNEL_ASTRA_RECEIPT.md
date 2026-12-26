# Stage-3 kernel receipt · 2026-12-26
**CPU preflight PASS.** No CUDA execution or initialization. GPU audit and timing remain open.
- `CUDA_VISIBLE_DEVICES=""`, H4=0, no Lake build, no push. Triton 3.9.0, PyTorch 2.15.0+cu132.
- `$HOME/.venvs/aletheia-gpu/bin/python3` ran `test_stage3_kernels_cpu.py` with `-I -B`, `-I -O -B` and `-I -B -W error`.
- All three exited 0 with identical stdout. Six Python files, zero bare assertions.
- `CPU_RESULTS.json` SHA-256 `c154d32409f642779dccf9b63402be5abfbdebc238876baf45d17af5a06bc6b6`.
- FP64 recurrence, WY, JIT equations and adjoints passed at 1e−12. Peak parity error ≤2.274e−13.
- All 32 finite differences passed, peak ≤2.472e−13. Compiled Inductor forward/backward ≤5.774e−15.
- Offline sm_86 builds passed for both HD directions and four sparse kernels. Tested HD specializations had zero spills.
- Native BF16 gather ran in the CPU interpreter. 100 seeds plus edge/long fixtures, 0/112 bound violations, 57 heads pruned.
- FP64 maximum sparse error ≤1.304e−6. All 112 coordinate argmaxes were certified in FP64.
- BF16 matched 112/112. The full test arithmetic budget certified 87/112 by margin. Vocabulary preservation remains open.
- Synthetic history skips were 3,053/4,096, 11,324/16,384 and 20,533/32,768. Trained-arm rates remain open.
- Conditional model predicts 2.025 algorithmic TFLOP/s and 3.521×/4.798× vs five dense layers at 16K/32K.
- Holding the 4K ratio fixed caps the modeled gain at 3.439× for 50% token skip and 85% gather efficiency.
- See [design and proofs](KERNEL_DESIGN_AND_PROOFS.md) for assumptions, numerical limits and live checks.
- `sha256sum --check SHA256SUMS` covers this package. The companion `harness/` is separately maintained.
