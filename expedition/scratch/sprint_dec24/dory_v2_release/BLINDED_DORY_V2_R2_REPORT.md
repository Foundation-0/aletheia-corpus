All files reviewed end-to-end and cross-checked programmatically. Summary of the audit findings:

**1. Chunked FP64 SQNR (`quant_core.py:280-330`)** — `_sqnr_chunks` handles non-divisible last chunks via slicing, recurses per-row for wide non-contiguous views, and row-blocks strided inputs before casting (no full-tensor copy). `_sqnr_sums` accumulates FP64 sums chunk-wise; `compute_sqnr_db` caps `chunk_elems` at 1,048,576 (8 MiB per FP64 temporary; ~24 MiB transient peak with the diff temp — bounded and irrelevant vs. the 3 GiB full-tensor cast it replaces). Zero-error floor (`max(err_sq, 1e-30)` → 300 dB), zero-signal `ValueError`, and NaN propagation are preserved and pinned by the CPU test.

**2. Row-chunked quantization (`_quantize_blocks`, `quant_core.py:333-367`)** — column splits land on multiples of `group_size` (1,048,576 = 64×16384), so no group or H_64 block ever straddles a chunk; per-group scales/indices, low-nibble packing offsets (`c0//2`), and scale indexing (`c0//64`) are exact; per-block SQNR energies are summed. Test gate proves bit-exact codes/scales and <1e-12 dB drift vs. full-matrix reference across the 8193-row partial-final-chunk case.

**3. VRAM & teardown (`quantize_dory_v2_release.py:560-640`)** — source weights stay on CPU; only ≤1M-element FP32 blocks hit the GPU; outputs land on `w.device` (CPU); explicit `del`, `gc.collect()`, `_cuda_clearCublasWorkspaces()`, `empty_cache()`, and a `memory_allocated == 0` require before `save_file`. Well inside 8 GiB.

**4. Integrity** — zero bare `assert` in all 5 files (AST gate + my scan); `WEIGHTS=0` guard in both `validate_staging_dir` and the shell `case` guard; ANE Q15.16 RNA exact-Q certifier with CE1–CE4; H_64 involution + low-nibble-first packing gate; `run_dory_v2_release_gpu.sh` invokes `host_resource_guard.py --exec --pool heavy --require-gpu-idle`, exports `TRITON_DEFAULT_FP_FUSION=1`, runs CPU preflight with `CUDA_VISIBLE_DEVICES=""`, and traps post-exit VRAM < 50 MiB.

VERDICT: PASS