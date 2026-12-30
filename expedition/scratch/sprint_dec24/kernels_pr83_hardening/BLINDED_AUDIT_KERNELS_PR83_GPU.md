# VERDICT: PASS
GPU: NVIDIA GeForce RTX 3080 Laptop GPU (nvidia-smi --query-gpu=name; torch.cuda.get_device_name(0) identical).
Isolated checkout: clone of repo_kernels main @ 869165e3929d94d318874d14a32ada1147cf18b0; git apply clean; git status -s -uall = exactly 4 files (.github/workflows/ci.yml, lut4_decode/gemma4_lut4.py, lut4_decode/runtime.py, tests/test_decode_fiber_invariance.py).
Guarded pytest (host_resource_guard.py --exec --min-mem-gib 10 --require-gpu-idle --wait-seconds 300 --timeout-seconds 240): 58 passed, 0 failed, 0 skipped = 30 CPU + 28 CUDA (2 runtimes x 2 tests x 7 batch sizes per device, plus 2 CPU-only tie tests).
Guarded GPU probe, affine relabel pi(i)=(5i+3) mod 16, m in {1,2,3,4,8,16,64}, Gaussian and custom codebooks: max_abs_diff = 0.0 for all 28 combinations across both lut4_decode/runtime.py and lut4_decode/gemma4_lut4.py (baseline and relabeled vs expected); fused CUDA path enforced for m<=4.
torch.cuda.memory_allocated() = 0 after torch.cuda.empty_cache().
Post-run nvidia-smi memory.used,utilization.gpu: 2 MiB, 0 % (< 50 MiB).
PR body claim alignment: GPU name exact; 30 CPU / 28 CUDA exact; 0.0 error exact for Gaussian and custom affine relabel; "Gaussian decode vs original kernel 0.0" not separately re-measured against base kernel (baseline vs expected = 0.0).
Cleanup: .audit_snap_gpu/ deleted (exists_after: False); input SHA-256s unchanged.
patch.diff SHA-256: 1c6d2be8f014e44265237a4d080827cdaf0e36dbf750757003827110d1c5bec9 (matches expected).
pr_body.md SHA-256: 22d3095fcc1fdbaaae4d080e0e0cf482c5635c73c6bfcb78fb767bd73f730c6e (matches expected).
