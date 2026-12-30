# Blinded Independent Host-GPU Audit (Gates 3 & 4): `Moissanite-Labs/kernels` Hardening PR

All non-GPU gates (clean apply/reverse, 3-mode R4 `py_compile`, zero bare asserts in production code, LUT-loading inspection, 30/30 CPU tests, `apros 0/0`, hygiene) already passed in isolated audit. Your task is to independently verify the real **CUDA / GPU hardware gates** on an isolated clean checkout of `patch.diff` without modifying any source files.

Inputs (READ-ONLY — NEVER edit):
- Local base repo: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/kernels_pr83_hardening/repo_kernels` (base `main`: `869165e3929d94d318874d14a32ada1147cf18b0`)
- Patch: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/kernels_pr83_hardening/patch.diff` (expected SHA-256 `1c6d2be8f014e44265237a4d080827cdaf0e36dbf750757003827110d1c5bec9`)
- PR body: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/kernels_pr83_hardening/pr_body.md` (expected SHA-256 `22d3095fcc1fdbaaae4d080e0e0cf482c5635c73c6bfcb78fb767bd73f730c6e`)

## Exact Steps
1. Verify SHA-256 of `patch.diff` and `pr_body.md` match the expected hashes above.
2. Create isolated clone `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/kernels_pr83_hardening/.audit_snap_gpu/repo` from `repo_kernels` branch `main` (`git clone --no-hardlinks --branch main`), verify `HEAD == 869165e3929d94d318874d14a32ada1147cf18b0`, apply `patch.diff` (`git apply`), and verify `git status -s` shows ONLY the 4 expected files.
3. Run the guarded real-GPU verification inside `.audit_snap_gpu/repo`:
   ```bash
   python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py \
     --exec --min-mem-gib 10 --require-gpu-idle --wait-seconds 300 --timeout-seconds 240 -- \
     [REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B -m pytest -v tests/test_decode_fiber_invariance.py
   ```
   Confirm ALL `30` CPU + `28` CUDA test cases pass (`58 passed, 0 failed, 0 skipped`) on the host GPU (`nvidia-smi --query-gpu=name --format=csv,noheader`)!
4. Run a short guarded GPU probe checking `torch.cuda.get_device_name(0)` and verifying that BOTH `lut4_decode/runtime.py` and `lut4_decode/gemma4_lut4.py` achieve `max_abs_diff == 0.0` for `m ∈ {1, 2, 3, 4, 8, 16, 64}` under affine relabeling `π(i) = (5i + 3) mod 16` on Gaussian AND custom codebooks, and `torch.cuda.memory_allocated() == 0` after `torch.cuda.empty_cache()`.
5. Check `nvidia-smi --query-gpu=memory.used,utilization.gpu --format=csv,noheader` after exit and confirm `< 50 MiB`.
6. Check `pr_body.md` claim alignment against measured GPU name (`RTX 3080 Laptop GPU`), exact CPU/CUDA pass counts (`30` CPU, `28` CUDA), and `0.0` error.
7. Delete `.audit_snap_gpu/` completely (`rm -rf`) and confirm `patch.diff` / `pr_body.md` SHA-256s unchanged.

## Output
Write a concise report (`<= 20 lines`) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/kernels_pr83_hardening/BLINDED_AUDIT_KERNELS_PR83_GPU.md`
First line MUST be `# VERDICT: PASS` or `# VERDICT: FAIL`. List GPU name, exact CPU/CUDA pytest counts, `max_abs_diff` values, post-run `nvidia-smi` MiB, claim alignment, and SHA-256s.
