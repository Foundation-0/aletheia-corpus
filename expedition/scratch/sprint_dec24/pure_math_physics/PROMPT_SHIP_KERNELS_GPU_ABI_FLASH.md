You are an autonomous Mistral 5 Flash PR Fast-Shipper.
Target repo: `Moissanite-Labs/kernels`
Branch: `studies/hybrid-inference-sm89-kernel-abi`
Folder in repo: `studies/hybrid-inference-sm89-kernel-abi/`
Source sealed directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec31_openai_math_ns/astra_hybrid_inference_gpu_kernel`
Receipt output path: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_KERNELS_GPU_ABI_PR_RECEIPT.md`

Steps:
1. Inspect `SHA256SUMS.txt` and `HYBRID_KERNEL_RECEIPT.md` in the source directory.
2. Fresh-clone `Moissanite-Labs/kernels` into `/tmp/ship_kernels_gpu_abi` (`gh repo clone Moissanite-Labs/kernels /tmp/ship_kernels_gpu_abi -- --depth=1`), create branch `studies/hybrid-inference-sm89-kernel-abi` from `main`.
3. Copy all deliverables listed in `SHA256SUMS.txt` (`HYBRID_INFERENCE_KERNEL_SPEC.md`, `hybrid_inference_kernels.py`, `verify_hybrid_kernel_abi.py`, `RECURSIVE_WHY_PEEL_HYBRID_KERNEL.md`, `HYBRID_KERNEL_RECEIPT.md` — DO NOT copy `PROMPT_*` or `*.log`) into `studies/hybrid-inference-sm89-kernel-abi/`.
4. Test `verify_hybrid_kernel_abi.py` AND `python3 -I -B hybrid_inference_kernels.py --mode cpu-verify` standalone inside the cloned directory (`CUDA_VISIBLE_DEVICES=""`). If `verify_hybrid_kernel_abi.py` references any upstream path outside the cloned directory, patch ONLY that path check cleanly so it skips missing external-repo paths gracefully while running 100% of bit-exact ECC (`640/640`, `204,480/204,480`), `160/160` undo-bit corruption vetoes, `65,536` graph lookups, `4,835` guard reports, and `8` expansion widths standalone!
5. Write a concise `README.md` in Raz's voice (`apros`: British spelling, zero em/en dashes, zero internal campaign IDs, zero model/vendor/CLI names, zero `/home/` paths; explicit `NO_FORCED_LINK` noting that GPU benchmarks are unrun pending dedicated hardware execution and all verified results are exact CPU bit-parity).
6. Scrub ALL `.md` files of em/en dashes (`—`/`–`), `/home/` paths, internal IDs, or model/vendor names (retain NVIDIA SM_89 / RTX 4060 / CUDA / Triton / PyTorch as technical hardware/framework target names only).
7. Verify `verify_hybrid_kernel_abi.py` across all 3 R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`): RC=0, byte-identical stdout, `0 B` stderr, `PYCACHE=0`. Regenerate `SHA256SUMS.txt` (all staged files except itself) and confirm `sha256sum -c SHA256SUMS.txt` PASS 100%.
8. Run `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on all `.md` files + `/tmp/pr_body_gpu_abi.md` (0 failures, 0 warnings). Grep-verify 0 `/home/` paths, 0 em/en dashes, 0 campaign IDs.
9. Commit, push, open PR on `Moissanite-Labs/kernels`, re-verify live PR body with `verify_apros_gate.py --dupes --strict`, delete `/tmp/ship_kernels_gpu_abi` & `/tmp/pr_body_gpu_abi.md`, and write `<= 20L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_KERNELS_GPU_ABI_PR_RECEIPT.md`.
