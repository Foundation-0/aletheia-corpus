# NANO SHIP Receipt: PR #100 deliverable to Moissanite-Labs/kernels

## PR identity

* **Requested label:** PR #100 (working name from the dispatch)
* **Actual PR number:** #69 (next available number; max existing PR was #68)
* **URL:** https://github.com/Moissanite-Labs/kernels/pull/69
* **Branch:** `feat/sm86-lut4-v2-real-llm-and-gauge` from `origin/main`
* **Commit SHA:** `bb632d68558014b473de08739d5ac84ce7bb77b8`
* **Git author:** shahid arifuddin <shahid@askaconsult.com> (no Co-Authored-By trailer)
* **Path in repo:** `experiments/sm86_lut4_v2_real_llm_and_gauge/`

## Remediations applied (from AUDIT_FLASH_GPU_STRIKE3_VERDICT.md)

* Gate 1: `SMALL_CACHE` -> `SMALL_CKPT_DIR` in `src/decoder.py:203` and `src/states.py:119`; `LARGE_CACHE` -> `LARGE_CKPT_DIR` in `src/audit.py:73`. Both variables documented in `README.md`. Zero remaining occurrences of `SMALL_CACHE`, `LARGE_CACHE`, `ALETHEIA_`, `/home/`, `GPU_STRIKE`, `sprint_dec` across the copied folder (grep sweep clean).
* Gate 6: explicit narrowing casts added at `src/project.cu:171` (`static_cast<unsigned>` grid), `src/project.cu:176` (`dim3` both args), `src/project.cu:199-201` (all six cuBLAS int params: m, n, k, lda, ldb, ldc), `src/fit.cu:98` (`static_cast<unsigned>` grid dim). Full sweep of all `.cu`/`.cpp` launch and API sites found no other 32-bit x 32-bit widening patterns.
* Compiler checks: `nvcc -c -std=c++17` clean on `project.cu`, `fit.cu`, `stalls.cpp`; `g++ -fsyntax-only` clean on `ordered.cpp`. All `.o` outputs written to `/tmp` and deleted; zero binaries in repo.
* Gate 4: AST scan over all `.py` files: 0 bare asserts. `reproduce_cpu.sh` run CPU-only (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`): exit 0 in all three modes (`-I -B`, `-I -O -B`, `-I -B -W error`).
* Gate 7: `verify_apros_gate.py --dupes --strict` on `README.md` and `BENCHMARK.md`: 0 failures, 0 warnings each.

## Archive and manifest verification

* `git archive HEAD experiments/sm86_lut4_v2_real_llm_and_gauge` extracts cleanly: 85 files, 0 binaries, 0 ELF objects, 0 `__pycache__`/`*.pyc`, WEIGHTS=0 (no `.safetensors`/`.bin`/`.pt`/`.pth`/`.gguf`/`.ckpt`).
* `SHA256SUMS` regenerated after all edits: 84 entries, `sha256sum -c SHA256SUMS` = 84/84 OK (100%).
* Only `deliverable/` content shipped; no working-tree files (`guard.sh`, `runner.py`, receipts, prompts, logs) included.

## PR body

* Drafted at `/tmp/pr100_body.md`, gate result 0/0 PASS (`--dupes --strict`).
* Live read-back via `gh pr view 69 --json body` matches the local file (trailing newline only); live gate result 0/0 PASS.
* Footer `> Automated posting by agentic team with human oversight.` appears exactly once.
* Honest falsifications included: eager lost 4/4, graph lost ~4% at B4, 220 GB/s target 2/5 shapes, NF4 won raw PPL while LUT-4 won KL, ClockGate 0/512 flips / 0% saved, TRIAD-GAUGE PR=2.776 / r99=894 / N*=1024 with 512-1024 interval unresolved, NVML board-power disclaimer.

## gh pr checks 69 (final, all green)

| Check | Result |
| --- | --- |
| Analyze (actions) | pass |
| Analyze (python) | pass |
| CodeQL | pass |
| cpu-build-and-hygiene | pass |
| verify-exact16-freivalds-secded (3.11) | pass |
| verify-exact16-freivalds-secded (3.12) | pass |
| verify-exact16-freivalds-secded (3.13) | pass |
| verify-had16-avx512-rht (3.11) | pass |
| verify-had16-avx512-rht (3.12) | pass |
| verify-had16-avx512-rht (3.13) | pass |
| verify-holosphere-receipts-and-abi (3.11) | pass |
| verify-holosphere-receipts-and-abi (3.12) | pass |
| verify-holosphere-receipts-and-abi (3.13) | pass |
| verify-monarch2-fwht-head (3.11) | pass |
| verify-monarch2-fwht-head (3.12) | pass |
| verify-monarch2-fwht-head (3.13) | pass |
| verify-sm120-nvfp4-fwht-sass (3.11) | pass |
| verify-sm120-nvfp4-fwht-sass (3.12) | pass |
| verify-sm120-nvfp4-fwht-sass (3.13) | pass |
| verify-smem-canary-folded-fwht (3.11) | pass |
| verify-smem-canary-folded-fwht (3.12) | pass |
| verify-smem-canary-folded-fwht (3.13) | pass |
| verify-v720-packet-lut (3.11) | pass |
| verify-v720-packet-lut (3.12) | pass |
| verify-v720-packet-lut (3.13) | pass |

25/25 checks pass, 0 failures. No fixes needed after push.

## Cleanup

* `/tmp/kernels_pr100_lut4_v2`, `/tmp/pr100_body.md`, `/tmp/archtest`, `/tmp/pr69_live_body.md`, `/tmp/pr69_checks.txt`, `/tmp/filelist.txt` deleted after 100% green.
* No file under the sprint working tree was modified except this receipt.
