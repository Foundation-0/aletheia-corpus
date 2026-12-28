You are shipping a verified, audited real-silicon GPU study (SM 86 packed 4-bit Scalar-4 / W80 / LUT-4 CUDA kernels beating FP16 cuBLAS at B=1..4 on RTX 3080, 12-matrix Qwen attention fidelity comparison, and 5-seed TRIAD-GAUGE `O(d)` cartridge alignment + ClockGate `0/71680` flip stopping) as a clean pull request to `Moissanite-Labs/kernels`.

Source deliverable directory:
  [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike2_sm86_fast_lut4_and_triad/deliverable
Blinded Audit Verdict (READ THIS COMPLETELY FIRST — especially Gate 1 items 1-3 and Gate 6 ALL high & medium `cpp/int-overflow` sites!):
  [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike2_sm86_fast_lut4_and_triad/AUDIT_FLASH_GPU_STRIKE2_VERDICT.md

Target repository: `Moissanite-Labs/kernels`
Target branch: `feat/sm86-packed-lut4-and-triad-gauge`
Target subdirectory: `experiments/sm86_packed_lut4_and_triad_gauge/`

### Mandatory Steps (CPU-ONLY! Do NOT run GPU workloads — another GPU run is active on the RTX 3080!)
1. Clone fresh `Moissanite-Labs/kernels` into `/tmp/kernels_pr95_sm86_lut4_triad`, checkout `-b feat/sm86-packed-lut4-and-triad-gauge` from `main`.
2. Copy ONLY `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike2_sm86_fast_lut4_and_triad/deliverable/*` into `experiments/sm86_packed_lut4_and_triad_gauge/`. (NEVER copy parent-dir logs, prompts, `GPU_STRIKE2_RECEIPT.md`, `SOP27_WHY_PEEL_*.md`, or `AUDIT_FLASH_*.md`!).
3. **Apply ALL Audit Remediations in the PR Copy ONLY (never touch source!):**
   - **Gate 1 items 1–3:**
     1. `reproduce.sh`: replace any personal `$HOME/.venvs/...` or `$HOME/.gemini/config/plugins/...` paths / personal guard script names with clean generic environment-variable overrides (`PYTHON_BIN="${PYTHON_BIN:-python3}"`, optional `EXEC_WRAPPER="${EXEC_WRAPPER:-}"`) — ZERO `$HOME/.gemini` or internal codenames!
     2. `runtime.py:86`: rename any internal-codename environment variable to a neutral name (e.g., `KERNEL_BENCH_GUARD` or `EXEC_GUARD_ACTIVE`) consistently wherever referenced inside the PR copy.
     3. `weights.py:12-16`: parameterize cache lookup via `HF_HUB_CACHE` / `HF_HOME` / `MODEL_CACHE_DIR` (standard Hugging Face env vars, with `os.path.expanduser("~/.cache/huggingface/hub")` fallback — ZERO hardcoded `/home/<user>` paths or personal directories!).
     - NOTE on Gate 1 item 4: Public hardware, framework, and benchmark model names (NVIDIA RTX 3080, SM 86, CUDA, cuBLAS, NVML, PyTorch, Qwen) are standard scientific benchmark disclosures and MUST be kept accurate in the public PR (never mention AI assistant/LLM-agent names or internal campaign IDs like `LOCAL*`, `GPU_STRIKE*`, `LPI-*`, `SOP-*`, `CS-*`, `Track S*`, `EXP-Q*`, `sprint_dec`!).
   - **Gate 6 (PROACTIVE CODEQL `cpp/int-overflow` FIXES — CRITICAL FOR 1st-RUN CODEQL GREEN!):**
     Read ALL 4 high-severity, 6 medium-severity, and 3 low-severity sites listed in Gate 6 of `AUDIT_FLASH_GPU_STRIKE2_VERDICT.md` and fix EVERY SINGLE ONE cleanly in the PR copy (`sm86_spheremap_v4_fast.cu`, `src/cpp/*.hpp`, `src/cuda/*.cuh`, `src/cuda/bench.cu`, `tests/*.cpp`, etc.) by widening index/stride/byte arithmetic to `std::size_t` / `uint64_t`!
4. **CPU-Only Re-Verification & Refresh `SHA256SUMS`:**
   - STRICT `CUDA_VISIBLE_DEVICES=""` `PYTHONDONTWRITEBYTECODE=1` `OMP_NUM_THREADS=2`!
   - Compile and run the CPU C++ tests (`tests/check.cpp`, `tests/parity.cpp`) into `/tmp/pr95_cpp_bin/` with `g++ -O3 -Wall -Wextra -Werror` (fix any compiler warning if encountered!), verify exit 0, and DELETE `/tmp/pr95_cpp_bin/`!
   - Also syntax-check the CUDA `.cu` files cleanly with `nvcc -arch=sm_86 -c` into `/tmp/pr95_cpp_bin/` (does NOT touch GPU!) if `nvcc` is available, confirming zero syntax/type errors after our `size_t` fixes, then DELETE `/tmp/pr95_cpp_bin/`!
   - Run `verify.py` (and confirm 0 bare `assert`s via AST scan across all `.py` files!) under `-I -B`, `-I -O -B`, and `-I -B -W error`.
   - Regenerate `SHA256SUMS` inside `experiments/sm86_packed_lut4_and_triad_gauge/` covering all tracked files except `SHA256SUMS` itself, and verify `sha256sum -c SHA256SUMS` is 100% OK.
   - Check if `Moissanite-Labs/kernels` has an index file (`README.md` or `experiments/README.md`) checked by CI (inspect recent PR `#67` or repo workflows under `.github/workflows/`!) and update it cleanly if required!
5. **Strict Hygiene, Privacy & `apros` Gate:**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` briefly.
   - Grep every staged file in `experiments/sm86_packed_lut4_and_triad_gauge/` (case-insensitive) for `/home/`, `aletheia`, `gpu_strike`, `local4`, `local5`, `lpi-`, `sop-`, `exp-q`, `sprint_dec`, `co-authored-by`, `claude`, `codex`, `gemini`, `mistral`, `opus`, `astra` -> MUST be **0 matches**!
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on `README.md`, `BENCHMARK.md`, AND `/tmp/pr95_body.md` (`0 failures, 0 warnings`!).
   - Include once-per-thread footer at the bottom of `/tmp/pr95_body.md`:
     `> Automated posting by agentic team with human oversight.`
   - Candidly report ALL wins AND ALL 6 falsifications (dense FP32 pointwise gate 70/150, universal 1.8x B1 / 1x B4 failure for LUT-4/W80, fit8/fit16 falsified, fit32 probe-budget falsified, NVML laptop board-power disclaimer, logical step savings != wall time)!
6. **Git Archive Verification, Commit, Push, Open PR & Poll CI:**
   - Commit with author `shahid arifuddin <shahid@askaconsult.com>` and ZERO `Co-Authored-By` trailers.
   - Verify `git archive HEAD experiments/sm86_packed_lut4_and_triad_gauge | tar -x -C /tmp/pr95_archive_check` -> `sha256sum -c SHA256SUMS` passes 100% and ZERO binaries / `.o` / `.cubin` / `.pyc` / `__pycache__` / weight files!
   - Push `feat/sm86-packed-lut4-and-triad-gauge` to `origin` and open PR on `Moissanite-Labs/kernels` via `gh pr create --body-file /tmp/pr95_body.md`.
   - Fetch live PR body (`gh pr view <num> --json body -q .body > /tmp/pr95_live.md`) and verify `verify_apros_gate.py /tmp/pr95_live.md --dupes --strict` (`0/0`!).
   - Poll `gh pr checks <num>` (bounded up to 300s, every 20s) until all checks including CodeQL go GREEN; if anything fails, inspect and fix cleanly!
7. **Cleanup & Receipt:**
   - Remove `/tmp/kernels_pr95_sm86_lut4_triad`, `/tmp/pr95_archive_check`, `/tmp/pr95_cpp_bin`, `/tmp/pr95_body.md`, `/tmp/pr95_live.md`.
   - Write concise receipt to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike2_sm86_fast_lut4_and_triad/NANO_SHIP_GPU_STRIKE2_RECEIPT.md`
     with PR URL, commit SHA, `git archive` `SHA256SUMS` count, Gate-1 & Gate-6 CodeQL fixes, live `apros` gate result, and final `gh pr checks` table.
