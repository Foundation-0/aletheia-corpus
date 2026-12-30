# Prepare `Moissanite-Labs/kernels` Hardening PR (`#83`): Fix Fused-PTX `m <= 4` LUT-Omission Defect + `S_16` Decode-Fiber Invariance & Hadamard-Cancellation Regression Suite

## Background (Primary Evidence)
Read first (DO NOT guess line numbers or behavior):
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_enuminous/INBOUND_DECODE_FIBER_LINEAGE_REPORT.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_enuminous/SOP27_WHY_PEEL_DECODE_FIBER_LINEAGE.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_enuminous/inbound_upgrades/test_decode_fiber_invariance.py`

Locate the local working copy of `Moissanite-Labs/kernels` (check `[REDACTED_SECRET:unix_home_path]/Projects/silikernels` or `[REDACTED_SECRET:unix_home_path]/Projects/expedition/work/` or `gh repo clone Moissanite-Labs/kernels` into a clean task-local clone `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/kernels_pr83_hardening/repo_kernels` — NEVER dirty an unrelated working tree; prefer a fresh clone of `Moissanite-Labs/kernels` `main` inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/kernels_pr83_hardening/repo_kernels` so the diff is 100% clean against upstream `main`!).

## Exact Engineering Goal
1. Inspect `main` of `Moissanite-Labs/kernels` (especially `S20/runtime.py` around line 73, `S20/lut4.py` around lines 48–80, `gemma4_lut4.py` around lines 52–70, and existing tests / CI workflows!).
2. **Fix the Fused-PTX `1 <= m <= 4` LUT-Omission Defect:**
   - Today, the fused decode path for `1 <= m <= 4` in `runtime.py` / `gemma4_lut4.py` hardcodes Gaussian `prmt` centroids without passing `LUT`, silently producing completely wrong outputs (`16/16` relabeled outputs wrong, max abs error `207/64`) whenever a non-Gaussian or relabeled custom 16-entry `LUT` is supplied!
   - Fix BOTH paths cleanly (preserving exact bit-identical speed/behavior on standard Gaussian LUTs!):
     - Either dispatch `m <= 4` with non-Gaussian / custom `LUT` through the LUT-aware Triton/CUDA kernel (`S20/lut4.py`'s `tl.load(LUT + (byte & 15))` or equivalent passing `LUT` pointer), AND/OR enforce a **fail-closed Gaussian centroid check** (`exact match to Gaussian LUT` required before entering the hardcoded `prmt` fast path; any custom or permuted `LUT` routes cleanly to the LUT-aware kernel with exact `S_16` fiber invariance!).
     - Ensure `S_16` relabeling invariance holds **bit-for-bit (`max_abs_diff == 0.0`)** for arbitrary permutations `π ∈ S_16` (including `π(i) = (5i + 3) mod 16`) across `m ∈ {1, 2, 3, 4, 8, 16, 64}` AND arbitrary non-Gaussian custom 16-entry LUTs!
     - Do NOT regress throughput or numerical parity on the standard Gaussian LUT fast path (`max_abs_diff == 0.0` vs pre-patch Gaussian baseline!).
3. **Add Clean Regression Test Suite (CPU + GPU):**
   - Port & tighten the regression tests cleanly into the repo's existing test directory:
     1. Exact `S_16` decode-fiber relabeling invariance (`π(i) = (5i + 3) mod 16`, plus random permutations, plus custom non-Gaussian LUTs) across BOTH `m ∈ {1, 2, 3, 4}` (the previously broken fused-PTX regime!) and `m >= 8` — both CPU reference AND real GPU execution (`pytest.mark.skipif(not torch.cuda.is_available(), ...)` so GitHub Actions CPU CI passes cleanly!).
     2. Hadamard-cancellation exact-zero witness test (`H([8,8,0^62])/8` and `sloane_had16` pair cancellation) documenting/testing exact tie-handling behavior on zero-free symmetric LUTs without breaking existing contracts.
     3. Verify ZERO bare `assert`s in production code (standard `assert` inside `pytest` tests is fine if that matches repo convention, or explicit checks; check repo's existing test style and CI!).
4. **Real Hardware GPU Verification (STRICTLY Guarded!):**
   - Use `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3` wrapped in:
     `python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --min-mem-gib 10 --require-gpu-idle --timeout-seconds 300 -- ...`
   - Run the new GPU `m ∈ {1, 2, 3, 4, 8, 16}` custom-LUT & `S_16` relabeling parity tests AND the existing kernel test suite on the RTX 4060!
   - Verify BEFORE-vs-AFTER reproduction: confirm the bug fails BEFORE the fix (`max_abs_err ≈ 207/64` on custom/relabeled LUT at `m <= 4`) and passes AFTER (`max_abs_err == 0.0` bit-identical across all `m`, plus standard Gaussian LUT fast path `max_abs_diff == 0.0` vs pre-fix!).
   - Clean GPU teardown: `torch.cuda.empty_cache()`, verify `torch.cuda.memory_allocated() == 0` and final `nvidia-smi < 50 MiB`.
5. **Run Full Existing Repo Test Suite (CPU + GPU) & Package for Blinded Audit (DO NOT PUSH YET!):**
   - Run `pytest` on the entire repo (CPU mode `CUDA_VISIBLE_DEVICES=""` matching GitHub Actions CI + GPU mode on host).
   - Export clean patch `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/kernels_pr83_hardening/patch.diff` (`git diff main`) and verify `git apply --check` / `git apply -R --check` on a clean checkout.
   - Draft a crisp, `apros`-compliant PR body at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/kernels_pr83_hardening/pr_body.md` (ZERO em dashes, ZERO internal IDs `LPI-*`/`SOP-*`/`Track S*`/`EXP-Q*`/`CS-*`, ZERO `/home/` paths, honest attribution to the decode-fiber invariance test). Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/kernels_pr83_hardening/pr_body.md` -> MUST pass `0/0`!

## Output
Write a concise report (`<= 35 lines`) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/kernels_pr83_hardening/KERNELS_PR83_PREP_REPORT.md`
First line: `# VERDICT: READY_FOR_BLINDED_AUDIT` (or `BLOCKED` with reason).
Include:
- Upstream base commit SHA & exact touched files
- Before-fix vs After-fix `m <= 4` custom/relabeled LUT parity numbers on real GPU + Gaussian fast-path parity (`max_abs_diff`)
- Full CPU CI-mode + GPU test counts & exit codes
- Final `nvidia-smi` MiB, `patch.diff` SHA-256, `pr_body.md` SHA-256, and `apros 0/0` score.
