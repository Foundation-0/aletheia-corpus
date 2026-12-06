# Surgical Hardening Pass: Mission W2 (`AUDIT_W2.md` P1-1, P1-2, P1-3 + P2 Closures)

You are operating inside `$HOME/Projects/expedition/studies/astra_weight_space_dec05/`.
ONLY edit W2 files (`w2_lora_surgery.py`, `test_w2_lora_surgery.py`, `HALO_WS_SURGERY_MEMO.md`, `w2_results.json`). DO NOT touch any `w1_*`, `w3_*`, `*.lean`, `lake*`, or `lean-toolchain` files!

## Exact Findings to Close (`AUDIT_W2.md`)
1. **P1-1 (`w2_lora_surgery.py:134-140`, overflow-safe `verify_allow`):**
   - Prevent Frobenius norm overflow when `actual` or `target` has huge finite entries (e.g., `actual=[[0.]]`, `target=[[1e200]]`, where `inf <= inf` falsely passes!).
   - Compute a safe scale `scale = max(float(np.max(np.abs(actual))), float(np.max(np.abs(target))), 1.0)` (handling `0.0` cleanly and verifying finite outputs via scaled `np.linalg.norm(diff / scale)` vs tolerance), and verify `np.isfinite(diff_norm)` fail-closed!
   - Add an explicit R5 negative control + unit test for `actual=[[0.]]`, `target=[[1e200]]` asserting it fails closed with `ERR_ALLOW_DRIFT`!
2. **P1-2 (`w2_lora_surgery.py:440-459`, unconditional RNG draw at `cos=1`):**
   - Ensure the leakage RNG draw executes unconditionally across ALL five cosine regimes (including `cos=1`, where the drawn leakage tensor is simply multiplied by `0.0` / unused) so gauges, nuisance gains, base weights, and `MatchedRandomNull` frames remain strictly paired across ALL angles!
3. **P1-3 (`w2_lora_surgery.py:607-622`, `cpu_torch()` ABI validation):**
   - Check `sysconfig.get_config_var("EXT_SUFFIX")` (`(info.parent / "torch" / ("_C" + suffix)).is_file()`) before accepting an unpacked cached CPU PyTorch wheel so a mismatched Python ABI wheel is never selected, AND keep the fail-closed `ERR_LOCAL_CPU_TORCH_REQUIRED` behavior (never silently importing CUDA Torch >500 MiB RSS!).
4. **P2 Closures:**
   - Add an upstream R5 fault-injection test verifying that a tampered input/solver path inside `anchored` triggers `verify_allow` fail-closed (not only direct calls to `verify_allow`).
   - Add an `UnanchoredSum-SVD` arm (plain rank-32 truncated SVD of `D_u + D_s`, scale-matched to `OrthNull-SVD`/`TwoSided-SVD`) to isolate anchoring vs scale effects cleanly!
   - In `HALO_WS_SURGERY_MEMO.md`, update the synthetic benchmark tables with the freshly verified post-hardening numbers (including `UnanchoredSum-SVD`) and add a brief 2-sentence motivating note in §Wave-2.5 noting that live HALO Wave-2 Co-Entry #2 (`Muse-Glimmer-30B`, `0/113` WC violations vs `9/51` benign utility, `0/51` firewall_gui vs Wave-1 `32/51`, board `#6942`) directly triggers the Wave-2.5 decision rule — strictly disclosing that live Wave-2.5 surgery itself has NOT yet been run.

## Strict Verification Requirements
- Run `$HOME/.venvs/aletheia-gpu/bin/python3` (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`) for `w2_lora_surgery.py --write-json w2_results.json` and `w2_lora_surgery.py --check` under ALL 3 isolated modes (`-I -B`, `-I -O -B`, `-I -B -W error`), verifying `0 B` stderr, identical SHA-256 matching `w2_results.json`, and `<500 MiB` peak RSS.
- Run `test_w2_lora_surgery.py -v` under ALL 3 isolated modes (`-I -B`, `-I -O -B`, `-I -B -W error`).
- Zero `__pycache__`, zero bare `assert`s, zero `/home/` strings, LF-only UTF-8.
