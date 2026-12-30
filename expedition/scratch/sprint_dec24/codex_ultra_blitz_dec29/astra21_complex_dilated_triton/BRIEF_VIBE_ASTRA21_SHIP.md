# Ship ASTRA-21 Complex/Spinor Dilated Scan Study to Moissanite-Labs/kernels

**Target Repo:** `Moissanite-Labs/kernels`
**Source Dir:** `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra21_complex_dilated_triton`
**Stage Dir (MUST use this, NEVER `/tmp`):** `$HOME/.cache/pr_stage/astra21_kernels_ship`
**Receipt to write:** `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra21_complex_dilated_triton/ASTRA21_KERNELS_PR_SHIP_RECEIPT.md`

## Step-by-Step Requirements (Zero Shortcuts)
1. **Read `apros` skill FIRST:** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` so all prose matches Raz's voice and passes `verify_apros_gate.py --dupes --strict` (`0` failures, `0` warnings).
2. **Clone `Moissanite-Labs/kernels` into `$HOME/.cache/pr_stage/astra21_kernels_ship/kernels`:**
   - Create branch `feat/complex-spinor-dilated-scan` from `origin/main`.
   - Check existing layout under `studies/` (including PR #92 `studies/triton-causal-dilated-solve/` style) so our new folder `studies/complex-spinor-dilated-scan/` follows repo conventions cleanly.
3. **Select & Stage Clean Self-Contained Deliverables (WEIGHTS=0, zero huge bloat):**
   - Inspect all files in source dir and inspect `verify_astra21_audit.py` + `mutations.py` to see EXACTLY which data files are required for standalone CPU verification, `3x R4` parity, and the full `274/274` negative-control mutation suite (`PREREGISTRATION.json`, `triton_complex_dilated_scan.py`, `experiment.py`, `numerical.py`, `verify_astra21_audit.py`, `mutations.py`, `NUM.json`, `CPU_REPLAY.json`, `E_WIKI.csv`, `E_OSC.csv`, `DECODE.csv`, `VERDICTS.json`, `R4.json`, etc. — EXCLUDE logs `*.log`, `BRIEF_*.md`, raw `.npz` if huge or gzip if needed; keep total staged study compact and 100% self-contained so `verify_astra21_audit.py` + `mutations.py` pass out-of-the-box with ZERO missing files!).
   - **Check `verify_astra21_audit.py` & `mutations.py`:** If any script references files we excluded (like `WIKI.json` or `JOINT.json` or `initial_numeric/`), either include those compact JSONs (gzipped if > 2 MB — ONLY if code reads them, or keep required files untouched so SHA-256 checks inside `verify_astra21_audit.py` pass 100% untouched!). Do NOT break any internal SHA-256 cross-check! Check file sizes first (`du -sh *`).
   - Create clean `README.md` and `REPORT.md` (sanitized from `ASTRA21_GPU_REPORT.md`):
     * Strip ALL internal IDs (`ASTRA-21`, `ASTRA-18`, `ASTRA-16`, `LPI-*`, `SOP-*`, `Track S*`, `EXP-*`, `KG-*`, `CS-*`, `AUDIT-*`), ALL `/home/<user>` paths, ALL model/vendor/CLI names, ALL `@`-mentions, ALL em dashes (`—`/`–`).
     * Preserve EVERY honest verdict and number: TwoSum+FMA compensated spill-free complex Triton scan (`297` compiled variants, `0` spills, `0` shared bytes, forward `3.53e-7`, VJP `4.36e-7`, ring parity `3.34e-6`), `15/15` WikiText-2 test NLL wins (`-0.1020` to `-0.2526` nats/byte across `T=64..1024`), `T=1024` decode speedup (`1.547` vs `1.662 ms/byte`, `17.36` vs `16.92 tok/J`, `22,016 B` vs `2,160,640 B` cache = `98.1x` smaller), `T=1024` Hybrid training lead (`6.58` vs `7.81 ms/step`, `9,081` vs `7,594 tok/J`), `mod-32` `8x` length extrapolation (`765/768` R and `764/768` C vs `0/768` Flash SDPA+RoPE), AND explicit **FAIL** on overall all-length speed/energy dominance (Flash SDPA faster at `T <= 512`) and unique complex oscillator gate!
     * Gate `README.md` and `REPORT.md` with `verify_apros_gate.py --dupes --strict` (`0` failures, `0` warnings on `README.md`; `0` failures on `REPORT.md`, and `0` warnings if feasible).
   - Scan ALL staged `.py` and `.md` files for zero `/home/<user>` paths, zero bare `assert`s, zero internal IDs, zero model/vendor names, zero secrets, `WEIGHTS=0`.
   - Generate `SHA256SUMS` covering all staged files (excluding `SHA256SUMS` itself) and verify `sha256sum -c SHA256SUMS` passes 100%.
4. **Verify `3x R4` Parity + Mutations in Stage (CPU ONLY, `CUDA_VISIBLE_DEVICES=""`):**
   - Run `verify_astra21_audit.py` (and `mutations.py` if separate) under `-I -B`, `-I -O -B`, `-I -B -W error` — confirm exit 0, empty stderr, byte-identical stdout, and `274/274` mutations killed (`0` survivors).
5. **Commit, Push, Open PR, and Fresh-Clone Verify:**
   - Commit cleanly on `feat/complex-spinor-dilated-scan`.
   - Push via standalone `git push -u origin feat/complex-spinor-dilated-scan` (no chained operators).
   - Draft `PR_BODY.md` following `apros` (ending with `Posted via an automated research workflow on behalf of ahrazzle.`), verify `verify_apros_gate.py --dupes --strict PR_BODY.md` is `0/0`.
   - Open PR on `Moissanite-Labs/kernels` via `gh pr create`.
   - Immediately re-fetch live PR body (`gh pr view <num> -R Moissanite-Labs/kernels --json body --jq .body > live_pr_body.md`) and verify `verify_apros_gate.py --dupes --strict live_pr_body.md` is `0/0`!
   - Fresh-clone the pushed branch into `$HOME/.cache/pr_stage/astra21_kernels_ship/fresh_verify/`, verify `sha256sum -c SHA256SUMS`, AND re-run `3x R4` parity + mutations in the fresh clone!
6. **Cleanup & Receipt:**
   - Delete `$HOME/.cache/pr_stage/astra21_kernels_ship/` completely and verify deletion.
   - Write `ASTRA21_KERNELS_PR_SHIP_RECEIPT.md` with PR URL, commit SHA, branch, file count, `SHA256SUMS` pass count, fresh-clone `3x R4` SHA-256, mutation kill count (`274/274`), `apros` verdicts (`README.md`, `REPORT.md`, staged & live PR body), and stage cleanup confirmation.
