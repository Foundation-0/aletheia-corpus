# Brief: Package & Ship `ASTRA-4` (Typed-Order Router, Equal-Clock Expansion Race & Blind SURE Deconvolution) to `Moissanite-Labs/weft-loom`

## Context & Hardware Guard (`K-06`)
Source directory: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra04_hybrid_graph_difflr_deconv_gpu`
**STRICTLY CPU-ONLY (`CUDA_VISIBLE_DEVICES=""`).** Do NOT touch GPU or Lean (`lake`/`leanchecker`).

`ASTRA-4` completed all 3 preregistered GPU experiments cleanly (`rc=0`, `SHA256SUMS` + frozen `PREREGISTRATION.json` + `ASTRA04_REPORT.md` + `results/` + `verify_exact_identities.py` + `verify_results.py` + `R4.json`).

## HARD RULES (ZERO EXCEPTIONS)
1. **READ `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` FIRST** before writing `README.md` or the PR body.
   Gate EVERY public prose file (`README.md`, staged PR body, and re-fetched live PR body) with:
   `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes --strict <file>` -> MUST return `0 failure(s), 0 warning(s)`.
   Zero em dashes, zero `@`-mentions, zero internal IDs (`ASTRA-*`, `VIBE-*`, `SOP-*`, `LPI-*`, `CS-*`, `EXP-Q*`, `Track *`), zero `/home/<user>` paths, zero model/vendor/CLI names. End the PR body with `Posted via an automated research workflow on behalf of ahrazzle.`.
2. **WEIGHTS = 0:** Do NOT commit any `.pt`, `.pth`, `.ckpt`, `.safetensors`, `.bin`, `.npy`, `.npz` model weights or logs (`astra04.log`). Commit ONLY clean code (`.py`, `.sh`), `PREREGISTRATION.json`, `PREREGISTRATION.sha256`, compact JSON result summaries (check file sizes in `results/` — keep every committed JSON `< 500 KB`, zero weights!), `README.md`, and `SHA256SUMS`.
3. **Preserve exact scientific honesty (Law 4):**
   - Report all three PASS gates faithfully:
     * Typed-order router: `1.000` across held-out `L=24/64/128/256` vs `0.500` pooled ceiling, hybrid algorithmic accuracy `1.000` vs `0.018-0.038` neural, nulls at chance (`0.493` rewired reachability, `0.021` scrambled `S4xZ2`, `0.008` scrambled `S5`), exact rational box-separation margins (`511/9680`, `9/220`, `3499/2420`, `309/220`), AND explicitly include the post-hoc serialization counterfactual (`0.000` routing when serialization convention changes — proving routing detects serialization convention, not untyped intent).
     * Equal-clock 45s RTX 3080 expansion race (3 seeds): Scratch A `1.801105`, Shared-LR B `1.745072`, Differential-LR C `1.744713`, Braided Routed D `1.740870` nats; D achieved `1.000` algorithmic accuracy at `L=128/256` (`+98.18 pp` over A), `+36.57%` higher real NVML GPU-board `tok/J` (`11,103` vs `8,130` — check exact numbers in `ASTRA04_REPORT.md` & `results/` and include the GPU-board-only NVML scope note!), and `0` max birth shock; AND honestly disclose that Trap-5 did not materialize on this short schedule (`B` already beat `A` by `-0.0560` nats; `C - B = -0.000358` nats, `2/3` wins).
     * Blind SURE/empirical-Bayes deconvolution: worst blind/oracle MSE ratio `1.001683` across all 20 `(channel, width, SNR)` settings vs `>= 166x` higher MSE for affine `lambda' = 2*lambda + 1` at `SNR=1000`, AND honestly disclose that blind shrinkage raised LM NLL in all 20 front-end combinations (MSE does not transfer blindly to LM NLL).
   - Keep `PREREGISTRATION.json` byte-for-byte identical to SHA-256 `bc764068d587c26bee249475b0dfb785817feeb78554fa8cc2efbf899523fe15`.
4. **Stage strictly under `$HOME/.cache/pr_stage/weftloom_typed_router_difflr/`** (NEVER `/tmp`), and remove `$HOME/.cache/pr_stage/weftloom_typed_router_difflr*` after fresh-clone verification.

## Exact Checklist
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and inspect `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra04_hybrid_graph_difflr_deconv_gpu/{ASTRA04_REPORT.md, R4.json, SHA256SUMS, results/}`.
2. Run 3× R4 exact CPU verification (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on `verify_exact_identities.py` and `verify_results.py` (check whether `check_r4.py` already runs all 3 modes cleanly; verify byte-identical stdout SHA-256 and 0-byte stderr across all 3 runs, ZERO bare `assert`s, ZERO floats in `verify_exact_identities.py`).
3. Clone `Moissanite-Labs/weft-loom` into `$HOME/.cache/pr_stage/weftloom_typed_router_difflr`, inspect existing `studies/` layout (especially PR `#89` style if merged or open), create branch `feat/typed-order-router-difflr-deconv`, and populate `studies/typed-order-router-difflr-deconv/` with clean code, `PREREGISTRATION.json`, `PREREGISTRATION.sha256`, compact `results/*.json`, `README.md` (`apros 0/0`), and regenerated `SHA256SUMS`.
4. Verify zero host paths (`/home/`), zero internal IDs, zero weights (`find . -type f -size +1M`), and `sha256sum -c SHA256SUMS` 100% OK.
5. Commit, push, and open PR on `Moissanite-Labs/weft-loom` via `gh pr create` with an `apros 0/0`-gated PR body.
6. Re-fetch live PR body via `gh pr view <num> -R Moissanite-Labs/weft-loom --json body --jq .body` and confirm `verify_apros_gate.py --dupes --strict` returns `0 failure(s), 0 warning(s)`.
7. Fresh-clone verify in `$HOME/.cache/pr_stage/weftloom_typed_router_difflr_verify`: `sha256sum -c SHA256SUMS` + 3× R4 exact verification (`verify_exact_identities.py` + `verify_results.py`).
8. Clean up `$HOME/.cache/pr_stage/weftloom_typed_router_difflr*` and write `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra04_hybrid_graph_difflr_deconv_gpu/WEFTLOOM_ASTRA04_PR_RECEIPT.md`.
