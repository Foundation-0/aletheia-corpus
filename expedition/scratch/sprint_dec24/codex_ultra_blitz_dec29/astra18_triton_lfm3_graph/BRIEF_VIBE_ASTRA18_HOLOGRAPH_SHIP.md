# PR Shipping Task — Live `LiquidAI/LFM3-1.7B` + `HoloGraph-Router` Certified Deterministic Routing Study (`Moissanite-Labs/weft-loom`)

## Objective
Package and open a clean, honest, standalone, zero-host-dependency PR to **`Moissanite-Labs/weft-loom`** under `studies/holograph-router-lfm3-live/` containing the verified live-backbone `HoloGraph-Router` deterministic structured-reasoning layer, independent certificate verifier, fixture generator, 512-payload fuzzing suite, and NVML telemetry tables from:

`$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra18_triton_lfm3_graph/`

**CRITICAL CONSTRAINTS:**
- Work purely on CPU (`CUDA_VISIBLE_DEVICES=""`). Do NOT touch GPU or Lean. ZERO model weights (`WEIGHTS=0`).
- Stage clone strictly inside `$HOME/.cache/pr_stage/astra18_holograph_ship/` (NEVER `/tmp`). Delete `$HOME/.cache/pr_stage/astra18_holograph_ship/` completely AFTER fresh-clone verification and live PR body re-fetch pass!
- **ZERO host-coupled tampering:** Do NOT edit any sealed host preregistration JSON hash! Ship a clean zero-host-dependency standalone package (`router.py`, `certificates.py`, `fixtures.py`, `E3.csv`, `POWER.csv`, `VERDICTS.json` [E3 slice or clean JSON], standalone `verify_holograph.py` with ZERO bare `assert`s and ZERO GPU/PyTorch/HuggingFace requirement for offline verification, `README.md`, `REPORT.md`, `SHA256SUMS`). Cite the original host preregistration SHA-256 (`973a49793203341ffda38835990cb7f6fdaf7a774ed5de4a0dad3e86af4c270e`) honestly as provenance in `REPORT.md`.
- **Mandatory `apros` Gate (`SOP-24`):** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` FIRST! Write `README.md`, `REPORT.md`, and the PR body in Raz's crisp, honest technical voice. Verify ALL of them with:
  `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict <file>` -> **0/0 findings**!
  Zero em dashes (`—`), zero `@`-mentions, zero internal IDs (`ASTRA-16`, `ASTRA-18`, `LPI-*`, `SOP-*`, `EXP-Q*`, `Track S*`, `CS-*`, `KG-*`), zero `/home/<user>` paths, zero model/vendor/CLI names (`codex`, `astra`, `opus`, `claude`, `gpt`, `gemini`, `mistral`, `vibe`, `aletheia`), `WEIGHTS=0`. End the PR body with:
  `Posted via an automated research workflow on behalf of ahrazzle.`

## What to Include & Verify
1. Inspect `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra18_triton_lfm3_graph/` (`ASTRA18_GPU_REPORT.md`, `router.py`, `certificates.py`, `fixtures.py`, `audit_graph.py`, `E3.csv`, `E3.json`, `POWER.csv`) and `Moissanite-Labs/weft-loom` existing `studies/` layout.
2. Copy clean zero-host-dependency versions of `router.py`, `certificates.py`, `fixtures.py`, plus `E3.csv` and E3 summary telemetry (`POWER_E3.csv` / `E3_SUMMARY.json` — verify ZERO `/home/` paths, ZERO forbidden IDs, ZERO bare `assert`s).
3. Write a standalone pure-Python-stdlib `verify_holograph.py` (ZERO GPU/PyTorch/network dependency, ZERO bare `assert`s) that:
   - Regenerates all 280 distinct instances × 4 renderings = **1,120 typed structured queries** (Reachability, Weighted Shortest Path, Directed Cycle, $S_4$ Group Composition across depths 4, 8, 16, 32, 64) and runs `router.py` + independent `certificates.py` verification on every single one (`1,120/1,120` verified, `0/840` serialization flips, `560/560` contrast pairs).
   - Executes all **512 distinct fuzzing payloads** across 16 adversarial families (confirming all 448 malformed/embedded-header/NUL/bad-UTF-8 inputs cleanly pass through unintercepted and all 64 valid edge/loop inputs emit valid certificates with zero exceptions).
   - Reconciles `E3.csv` and NVML power metrics (honestly reporting exact GPU-board-only scope of the `5,687x` structured-query ratio, `-0.173%` pooled pure-text overhead across `177,664,000` bitwise-identical BF16 logits, `275/1,120` base-model accuracy with 524 format failures under the 12-token greedy two-shot budget).
   - Runs at least **80 independent adversarial mutations** (corrupting path/cut witnesses, Bellman-Ford potentials, topological orders, $S_4$ images, serialization invariance, fuzzing bypasses, CSV tallies) with **100% kill rate (0 survivors)**.
4. Run `3x R4` parity on `verify_holograph.py` (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) -> byte-identical outputs + SHA-256.
5. Generate `SHA256SUMS` and run full leak/hygiene scan (`0` `/home/`, `0` forbidden IDs, `0` vendor/model/CLI names, `0` bare `assert`s, `WEIGHTS=0`, `apros 0/0`).
6. Create branch `feat/holograph-router-lfm3-live` in `$HOME/.cache/pr_stage/astra18_holograph_ship/weft-loom`, commit cleanly, push, and open a Ready (non-draft) PR on `Moissanite-Labs/weft-loom` with an `apros 0/0` PR body (honestly noting both the `1,120/1,120` / `512/512` / `-0.173%` passes AND the explicit scope boundaries: 12-token greedy grammar budget and GPU-board-only energy ratio excluding CPU power).
7. **Fresh-Clone & Live-Body Verification:**
   - Fresh clone pushed branch inside `$HOME/.cache/pr_stage/astra18_holograph_ship/fresh_verify/`, verify `sha256sum -c SHA256SUMS` and `3x R4` parity on `verify_holograph.py`.
   - Re-fetch live PR body via `gh pr view <num> -R Moissanite-Labs/weft-loom --json body --jq .body` and confirm `verify_apros_gate.py --dupes --strict` returns **0/0 findings**.
   - Delete `$HOME/.cache/pr_stage/astra18_holograph_ship/` completely (`rm -rf`) and confirm deletion.

## Deliverable
Write `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra18_triton_lfm3_graph/ASTRA18_HOLOGRAPH_PR_SHIP_RECEIPT.md` (`<= 40` lines) with PR URL, commit SHA, file count, `SHA256SUMS` pass count, `3x R4` SHA-256, mutation kill count, `apros 0/0` confirmation, and stage-dir deletion confirmation.
