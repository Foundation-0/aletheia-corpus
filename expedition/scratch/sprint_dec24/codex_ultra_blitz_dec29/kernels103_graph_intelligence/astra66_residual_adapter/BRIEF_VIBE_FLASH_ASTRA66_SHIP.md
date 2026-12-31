# Brief: VIBE-FLASH-ASTRA66-SHIP — Ship Self-Contained Dual-Holdout Residual-Adapter Study PR to `Moissanite-Labs/kernels`

## Mission
Package and ship the completed dual-holdout residual-adapter short-gate study from:
`$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/kernels103_graph_intelligence/astra66_residual_adapter/`
as a **100% self-contained, leak-free, fresh-clone-verified** Pull Request to `Moissanite-Labs/kernels` under:
`studies/kernels103-residual-adapter-dual-holdout/`
on branch `feat/kernels103-residual-adapter-dual-holdout` (referencing `Refs #103` — do **NOT** close `#103`, and do **NOT** post a comment on `#103` yet; we will post one unified `#103` update linking PR `#107`, this PR, and the active Sparse-NLI-Gate study once that completes).

## Mandatory Public-Bundle Packaging Rules (Follow the Proven PR `#106` & `#107` Pattern!)
1. **Stage ONLY in `$HOME/.cache/pr_stage/kernels103_residual_adapter`** (NEVER `/tmp`!). Verify fresh clone in `$HOME/.cache/pr_stage/kernels103_residual_adapter_verify`. Delete BOTH staging directories after full verification and BEFORE writing the receipt.
2. **Self-Containment & Zero Workspace Leakage (CRITICAL):**
   - Do **NOT** copy internal workspace files or sibling-coupled scripts (`PREREGISTRATION.json`, `LOCK.json`, `TEST_OPEN.json`, `guard66.sh`, `BRIEF_*.md`, `*.log`, `audit66.py`, `run66.py`, `design66.py`, `evaluate66.py`, `models66.py`, `cpu66.py`, `diagnostics66.py`, or original `SHA256SUMS.txt` referencing sibling paths like `../astra64_scope_gate` or `../../astra58_gpu_prompt_cascade_512k`). Never alter hashes of original workspace files — simply omit internal workspace hash-chained files and ship a clean self-contained public evidence bundle!
   - **Shipped evidence artifacts** (inspect every copied CSV/JSON/GZ first to ensure zero internal IDs, zero `/home/` paths, zero model/vendor/CLI names — gzip `ACTION_LABELS.csv` and `LEDGER_EFFECTS.csv` into `.csv.gz` if they exceed 2 MB so the PR stays compact and fast, and keep small summary tables clean!):
     - `README.md` (concise, apros-compliant study guide + reproduction commands + links to PR #105, PR #106, PR #107 mentioned at most once each for `--dupes`!)
     - `REPORT.md` (rewritten/cleaned from `ASTRA66_KERNELS103_RESIDUAL_ADAPTER_REPORT.md` in Raz's voice per `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`: **ZERO** internal IDs like `ASTRA-66`/`ASTRA-64`/`ASTRA-58`/`OOD-58`/`LPI-*`/`SOP-*`/`K-*`/`EXP-*`, **ZERO** em/en dashes, **ZERO** `/home/<user>` paths, **ZERO** model/vendor/CLI names other than the studied open model `Qwen2.5-1.5B-Instruct`, **ZERO** `@`-mentions, explicit Law-4 scope & NVML board-only power disclaimer, exact verified Layer A / Layer B / Layer C dual-holdout numbers on `T1` and `T2`, plus exact explanation of the bottleneck repair `+87` T1 / `+61` T2 and the remaining template-nullspace wall!)
     - Public evidence files: `ATTRIBUTION.csv`, `BOARD_TOTAL.json`, `BY_SEED.csv`, `CAUSALITY.json`, `CONFUSION.csv`, `CONTROLS.csv`, `COUNTEREXAMPLES.csv`, `GPU_TEARDOWN.json`, `GUARD_IMPACT.csv`, `GUARD_TRUTH_TABLE.csv`, `HARDWARE.csv`, `MEASUREMENTS.csv`, `MUTATIONS.json`, `OPERATING_POINTS.csv`, `PAIRED.csv`, `STAGE1_VERDICT.json`, plus gzipped `ACTION_LABELS.csv.gz` & `LEDGER_EFFECTS.csv.gz` (inspect every file for any internal IDs/paths before including; if a file like `STAGE1_VERDICT.json` or `COUNTEREXAMPLES.csv` contains internal workspace strings like `ASTRA-66` or `../`, either omit it or cleanly derive a leak-free public summary table verified verbatim from the raw CSVs — NEVER falsify hashes of raw artifacts!).
     - Standalone `verify_study.py` and `mutate_study.py` (ZERO `assert` statements anywhere in any `.py` file — check via `ast.walk` for `ast.Assert`! Re-computes from the shipped Layer A / Layer B / Layer C tables & guard truth table all headline `BY_SEED`, `CONFUSION`, `PAIRED`, `GUARD_IMPACT`, `CONTROLS`, `CAUSALITY`, `HARDWARE`, and `G1..G6` per-seed pass/fail verdicts across both `T1` and `T2`, confirming `SHORT_GATE_INFEASIBLE` with zero external dependencies! `mutate_study.py` tests `>= 40` semantic mutations against `verify_study.py` and kills `100%`, `0` survivors!).
     - `SHA256SUMS.txt` covering all shipped files in `studies/kernels103-residual-adapter-dual-holdout/` (excluding `SHA256SUMS.txt` itself).
3. **Mandatory Verification Gates (BOTH in Staging AND in Fresh Clone Post-Push):**
   - `sha256sum -c SHA256SUMS.txt` -> `RC=0`
   - `3x R4` parity on `verify_study.py` and `mutate_study.py` (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`): `0` stderr, byte-identical stdout across all 3 runs!
   - `0` bare `assert`s via Python `ast` walk across all `.py` files!
   - `WEIGHTS=0` (zero `.pt`/`.pth`/`.bin`/`.safetensors`/`.gguf`/`.onnx`/`.ckpt`/`.npz`/`.npy`)!
   - Full recursive leak scan (including `zgrep` inside every `.gz`!) checking for `/home/`, `shahid`, `ASTRA-`, `OPUS-`, `LPI-`, `SOP-`, `EXP-`, `K-0`, `CS-`, `AUDIT-`, `codex`, `claude`, `vibe`, `mistral`, `gemini`, `anthropic`, `openai`, em-dash `—`, en-dash `–`, `@` mentions -> **0 hits**!
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first, and run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on `README.md`, `REPORT.md`, the staged PR body, AND the live PR body fetched via `gh pr view` -> **0 failures, 0 warnings**!
   - End the PR body with the exact final line:
     `Posted via an automated research workflow on behalf of ahrazzle.`
   - Commit with clean author/message (no co-author or CLI/vendor trailer).
4. **Deliverable:**
   Write concise ship receipt to:
   `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/kernels103_graph_intelligence/astra66_residual_adapter/KERNELS103_RESIDUAL_ADAPTER_SHIP_RECEIPT.md`
   containing: live PR URL, commit SHA, branch name, shipped file table + SHA-256s, staging + fresh-clone `3x R4`, mutation kill count, leak/zgrep scan result, staged + live `apros 0/0` result, and confirmation that both staging directories were deleted.
