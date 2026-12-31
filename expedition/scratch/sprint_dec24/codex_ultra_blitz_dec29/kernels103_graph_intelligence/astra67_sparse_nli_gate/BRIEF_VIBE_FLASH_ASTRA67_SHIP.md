# Brief: VIBE-FLASH-ASTRA67-SHIP — Ship Self-Contained Triple-Holdout Sparse-NLI-Gate Study PR + Unified `#103` Progress Comment to `Moissanite-Labs/kernels`

## Mission
1. Package and ship the completed triple-holdout (`T1`, `T2`, `T3`) sparse clause-local entailment gate study from:
   `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/kernels103_graph_intelligence/astra67_sparse_nli_gate/`
   as a **100% self-contained, leak-free, fresh-clone-verified** Pull Request to `Moissanite-Labs/kernels` under:
   `studies/kernels103-sparse-nli-gate/`
   on branch `feat/kernels103-sparse-nli-gate` (referencing `Refs #103` — do **NOT** close `#103`).
2. After the PR is live and verified in a fresh clone, post **ONE concise, high-signal unified progress comment on `Moissanite-Labs/kernels#103`** linking PR `#107` (discourse-register identifiability theory), PR `#108` (dual-holdout residual adapter + bottleneck repair), and this new PR (triple-holdout sparse entailment gate: `+74` answers, `4/9` cells passing all `G1–G6`, `0` false deletions, `0` filler NLI calls across `321,504` filler clauses, flat `3,189.5 MiB` VRAM, plus the exact two-part next experiment already running: 5-question factored conjunction-veto + template-grouped OOF stacking on quadruple holdout `T1–T4`).

## Mandatory Public-Bundle Packaging Rules (Follow the Proven PR `#106`, `#107`, `#108` Pattern!)
1. **Stage ONLY in `$HOME/.cache/pr_stage/kernels103_sparse_nli_gate`** (NEVER `/tmp`!). Verify fresh clone in `$HOME/.cache/pr_stage/kernels103_sparse_nli_gate_verify`. Delete BOTH staging directories after full verification and BEFORE writing the receipt.
2. **Self-Containment & Zero Workspace Leakage (CRITICAL):**
   - Do **NOT** copy internal workspace files or sibling-coupled scripts (`PREREGISTRATION.json`, `LOCK.json`, `TEST_OPEN.json`, `guard67.sh`, `BRIEF_*.md`, `*.log`, `audit67.py`, `run67.py`, `design67.py`, `evaluate67.py`, `calibrate67.py`, `calls67.py`, `cpu67.py`, `diagnostics67.py`, `gaps67.py`, `register67.py`, `verify_astra67.py`, `mutate_astra67.py`, `controls_*.json.gz`, or original `SHA256SUMS.txt` referencing sibling paths!). Never modify any file in the original study directory — keep original workspace hashes 100% intact!
   - **Shipped public files in `studies/kernels103-sparse-nli-gate/`** (inspect EVERY copied file for internal IDs, `/home/` paths, model/vendor/CLI names, or em/en dashes before including; gzip `ACTION_LABELS.csv` and `LEDGER_EFFECTS.csv` into `.csv.gz` so the PR is compact and fast!):
     - `README.md` (concise, apros-compliant study guide + reproduction commands + links to PR #105, PR #106, PR #107, PR #108 mentioned at most once each for `--dupes`!)
     - `REPORT.md` (cleaned/rewritten from `ASTRA67_KERNELS103_SPARSE_NLI_GATE_REPORT.md` in Raz's voice per `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`: **ZERO** internal IDs like `ASTRA-67`/`ASTRA-66`/`ASTRA-64`/`ASTRA-58`/`OOD-58`/`LPI-*`/`SOP-*`/`K-*`/`EXP-*`/`AUDIT-*`, **ZERO** em/en dashes, **ZERO** `/home/<user>` paths, **ZERO** model/vendor/CLI names other than the studied open model `Qwen2.5-1.5B-Instruct`, **ZERO** `@`-mentions, explicit Law-4 scope & NVML board-only power disclaimer, exact verified Layer A / Layer B / Layer C triple-holdout numbers on `T1`, `T2`, `T3`, exact call-sparsity numbers `0` filler calls / `12,514` of `334,680` clauses, `5,153 tok/s` @ `3,189.5 MiB` VRAM, and exact diagnosis of the two remaining gaps!)
     - `prompts.py` (clean leak-free standalone copy of the exact 4 frozen questions from `prompts67.py` — check for 0 internal IDs / 0 bare asserts!).
     - Clean public evidence files: `ATTRIBUTION.csv`, `BOARD_TOTAL.json`, `BY_SEED.csv`, `CALL_AUDIT.csv`, `CAUSALITY.json`, `CONFUSION.csv`, `CONTROLS.csv`, `COUNTEREXAMPLES.csv`, `GATE_GAPS.csv`, `GPU_TEARDOWN.json`, `GUARD_IMPACT.csv`, `GUARD_TRUTH_TABLE.csv`, `HARDWARE.csv`, `MEASUREMENTS.csv`, `OPERATING_POINTS.csv`, `PAIRED.csv`, plus gzipped `ACTION_LABELS.csv.gz` & `LEDGER_EFFECTS.csv.gz` (audit EVERY file including `GPU_TEARDOWN.json`, `COUNTEREXAMPLES.csv`, `OPERATING_POINTS.csv`, `ACTION_LABELS.csv.gz`, `LEDGER_EFFECTS.csv.gz` for ANY internal IDs or `/home/` or `../` strings; if any JSON like `STAGE1_VERDICT.json` or `MUTATIONS.json` has internal workspace strings like `ASTRA-67` or `../`, omit it or emit a cleanly derived leak-free `SUMMARY_VERDICT.json` verified directly from the CSVs — NEVER falsify hashes!).
     - Standalone `verify_study.py` and `mutate_study.py` (ZERO `assert` statements anywhere in any `.py` file — check via `ast.walk` for `ast.Assert`! Re-computes from the shipped Layer A / Layer B / Layer C tables, `CALL_AUDIT.csv`, `GUARD_TRUTH_TABLE.csv`, and `CONTROLS.csv` all headline `BY_SEED`, `CONFUSION`, `PAIRED`, `GUARD_IMPACT`, `GATE_GAPS`, `CAUSALITY`, `HARDWARE`, and `G1..G6` per-seed pass/fail verdicts across `T1`, `T2`, `T3`, confirming `4/9` cells passing for `Z2` and overall `SHORT_GATE_INFEASIBLE` with zero external dependencies! `mutate_study.py` tests `>= 45` semantic mutations against `verify_study.py` and kills `100%`, `0` survivors!).
     - `SHA256SUMS.txt` covering all shipped files in `studies/kernels103-sparse-nli-gate/` (excluding `SHA256SUMS.txt` itself).
3. **Mandatory Verification Gates (BOTH in Staging AND in Fresh Clone Post-Push):**
   - `sha256sum -c SHA256SUMS.txt` -> `RC=0`
   - `3x R4` parity on `verify_study.py` and `mutate_study.py` (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`): `0` stderr, byte-identical stdout across all 3 runs!
   - `0` bare `assert`s via Python `ast` walk across all `.py` files!
   - `WEIGHTS=0` (zero `.pt`/`.pth`/`.bin`/`.safetensors`/`.gguf`/`.onnx`/`.ckpt`/`.npz`/`.npy`)!
   - Full recursive leak scan (including `zgrep` inside every `.gz`!) checking for `/home/`, `shahid`, `ASTRA-`, `OPUS-`, `LPI-`, `SOP-`, `EXP-`, `K-0`, `CS-`, `AUDIT-`, `OOD-58`, `codex`, `claude`, `vibe`, `mistral`, `gemini`, `anthropic`, `openai`, em-dash `—`, en-dash `–`, `@` mentions -> **0 hits**!
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first, and run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on:
     1. `README.md`
     2. `REPORT.md`
     3. Staged PR body AND live PR body fetched via `gh pr view`
     4. Staged `#103` comment body AND live `#103` comment fetched via `gh api`
     -> **0 failures, 0 warnings on EVERY single check!**
   - End BOTH the PR body AND the `#103` issue comment with the exact final line:
     `Posted via an automated research workflow on behalf of ahrazzle.`
   - Commit with clean author/message (no co-author or CLI/vendor trailer).
4. **Deliverable:**
   Write concise ship receipt to:
   `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/kernels103_graph_intelligence/astra67_sparse_nli_gate/KERNELS103_SPARSE_NLI_GATE_SHIP_RECEIPT.md`
   containing: live PR URL, commit SHA, branch name, live `#103` comment URL/ID, shipped file table + SHA-256s, staging + fresh-clone `3x R4`, mutation kill count, leak/zgrep scan result, staged + live `apros 0/0` result (both PR and `#103` comment), and confirmation that both staging directories were deleted.
