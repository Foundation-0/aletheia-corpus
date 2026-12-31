# Brief (R2): Ship Self-Contained Leak-Free Short-Gate Evidence Bundle to Moissanite-Labs/kernels PR + Issue #103

## Why R2 (Resolving the R1 Packaging Conflict Cleanly)
R1 correctly spotted that the internal working directory's original `design64.py`/`PREREGISTRATION.json`/`SHA256SUMS.txt` imported sibling working paths (`../../astra58_gpu_prompt_cascade_512k`). **Do NOT ship or alter internal hash-chained files (`PREREGISTRATION.json`, `LOCK.json`, `TEST_OPEN.json`, `design64.py`, `checks64.py`, `guard64.sh`, `BRIEF_*.md`, `*.log`).**
Instead, ship a **100% self-contained, leak-free public evidence + independent replay-verifier bundle** under `studies/kernels103-scope-polarity-short-gate/` (total ~18 MB) that passes fresh-clone `3x R4` verification with ZERO external dependencies and ZERO host-path/internal-ID leaks!

## Mandatory External Writing Gate (`apros`)
- Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` FIRST and follow every rule strictly.
- Zero internal IDs (`ASTRA-*`, `LPI-*`, `EXP-*`, `SOP-*`, `CS-*`, `KG-*`, `AUDIT-*`, `Track S*`, `astra58`, `astra64`), zero host paths (`/home/<user>`, `shahid`), zero model/vendor/CLI names (never mention Codex, Claude, GPT, Gemini, Mistral, Vibe, OpenCode, Anthropic, OpenAI; `Qwen2.5-1.5B-Instruct` IS allowed as the open-weights frozen base encoder used in the benchmark), zero em/en dashes (`—`, `–`), zero `@`-mentions, zero stock AI openers/closers.
- Every GitHub PR body and issue comment MUST end with:
  `Posted via an automated research workflow on behalf of ahrazzle.`
- Run `python3 -I -B $HOME/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict` on BOTH staged drafts (`README.md`, `REPORT.md`, PR body, issue comment) AND live GitHub PR body + live issue comment after posting (`0/0` errors/warnings required).

## Source Artifacts
- Source dir: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/kernels103_graph_intelligence/astra64_scope_gate`
- Sibling reference for standalone `ledger.py` and `Arm 0` (`Gate`) inspection: `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/astra58_gpu_prompt_cascade_512k/{ledger48.py,engine55.py}`

## Exact Contents to Ship in `studies/kernels103-scope-polarity-short-gate/`
1. **`README.md` & `REPORT.md`:** Clean `apros 0/0` prose (zero internal IDs, zero em/en dashes, zero host paths) presenting the exact `SHORT_GATE_INFEASIBLE` @ `16K` benchmark verdict, every Layer A / B / C table, minimal counterexamples, RTX 3080 NVML board-only energy (`6,115 tok/s`, `3,266.39 MiB`, `79.61 W`, `497.68 J/correct`, whole-system energy unavailable), exact reproduction & verification commands, AND the concise mechanistic diagnosis comparing the two architectures:
   - The linear probe (`13,831` params) read the full `1,536`-dimensional whitened representation across three frozen encoder layers (`10, 17, 22`) with `0.35` dropout, achieving `1,008/1,008` on all three validation seeds, `2,950/3,024` test labels, `0` false writes, `0` false deletions, `72/72` possessive negations rejected, `157/216` retrieval, and `2,190–3,146` feasible test cuts across all three seeds (failing G1 only because the zero tie-break cut abstained `62/72` on one unseen framing template).
   - The small local transformer (`124,618` params) tapped only a single mid-layer (`layer 17`) through a randomly initialized, unwhitened, dropout-free `1,536 -> 24 -> 64` bottleneck trained on 57 synthetic frames, wiping out pretrained negation directions (`72/72` possessive negations falsely written, `230` false writes, `21` false deletions, `61/216` retrieval, `0/3` feasible test seeds).
2. **All 12 leak-free CSV tables** (verify 0 leak hits): `ACTION_LABELS.csv`, `LEDGER_EFFECTS.csv`, `RETRIEVAL_BY_HOP.csv`, `PAIRED_NEGATION.csv`, `PARETO.csv`, `TEMPLATES.csv`, `CONSTRAINT_LIMITS.csv`, `COUNTEREXAMPLES.csv`, `OPERATING_POINTS.csv`, `QUERIES.csv`, `REQUIRED_LINKS.csv`, `HARDWARE.csv`.
3. **All 6 leak-free compressed evaluation tapes + `NVML.json.gz`** (verify 0 leak hits): `validation_24017.json.gz`, `validation_24043.json.gz`, `validation_24089.json.gz`, `test_24017.json.gz`, `test_24043.json.gz`, `test_24089.json.gz`, `NVML.json.gz`.
4. **Leak-free summary JSONs:** Check `STAGE1_VERDICT.json`, `MUTATIONS.json`, `R4_PARITY.json`, `GPU_TEARDOWN.json` — include only those with 0 leak hits, or write clean sanitized `STUDY_SUMMARY.json` summarizing verdict/hardware/teardown metrics without host paths or internal IDs. (NEVER falsify an original hash file!)
5. **Self-contained, zero-bare-assert Python package (`0` external sibling imports, `0` leak hits):**
   - `ledger.py`: clean standalone copy of the 32-slot ledger transition engine (adapted from `ledger48.py` with zero internal IDs/host paths).
   - `models_reference.py`: clean standalone PyTorch architectural reference showing the exact `LinearProbeHead` (`13,831`p, 3-layer `(10,17,22)` whitened `1,536`-d) vs `LocalScopeHead` (`124,618`p, single layer-17 `1536->24->64` bottleneck) definitions side-by-side so readers can inspect the exact bottleneck contrast.
   - `verify_study.py`: independent CPU-only (`0` CUDA, `0` model downloads, `0` bare `assert`s) verifier that:
     - Checks `SHA256SUMS.txt` coverage & exact hashes of all shipped study files, `WEIGHTS=0`, `0` bare `assert`s;
     - Parses the 6 shipped `.json.gz` tapes + 12 CSVs directly and independently recomputes and verifies: exact `3,024` matched opportunities, `216` retrieval queries, Layer A raw confusion totals, Layer B ledger effect counts (independently replaying `ledger.py` on tape proposals & locked cuts!), Layer C retrieval totals (`Arm 0 = 157/216`, `Arm 1 = 60/216`, `Arm 2 = 63/216`, `Arm 3a = 61/216`, `Arm 3b = 61/216`, `Arm 4 = 216/216`), paired negation contrast (`72/72` written by `Arm 3a` vs `0/72` by `Arm 0`), validation/test feasibility counts (`Arm 0`: `3/3` val & `3/3` test feasible; `Arm 3a`: `2/3` val & `0/3` test feasible; seed `24089` min `16` false deletions vs `8` allowed), and NVML board-only power stats from `NVML.json.gz`.
   - `mutate_study.py`: independent CPU-only (`0` bare `assert`s) mutation suite testing `>= 25` semantic negative controls against `verify_study.py` (`100%` kill rate, `0` survivors).
6. **`SHA256SUMS.txt`:** Generated over all public files in `studies/kernels103-scope-polarity-short-gate/` (excluding `SHA256SUMS.txt` itself).

## Staging, Publishing & Verification Steps
1. Stage ONLY in `$HOME/.cache/pr_stage/kernels103_scope_gate` (fresh clone of `Moissanite-Labs/kernels` `main`, branch `feat/kernels103-scope-polarity-short-gate`). NEVER use `/tmp`.
2. Verify ZERO leaks across the entire study directory:
   `rg -in '/home/|shahid|ASTRA-|ASTRA6|astra58|astra64|LPI-|SOP-|EXP-|codex|claude|gemini|mistral|anthropic|openai' studies/kernels103-scope-polarity-short-gate/` MUST return `0` hits!
3. Run `3x R4` parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `0` stderr, byte-identical stdout) on BOTH `verify_study.py` and `mutate_study.py` using `$HOME/.venvs/aletheia-gpu/bin/python3` (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`), plus `sha256sum -c SHA256SUMS.txt` (`RC=0`), `0` bare `assert`s, `WEIGHTS=0`.
4. Commit cleanly, push branch `feat/kernels103-scope-polarity-short-gate`, and open a PR on `Moissanite-Labs/kernels` (`Refs #103` — do NOT close `#103`).
5. Post a concise, `apros 0/0` comment on `Moissanite-Labs/kernels#103` directly answering comment `#8235303550`:
   - Start from `KERNELS_103_COMMENT_DRAFT.md` (keeping all exact numbers and the table).
   - Link the new PR URL cleanly.
   - Add the crisp 2-3 sentence diagnosis of why the small local transformer lost to the linear probe (`1,536 -> 24` single layer-17 unwhitened bottleneck vs 3-layer `(10,17,22)` full-width whitened probe + zero tie-break cut on a 100% validation plateau), and note that our follow-up locked short-gate run tests a zero-shock multi-layer residual local-attention adapter anchored on the full-width probe representation, validation-only max-margin calibration, key/object-guarded retraction, and a second disjoint fresh-syntax holdout battery, keeping the exact same 16K stop gate before any OOD-58 or 512K run.
   - End with `Posted via an automated research workflow on behalf of ahrazzle.`
6. **Fresh-Clone & Live Verification:**
   - Clone the pushed PR branch into `$HOME/.cache/pr_stage/kernels103_scope_gate_verify`, re-run `sha256sum -c SHA256SUMS.txt`, `3x R4` on `verify_study.py` and `mutate_study.py`, leak scan (`0`), `0` bare `assert`s, `WEIGHTS=0`.
   - Fetch the LIVE PR body and LIVE issue comment via `gh` and verify BOTH with `verify_apros_gate.py --dupes --strict` (`0/0`!).
   - Delete BOTH `$HOME/.cache/pr_stage/kernels103_scope_gate` AND `$HOME/.cache/pr_stage/kernels103_scope_gate_verify` after verification!
7. Write receipt to:
   `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/kernels103_graph_intelligence/astra64_scope_gate/KERNELS103_SCOPE_GATE_SHIP_RECEIPT.md`.
