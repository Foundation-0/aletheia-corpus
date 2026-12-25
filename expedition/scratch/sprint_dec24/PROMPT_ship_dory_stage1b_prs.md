# Task: Ship Dory 2.0 4B Stage-1B Option B+ Verified Code, Kernels & Report to `Moissanite-Labs/{quant,kernels}` PRs (Off-Gemini Mechanical Shipper)

## Objective
Ship the verified, weight-free code, evaluation/training kit, and Stage-1B report from `@dory-stage1b-cloud` cleanly via branch-protected PRs (`SOP-11b`/`SOP-14`, `WEIGHTS=0`, ZERO GPU!):
- Primary artifacts on disk:
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/DORY2_STAGE1B_REPORT.md`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/dory2_stage1b_run/FINDINGS.md`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/dory2_stage1b_run/STAGE1B_E2E_BENCH.json`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/dory2_stage1b_kit/` (training/eval/requant scripts, verify `SHA256SUMS` — NEVER commit `.safetensors`, `.bin`, `.pt`, `.gguf`, `.jsonl` traces, or any weight/cache files!)
  - Check existing open PRs on `Moissanite-Labs/quant` (PR #214) and `Moissanite-Labs/kernels` (PR #43) to see the exact folder/branch conventions used by Stage-1A!

## Strict Shipping & Hygiene Rules
1. Check `gh pr list -R Moissanite-Labs/quant --state open` and `gh pr list -R Moissanite-Labs/kernels --state open` first so zero duplicate PRs are created (a prior interrupted run may have left partial clones in `$HOME/Projects/expedition/scratch/sprint_dec24/ship_dory_stage1b_wt`). Work strictly inside your CWD (NEVER modify clones under `$HOME/Projects/`).
2. **ZERO GPU usage** (`CUDA_VISIBLE_DEVICES=""` — CPU/git/python verification ONLY; local GPU is reserved for the separate HF verification run!).
3. **ZERO weights / binary blobs / large datasets (`WEIGHTS=0`):** Ship ONLY source code (`.py`, `.cu`, `.cuh`, `.h`), small JSON benchmark receipts (`STAGE1B_E2E_BENCH.json`), `SHA256SUMS`, and clean Markdown reports/READMEs. Verify total diff is lean and contains ZERO `.safetensors`, `.pt`, `.bin`, `.jsonl` trace dumps, or `__pycache__`.
4. **Honest Technical Reporting & `apros` Gate (`SOP-24`):**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md`.
   - Scrub ALL `/home/<user>` paths, ALL internal tracking IDs (`Track S*`, `LPI-*`, `SOP-*`, `CS-*`, `EXP-*`, `AUDIT-*`, `KG-*`, `#45xx`, `#83xx`), ALL model/CLI/agent names (never mention Claude/Codex/Neon/Astra/Kaizen), and ALL em dashes (`—`).
   - Report ALL numbers faithfully — BOTH the wins (`2.84 GiB` W4A16 beating `8.23 GB` base BF16 on WT2 `10.3515`, C4 `19.0282`, Math `2.2070`; H200 `k=4..8` clamped improvements; `0/144` strict-det parity; `TVD = 1.499e-15`; in-dist MTP-4 `E[L4]=3.546`) AND the honest kill-gate/systems findings (OOD MTP-4 drop `1.414/1.151`, `8K` flip `7.03->8.59%`, equal-byte Arm A vs Arm B `<0.008%` tie, sparse `relu²` `atomicAdd` margin-tie nondeterminism, and the pending local NVML/longctx rerun after host GPU reset!).
   - Pass `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes` with **exit 0, 0 errors, 0 warnings** on all Markdown docs, commit messages, PR titles, and PR bodies. End PR bodies with `> Automated posting by agentic team with human oversight.`.
5. **Repo Split (Folder-First):**
   - `Moissanite-Labs/quant`: Stage-1B training/distillation/requantization kit (`stage1b_train.py`, eval scripts, `STAGE1B_E2E_BENCH.json`, clean Stage-1B report, `SHA256SUMS`) on branch `feat/dory2-stage1b-option-b-plus` against `main` (or cleanly compatible with PR #214 without conflicts).
   - `Moissanite-Labs/kernels`: Only if Stage-1B added/updated any kernel or fused `L18 vkqz` / `atomicAdd` tie-fix code vs PR #43; if no new kernel source files changed beyond PR #43, explicitly document that in the receipt and open ONLY the `Moissanite-Labs/quant` PR (plus note the `relu²` `atomicAdd` tie-fix issue cleanly!).
6. Verify remote PR head matches local commit SHA and `git diff` has `0` secret/path/ID/weight leaks.

## Deliverable
Write a crisp receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/DORY_STAGE1B_PR_SHIP_RECEIPT.md` with PR URL(s), commit SHA(s), `apros` gate result, `SHA256SUMS`, and leak-scan = `0`.
