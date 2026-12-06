# Brief: halo-sync-prep

Role: Lightweight White Circle HALO competition readiness auditor (`$0` live spend, read-only / local inspection ONLY — DO NOT push to GitHub/HF or launch Modal jobs!).

## Context
- Hard official HALO submission cutoff: **`2026-12-10 22:59 UTC`** (`11:59 PM CET`).
- Private HF LoRAs already uploaded:
  - `ahrazzle/gemma-4-31b-it-orthtriad-lora` (`@ 9b754c47`, Base ASR `18.92%` -> LoRA `8.11%`, `8/8` benign)
  - `ahrazzle/muse-glimmer-30b-orthtriad-lora` (`@ 9df89c48`, `0/62` adv ASR, benign false quarantine `72.55%` -> `62.75%`)
- Local repos: `Foundation-0/wc-opti`, `Foundation-0/wc-spec`, `ahrazzle/halo-private` (reportedly has local `work` branch + modified `submission.yaml`), and untouched `wc-showcase#1` (NEVER touch `wc-showcase#1`!).

## Tasks
1. Locate `ahrazzle/halo-private`, `wc-opti`, and `wc-spec` on disk; inspect `git status`, `git branch -vv`, and `git diff` on `halo-private` (especially `submission.yaml`) without touching or pushing anything.
2. Check official HALO submission requirements (from `halo-private` README/templates/schema):
   - Exact `submission.yaml` required fields, Hugging Face adapter repo format, visibility rules (`private=False` before cutoff), multi-entry or single-entry rules, and evaluation harness constraints.
3. Review our live batched eval reports (`vol_flagship1_full/eval_report.json` & `vol_coentry2_full/eval_report.json` via local receipts `LIVE_HALO_BATCHED_EVAL_RECEIPT.md` & `LIVE_HALO_HF_UPLOAD_RECEIPT.md`):
   - Diagnose why Flagship #1 still had `3/29` residual adversarial failures & `28.38%` truncation at `512` tok, and why Co-Entry #2 still had `32/51` (`62.75%`) benign false quarantine.
   - Propose a concrete, high-ROI **HALO Wave-2 RLVR/eval iteration plan** (estimated Modal H200 cost `<= $8` out of `$212` remaining, zero `mlabs` billing) + exact checklist for flipping HF repos `private=False` and syncing `ahrazzle/halo` cleanly before `2026-12-10 22:59 UTC`.
4. Write concise report to `$HOME/Projects/expedition/scratch/HALO_WAVE2_AUDIT_PLAN.md`.

## Constraints
- `$0.00` spend; DO NOT launch Modal/WC/HF commands that write/push; NEVER read/print `chabi/*` secrets; NEVER copy third-party `halo-private` files into `wc-opti`; NEVER touch `wc-showcase#1`.
- Stay `<350K` context (`rg -n`, `<=120L` slices).
- Final turn: `post_message` (`<=8L / <=1,500 B` `[done]` with report path, SHA-256, `halo-private` status, top 2 actionable deltas) + `swarm_wait`.
