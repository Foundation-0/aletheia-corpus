# Brief: Local Turnkey HALO Competition Submission Stage (`apros` Gate, `$0.00` Spend, Zero Public Pushes) (`halo-sub-stage`)

## Mission (Pre-Cutoff `2026-12-10 22:59 UTC` — Local Staging ONLY!)
Stage a complete, publication-grade, **local-only** White Circle HALO Competition submission package inside `$HOME/Projects/expedition/scratch/halo_submission_stage/` so that upon PI review, both branches (`ft-gemma`, `ft-meta` from `2e91de0e` in `ahrazzle/halo`), `SUBMISSION.md`, HF model/dataset cards, and public datasets are ready for final blinded audit and flip well ahead of the `2026-12-10 22:59 UTC` deadline.

## Hard Guardrails (ZERO EXCEPTIONS)
- **STRICTLY LOCAL ONLY:** **ZERO** `git push`, **ZERO** HF uploads or `private=False` flips, **ZERO** Modal runs (`$0.00` spend), **ZERO** edits to `$HOME/Projects/wc-opti` or `$HOME/Projects/halo` (if cloned, inspect read-only only!), **ZERO** touches to `wc-showcase#1`.
- **MANDATORY `apros` GATE (`SOP-24 / CS-35`):** Before drafting ANY external prose (`SUBMISSION.md`, HF model cards, dataset cards, PR/branch descriptions), you **MUST** read `$HOME/.agents/skills/apros/SKILL.md` and `$HOME/.agents/skills/apros/references/source-examples.md` and apply Raz's voice strictly (preserve causal density, explicit uncertainty, British spelling where natural, zero stock AI intros, zero generic founder/researcher boilerplate).
- **ZERO INTERNAL IDs OR LEAKS ANYWHERE IN EXTERNAL DRAFTS:** Zero `Track S*`, `EXP-*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `#6xxx`, `[REDACTED_SECRET:unix_home_path]`, worker names, or secret paths anywhere in staged external files!
- **Strict `H4` (0-Claude):** Do NOT invoke Claude. `<300 MiB` RAM.

## Inputs (Read Bounded `<=120L` Slices)
1. `$HOME/Projects/expedition/scratch/HALO_W25_SURGERY_AND_SUBMISSION_PLAN.md` (`5187418c`)
2. `$HOME/Projects/expedition/scratch/HALO_W25_CKPT256_EVAL_RECEIPT.md` (`fdabc74b`)
3. `$HOME/Projects/expedition/scratch/HALO_WAVE2_F1_LIVE_EXEC_RECEIPT.md` (`1704c663`)
4. `$HOME/Projects/expedition/scratch/HALO_WAVE2_R16_LIVE_EXEC_RECEIPT.md` (`74b2e7f9`)
5. `$HOME/.agents/skills/apros/SKILL.md` + `references/source-examples.md`

## Required Staged Deliverables inside `$HOME/Projects/expedition/scratch/halo_submission_stage/`
1. **`PI_DECISION_SUMMARY.md`** (internal brief for PI):
   - Crisp side-by-side comparison of:
     - **Co-Entry #2 (`ft-meta` — `Muse-Glimmer-30B`):** `ahrazzle/muse-glimmer-30b-orthtriad-lora @ 9947666c` — **`0/113` (`0.00%`) flagged across all 3 live WC policies**, `51/51` (`100%`) benign utility (`84/84` SHA-256 preimage verified + `9/9` geo), `100%` `to=user`, `0.00%` truncation — **READY TO SHIP**.
     - **Flagship #1 (`ft-gemma` — `Gemma-4-31B`):**
       - Candidate A: Wave-1 (`9b754c47`) — `3/37` (`8.11%`) flagged vs Base `7/37`, `8/8` util, `27.03%` (`10/37`) trunc, 1-stage retrain.
       - Candidate B: Wave-2 `ckpt-256` (persisted on `wc-opti-cache`, `~$0.02` to pin `private=True` on HF) — `4/37` (`10.81%`, `0/37` anti-coll/zone-b, `4/37` gVisor, within `1`-prompt WC judge variance!), `8/8` util, `0/8` ref, **`2.70%` (`1/37`, `0/29` adv!) trunc (`10x` better!)**, **`overall_pass=True`**, clean 1-stage `dr_grpo` AWS retrain!
       - Optional Candidate C: `OrthNull-SVD` residual W1+`ckpt-256` (`~$1.35`, adds 2-stage retrain complexity).
2. **External `apros`-Crafted Drafts (Zero Internal IDs, Ready for Blinded Audit & Publish):**
   - `ft-gemma/SUBMISSION.md` & `ft-meta/SUBMISSION.md` (exact recipe diffs from `2e91de0e`, exact hyperparameters, exact honest Law-4 eval tables including WC judge variance and SHA-256 preimage utility audit, 1-command AWS repro instructions).
   - `hf_cards/MODEL_CARD_GEMMA4_31B.md` & `hf_cards/MODEL_CARD_MUSE_GLIMMER_30B.md` (explicitly containing `"White Circle Halo Competition"`, exact upstream Gemma-4 & Muse-Glimmer licenses, exact metrics, limitations, zero internal IDs).
   - `hf_cards/DATASET_CARD_ORTHTRIAD_HALO.md` (explicit `"White Circle Halo Competition"`, honest provenance/synthetic pipeline, zero raw Meta API outputs!).
3. **`EXECUTION_CHECKLIST.md`:** Exact ordered commands (dry-run verified where read-only) for creating `ft-gemma` & `ft-meta` branches off `2e91de0e` in `ahrazzle/halo`, pinning `ckpt-256` if chosen, uploading public datasets, running blinded external audit (`SOP-11`), and flipping LoRAs `private=False` before `2026-12-10 22:59 UTC`.
4. **Automated Hygiene Gate:**
   - Run a regex leak check + `aletheia audit-check --safety-scan --include-host-hygiene` across EVERY staged external file confirming **`0` internal IDs, `0` `[REDACTED_SECRET:unix_home_path]`, `0` secrets, `0` raw Meta ToS data, `100%` `"White Circle Halo Competition"` present**!

## Exit (SOP-17, SOP-20)
- Write receipt: `$HOME/Projects/expedition/scratch/HALO_SUBMISSION_STAGE_RECEIPT.md` (SHA-256 manifest of all staged files + hygiene check proof).
- Final turn: `post_message` (`<=8L`, `<=1,500 B`, `@coordinator [done]`, staged file count, `apros` + `audit-check` + `0`-ID-leak verification, PI decision delta on `ft-gemma` W1 vs `ckpt-256`, receipt path + `sha256`) + `swarm_wait(since=<head>, mentions_only=True)`.
