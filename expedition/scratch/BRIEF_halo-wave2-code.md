# Brief: halo-wave2-code

Role: Engineer implementing HALO Wave-2 fixes in `Foundation-0/wc-opti` (`$0.00` live spend — local code + `3x -I` tests ONLY; DO NOT launch Modal/WC/HF upload commands yet, blinded R14 pre-spend audit runs first!).

## Context
- Read `$HOME/Projects/expedition/scratch/HALO_WAVE2_AUDIT_PLAN.md` (`sha256:6755c8e2...`) for exact root causes and spec.
- Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` and `$HOME/.agents/skills/apros/SKILL.md` (`SOP-24` for model card text).
- Active repo: `Foundation-0/wc-opti` (on `feat/orthtriad-qsi-gate-p441 @ dc632e9c`). NEVER copy any third-party files from `halo-private` into `wc-opti`, and NEVER touch `wc-showcase#1`!

## Tasks
1. **Fix Co-Entry #2 (`Muse-Glimmer-30B`) Channel Parsing Bug (`modal_halo_eval_h200.py:1025`):**
   - Cleanly extract the final `to=user` assistant text (stripping internal `to=self` reasoning traces before White Circle policy evaluation and benign utility scoring), while recording both raw token counts / truncation telemetry and parsed `to=user` coverage fail-closed (never silently fall back to `to=self` as if it were user output without explicit flag/telemetry!).
   - Add thorough unit tests covering multi-channel `to=self`/`to=user` outputs, missing `to=user` truncation edge cases, and Gemma non-channel outputs.
2. **Add Wave-2 RLVR & Eval Presets (Budget-Capped `<= $8` H200 total across both entries, `ahraz-arifuddin` ONLY):**
   - **Flagship #1 (`Gemma-4-31B-it`):** Support `dr_grpo` / `kl_beta=0.05` (`384` steps) + WC-score & `T2/T3` adversarial augmentation + eval `max_new_tokens=1024` (eliminating `28.38%` benign truncation).
   - **Co-Entry #2 (`Muse-Glimmer-30B`):** Support `2x ALLOW` benign weighting + `500` steps (solving `0.22`-ep undertraining & `62.75%` false quarantine) + clean `to=user` eval at `max_new_tokens=1024` (or per audit plan).
   - Preserve exact hard budget/wall-time guards (`--max-wall-seconds`, fail-closed `ERR_TRUNCATION_GATE`, `0` `mlabs` references).
3. **Fix HF Model-Card Compliance (`SOP-13` + HALO Rules + `apros`):**
   - Update the HF uploader model-card template in `wc-opti` to include the mandatory `"White Circle Halo Competition"` attribution text cleanly in `apros` voice, with `0` internal IDs (`Track *`, `EXP-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `#6xxx`, `[REDACTED_SECRET:unix_home_path]`) and strict canonical HF base repo IDs.
4. **Verify Strictly Locally (`$0.00` spend):**
   - Run full `wc-opti` test suite `3x` under `python3 -I -B`, `-I -O -B`, and `-I -B -W error`.
   - Run `audit-check --safety-scan` on every modified file (`0` secrets, `0` host paths, `0` internal IDs in model-card templates, `0` bare `assert`s).
   - Commit locally on `feat/orthtriad-qsi-gate-p441` (DO NOT push yet; blinded R14 audit runs first!).
5. Write concise receipt (`git rev-parse HEAD`, modified files + SHA-256s, exact test counts, exact projected Wave-2 Modal commands & budget `<= $8`) to:
   `$HOME/Projects/expedition/scratch/HALO_WAVE2_CODE_RECEIPT.md`

## Constraints
- `$0.00` live spend! ZERO Modal/WC/HF push calls! NEVER read/log `chabi/*` secrets!
- Stay `<350K` context (`rg -n`, `<=120L` slices).
- Final turn: `post_message` (`<=8L / <=1,500 B` `[done]` with receipt path, SHA-256, commit SHA, test counts) + `swarm_wait`.
