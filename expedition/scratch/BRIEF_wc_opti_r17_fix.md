# Brief: `wc-opti-r17-fix` — Surgical R17 Reuse Leakage-Check Fix in Isolated Git Worktree (`$0.00` Spend)

## Role & Profile
Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` and read `$HOME/Projects/expedition/scratch/HALO_WAVE2_R16_LIVE_EXEC_RECEIPT.md` (`sha256:836dfa5f...`) first.

## CRITICAL WORKSPACE ISOLATION RULE
- **`$HOME/Projects/wc-opti` is LIVE-FROZEN at `959a1f12` while `halo-w2-r16-exec` runs `coentry2-wave2`!**
- **DO NOT edit, checkout, stage, or commit inside `$HOME/Projects/wc-opti`!**
- Instead, create an isolated git worktree at `$HOME/Projects/expedition/scratch/wt_wc_opti_r17`:
  ```bash
  git -C "$HOME/Projects/wc-opti" worktree add -b fix/r17-reuse-leakage "$HOME/Projects/expedition/scratch/wt_wc_opti_r17" 959a1f127b6f7d54770fda8ba6369a14fef61d28
  ```
- Do ALL edits, tests, and your single local commit inside `$HOME/Projects/expedition/scratch/wt_wc_opti_r17` (do NOT push, do NOT touch `$HOME/Projects/wc-opti`'s working tree or `feat/orthtriad-qsi-gate-p441`!).

## Absolute Constraints
- **`$0.00` live spend.** ZERO Modal runs, ZERO WC/HF API calls, ZERO pushes, NEVER read `chabi/*` secrets!
- **Zero regressions** to R15 & R16 closures (`generate_eval_examples: false`, `save_steps`, live WC defaults, `to=user` fail-closed kill gate, `/orthtriad_runs/...` path confinement, `0` symlink/traversal escape).

## Exact Bug Caught Fail-Closed on Run-2 Reuse (`$0.008` Catch!)
- `_verify_no_eval_leakage_in_jsonl` (`modal_halo_orthtriad_h200.py:3263,3336,3361`) rejected legitimate base train row 269 `train_s117_T2_00` inside persisted Run-2 `wc_rescored.jsonl` / `t2t3.jsonl` (`ERR_TRAIN_EVAL_LEAKAGE`).
- Why: `corpus_stage3/offline_grpo_eval.jsonl` starts at `train_s117_T3_01` (`0` `task_id` or prompt overlap with base train; Wave-1 `zero_leakage_verified=True`). `augment_flagship1_train_with_t2_t3` only applies `s117..s120` prefix exclusion to **external** augmented rows (`:3004`), NOT to base train rows (`:2968`)!

## Required Surgical R17 Fix
1. Inspect `_verify_no_eval_leakage_in_jsonl` and `augment_flagship1_train_with_t2_t3` (`modal_halo_orthtriad_h200.py`) carefully.
2. Fix `_verify_no_eval_leakage_in_jsonl` cleanly so:
   - Exact `eff_eval` (`offline_grpo_eval.jsonl`) `task_id` AND normalized prompt-text overlap checks remain **100% STRICT** across ALL rows (base AND external — zero eval leakage possible!).
   - External augmented rows (e.g., non-base / external T2/T3 rows per `:3004` provenance or `source`/row-kind check, OR exact match against the verified base train ID set from the base corpus!) still strictly enforce the `s117..s120` external-row exclusion!
   - Legitimate base-train rows (including `train_s117_T2_00` in Run-2 `wc_rescored.jsonl` and `t2t3.jsonl` — verify against the actual base train JSONL & `offline_grpo_eval.jsonl`!) pass cleanly while ANY genuine eval `task_id`, eval prompt, OR external `s117..s120` row STILL fails closed with `ERR_TRAIN_EVAL_LEAKAGE`!
3. Add non-vacuous unit tests in `wc-opti`'s test suite proving:
   - Legitimate base row `train_s117_T2_00` (with 0 `offline_grpo_eval.jsonl` overlap) PASSES `_verify_no_eval_leakage_in_jsonl`;
   - Actual eval row `train_s117_T3_01` (or any eval `task_id` / eval prompt match) FAILS CLOSED with `ERR_TRAIN_EVAL_LEAKAGE`;
   - External augmented row matching `s117..s120` (not in base train) STILL FAILS CLOSED with `ERR_TRAIN_EVAL_LEAKAGE`!
4. Run full HALO test suite `3x -I -B`, `-I -O -B`, `-I -B -W error` (`0 B` stderr, `PYCACHE=0`) + dry-run reuse test + `audit-check --safety-scan --strict-ancestors`.
5. Commit cleanly on `fix/r17-reuse-leakage` inside `$HOME/Projects/expedition/scratch/wt_wc_opti_r17` (`dirty=0`, `PYCACHE=0`). Leave the worktree intact so our R17 blinded council can audit it immediately! Confirm `$HOME/Projects/wc-opti` is STILL untouched at `959a1f12` (`dirty=0`).

## Deliverables
1. Write `$HOME/Projects/expedition/scratch/HALO_WAVE2_R17_FIX_RECEIPT.md` with exact commit SHA on `fix/r17-reuse-leakage`, worktree path, changed lines, test parity counts, and `audit-check` result.
2. Final turn (`SOP-17`): send `post_message` (`<=8L`, `<=1,500 B`) starting with `@coordinator [done]` with commit SHA, test counts, receipt path + SHA-256, and call `swarm_wait`.
