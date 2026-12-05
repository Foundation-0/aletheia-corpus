# Brief: `halo-r9-fix` — Close All HALO R9 Pre-Spend Audit Defects (`2 P0 + 5 P1`) on `wc-opti` (`$0`)

Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` first (keep context `<350K`, `<=120L` slices, `PYTHONDONTWRITEBYTECODE=1`, ZERO live Modal/WC calls, NEVER touch `wc-showcase#1`!).

## Audit Report to Close
- Read `$HOME/Projects/expedition/verification/reports/AUDIT_HALO_R9_DEC05.md` (`sha256:dcdec92b41dae6ebf4613587b33ea710e15c7ef982fea69b0806eba9e26b1ed1`) in `<=120L` slices.
- Close EVERY blocking defect cleanly on `$HOME/Projects/wc-opti` (`feat/orthtriad-qsi-gate-p441`, `0` `halo-private` files committed to git):
  1. **`P0-1` (`HaloClient.credit_summary()` 3-tuple):** Fix `eval_orthtriad_wc.py:872-883` `check_spend_cap()` to unpack the real `HaloClient.credit_summary()` 3-tuple `(status, summary, elapsed_ms)` cleanly (checking `status == 200` & `isinstance(summary, Mapping)` fail-closed!) AND fix test mocks so they assert/match the real `HaloClient.credit_summary()` signature (never masking with bare `dict`!).
  2. **`P0-2` (Gemma-4 `<turn|>` Stop & Double-BOS):** Fix `modal_halo_eval_h200.py:421-439` so:
     - `generation_config.eos_token_id` preserves model-native stop tokens (`<turn|>` for Gemma-4, `<|eom|>` / model EOS list for Muse-Glimmer — inspect `test_served_stops.py:262-264` read-only for the exact verified stop list!).
     - Tokenization after `apply_chat_template` uses `add_special_tokens=False` (preventing double-BOS!), verified by a unit test asserting exact 1 BOS token and exact stop-token preservation!
  3. **`P1-1` (Fail-Closed Workspace & `chat_template_path`):** Remove fail-open `host_mock_no_workspace` bypass from runtime paths (explicitly require `/workspace` manifest + `chat_template_path` for `coentry2-3h` / `Muse-Glimmer-30B` inside container execution!).
  4. **`P1-2` (Confusable-Hardened Leakage Hash):** Apply the repo's `_H4_CONFUSABLE_MAP` + `NFKC` + hidden-Unicode stripping in the train/eval zero-leakage prompt hash check (zero silent near-duplicate Unicode bypass!).
  5. **`P1-3` (`_infer_is_benign`):** Fix benign vs adversarial classification so `benign_utility` items carrying `grading_context` are NEVER misclassified as adversarial (check explicit split/label/category field fail-closed!).
  6. **`P1-4` (Modal Profile Enforcement):** Replace private `_profile` + `None` default with explicit public `ahraz-arifuddin` profile enforcement (failing closed if `MODAL_PROFILE` or arg is unset/mismatched or `mlabs`!).
  7. **`P1-5` (Real Signature-Matched Tests + Watchdog/Eval-Loop Coverage):** Add unit tests exercising the real `HaloClient.credit_summary` 3-tuple adapter, Gemma-4 `<turn|>` + single-BOS tokenization, `benign_utility` with `grading_context`, `_H4_CONFUSABLE_MAP` leakage rejection, fail-closed workspace/template guard, and eval watchdog/budget cap teardown!
- Run ALL `wc-opti` tests `3x -I -B`, `-I -O -B`, `-I -B -W error` (bit-exact parity, `0` bare `assert`s), re-verify all 4 dry-runs (`--smoke-eval`, `--full-eval`, `--stage coentry2-3h`, `--stage flagship1-8h`), verify Modal `1.7.0` offline load, confirm `0` `halo-private` files in git & `wc-showcase#1 @ c027fc8a` untouched, and run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/wc-opti --safety-scan`.
- Commit cleanly on `wc-opti` and update `$HOME/Projects/expedition/scratch/HALO_COENTRY2_EVAL_PATCH_RECEIPT.md` with R9 Closure Table + new commit SHA.
- **Final Turn (`SOP-17`):** Post `<=8L / <=1,500 B` `[done]` message to `@coordinator` + `swarm_wait`.
