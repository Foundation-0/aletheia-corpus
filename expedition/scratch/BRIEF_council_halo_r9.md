# Brief: `council-halo-r9` — Blinded Multi-Arch Tier-P1 R9 Pre-Spend Audit of `wc-opti @ 556fbd95` (`$0`)

Read `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md` first (keep context `<300K`, `<=120L` slices, `PYTHONDONTWRITEBYTECODE=1`, `H4` ZERO Claude!).

## Target Under Audit (`$0`, Read-Only, ZERO Live Modal/WC Calls!)
- Repo: `$HOME/Projects/wc-opti` (`feat/orthtriad-qsi-gate-p441 @ 556fbd95fc829e9aa963edb9f9d65f5468dc3bca`)
- Changed files (`6` files, `+3530/-9`): specifically `modal_halo_orthtriad_h200.py`, `eval_orthtriad_wc.py`, `modal_halo_eval_h200.py`, `test_halo_coentry2_and_eval.py`, and related gate files.
- Receipt: `$HOME/Projects/expedition/scratch/HALO_COENTRY2_EVAL_PATCH_RECEIPT.md` (`bc32e7a7`).
- Verify `wc-showcase#1 @ c027fc8a` untouched and `0` `halo-private` third-party files committed to `wc-opti` git!

## Mandatory Execution (`SOP-11` + `H4` + Clean-Prompt/Snapshot)
1. **Host Independent Verification (`$0`, CPU-Only, `0` Live Modal/WC Calls):**
   - Confirm `wc-opti` HEAD == `556fbd95fc829e9aa963edb9f9d65f5468dc3bca` (`git status --short` clean) and confirm `0` `halo-private` files committed.
   - Re-run `test_orthtriad_qsi_gate.py` (`26/26`) and `test_halo_coentry2_and_eval.py` (`8/8` R5 controls) `3x -I -B`, `-I -O -B`, `-I -B -W error` (bit-exact parity, `0` bare `assert`s).
   - Re-run dry-runs (`--smoke-eval`, `--full-eval`, `--stage coentry2-3h`, `--stage flagship1-8h`) confirming `ahraz-arifuddin` ONLY (`mlabs` rejected!) and exact caps (`$0.50/$2.00/$13.62`).
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/wc-opti --safety-scan`.
2. **Blinded Multi-Arch External CLI Panel (`H4` 0-Claude, Tier-P1 Pareto):**
   - Stage clean read-only snapshot at `$HOME/.cache/aletheia-snaps/halo_r9_audit/` containing the 6 changed/added files from `556fbd95` (ZERO model/vendor/tier/CLI names or prior verdicts in snapshot or prompts!).
   - Dispatch 2 independent non-Claude CLIs via `$HOME/.gemini/config/plugins/aletheia-research/scripts/ext_worker_run.py`:
     1. `hermes` (`deepseek/deepseek-v4.1-flash-1017`)
     2. `vibe` (`mistral-large-4-0`, RO `--thinking low --enabled-tools read_file --max-turns 35 --time-limit 360`)
   - Adversarial audit focus (pre-live-spend):
     - Modal `halo-private @ 2e91de0e` build-time overlay safety: path traversal/symlink escapes, stale `__pycache__`, `Gemma-4` + `Muse-Glimmer` compatibility, `jinja-templates/muse-glimmer/muse-glimmer-reasoning-effort.jinja` & `MuseHeadTransform` resolution inside container `/workspace`, `OrthTriadError`/`HaloStageError` pickle safety (`protos 0..5`).
     - Base-vs-LoRA live eval soundness (`eval_orthtriad_wc.py` + `modal_halo_eval_h200.py`): `disable_adapter()` genuinely reverts LoRA weights (and check PEFT/Gemma-4/Muse-Glimmer compatibility!), zero train/eval prompt leakage, exact `Fraction` McNemar `(b, c)` & binomial p-value & Wilson 95% CI formulas (no swapped `b/c` or off-by-one!), live White Circle `halo-grpo` 3-policy payload/response parsing (fail-closed on HTTP error/partial policy/missing score!), strict `max_wc_calls` & `max_modal_usd` caps, `ahraz-arifuddin` profile lock (`mlabs` blocked!), zero secret leaks!
   - Clean up snapshot post-verdict (`chmod -R u+w`, `rm -rf`, `rmdir`, confirm `SNAP_GONE=1`).
3. **Report & Final Turn (`SOP-17`):**
   - Write `$HOME/Projects/expedition/verification/reports/AUDIT_HALO_R9_DEC05.md`, `$HOME/Projects/expedition/scratch/BLIND_AUDIT_HALO_R9_CRITIQUES.md`, and append to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
   - Run `audit-check` on the report.
   - Post `<=8L / <=1,500 B` `[done]` verdict (`CLEAR_FOR_LIVE_SPEND` / `BLOCK_SPEND`, `P0|P1|P2` counts, report path + SHA-256, `SNAP_GONE=1`) + `swarm_wait`.
