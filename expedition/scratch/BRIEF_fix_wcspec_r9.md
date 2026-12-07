# Surgical Fix for `wc-spec` (`2 P0 + 2 P1 + 3 P2` from `AUDIT_HALO_ORTHTRIAD_R8_DEC05.md`)

You are an Aletheia engineer (`$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md`).
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/reports/AUDIT_HALO_ORTHTRIAD_R8_DEC05.md` FIRST (bounded slice on `wc-spec @ 3f428625` ONLY!).

## Strict Isolation
- Edit **ONLY `wc-spec`**! Do NOT touch `wc-opti` (`run-halo-live-v2` is running live from `wc-opti @ 6504f6ef` right now!) and NEVER touch `wc-showcase#1`!
- `$0` spend, `0` Modal calls, `0` secrets printed/logged, H4 0-Claude.

## Exact Fixes in `wc-spec`
1. **`P0-1`:** `sft_lora_muse_glimmer_30b.yaml:13-14` — remove invalid `eval_dataset:` key (replace with `test_size: 0.1` matching HALO `v1.3.0` `HaloArgumentParser(allow_extra_keys=False)`!).
2. **`P0-2`:** `dpo_muse_glimmer_30b.yaml:9` — remove invalid `eval_dataset:` key (`test_size: 0.1`).
3. **`P1-1`:** `launch_meta_ft_orthtriad.py:938-941` — enforce fail-closed rejection of `eval_dataset:` (and verify YAML via real `HaloArgumentParser(allow_extra_keys=False)`!).
4. **`P1-2`:** `stage_meta_dec9_dryrun.py:287-290` — enforce fail-closed rejection of `eval_dataset:`!
5. Close any `wc-spec` P2s listed in `AUDIT_HALO_ORTHTRIAD_R8_DEC05.md` cleanly.
6. Add R5 regression tests proving ALL `wc-spec` YAMLs pass real `HaloArgumentParser(allow_extra_keys=False)` and any YAML with `eval_dataset:` is rejected fail-closed!
7. Run `3x -I -B` on `wc-spec` test suite + `halo.cli --dry_run` + `aletheia audit-check` PASS (`PYCACHE/LAKE/WEIGHTS=0`).
8. Commit & push cleanly to `wc-spec` (standalone `git -C ... push`). Write compact receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/WCSPEC_R9_FIX_RECEIPT.md` with exact commit SHA + SHA-256.
9. Post `<=8L / <=1,500 B` `[done]` message via `post_message` and immediately call `swarm_wait`. Zero `tool_calls=[]`!
