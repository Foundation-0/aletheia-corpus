# Blinded Pre-Spend Read-Only Hotfix Audit — Round 5 (`EXP-SGQ4-V2B-1`)

You are an independent read-only technical auditor verifying a targeted post-failfast hotfix on the staged inference-only orthogonal weight-space braid sweep pipeline in CWD. Do NOT modify any files.

## Targeted Hotfix Summary
During live preflight (57.6s fail-fast, `$0.1104` ledger bound, `0` active apps post-teardown), live `Qwen/Qwen4-35B-A3B` shard `model-00032-of-00033.safetensors` was found to co-pack a read-only PLE tensor alongside a LoRA target weight (identical to the 8 rewritten shards in Stage-1/1B/V2). The Round-4 guard rejected any shard *containing* a PLE key even though zero PLE tensors were mutated.

## Exact Changes Made
1. `modal_sgq4_v2b1_braid.py` (`merge_braid_adapters_into_safetensors_dir`):
   - Computes exact pre-merge raw-byte SHA-256 (`t.detach().cpu().contiguous().view(torch.uint8).numpy().tobytes()`) of every `.ple.` / `ple_embedding` tensor inside each touched shard.
   - Continues to fail closed (`ERR_BRAID_PLE_FORBIDDEN`) if any LoRA target matches a PLE key.
   - Re-hashes every co-packed PLE tensor post-merge and fails closed (`ERR_BRAID_PLE_MUTATED`) if any byte changes (`ple_shards_modified == 0` cryptographically verified; reports `ple_tensors_verified_bit_exact`).
2. `PREREG_SGQ4_V2B1_BRAID.json` & `modal_sgq4_v2b1_braid.py`:
   - Reduced `timeout_seconds` from `2340` -> `2280` (`$4.3700` worst-case + `$0.1104` prior fail-fast = `$4.4804 <= $4.50` cumulative cap; `$32.0539 <= $107.00` global cap).
3. `test_sgq4_v2b1_braid.py`:
   - Verifies BF16 co-packed PLE bit-exact survival (`ple_shards_modified == 0`, `ple_tensors_verified_bit_exact == 1`, `torch.equal == True`) AND fail-closed `ERR_BRAID_PLE_FORBIDDEN` when a LoRA target touches a PLE module; `5/5 PASS` across `3x -I -B` bit-identical runs; `artifacts/v2b1_dry_run_plan.json` & `artifacts/v2b1_test_report.json` regenerated.

## Verification Task
Verify the targeted hotfix introduces ZERO P0/P1 defects (BF16 `view(torch.uint8)` byte hashing, PLE invariance, budget cap `$4.4804 <= $4.50`, prereg/dry-run/test consistency).
End with exact severity counts `P0=<int> | P1=<int> | P2=<int> | P3=<int>` and final single-line verdict:
- `VERDICT: CLEAR_FOR_LIVE_SPEND (0|0)` (if P0==0 and P1==0), OR
- `VERDICT: HOLD (<P0>|<P1>)`.
