# Worker Brief: `s199-r3-patch` — Final Surgical R3 Closure Patch (`1H / 3M / 3L`) for Track S199 (`jasontitus/loopedqwen` Form-A PR + Inbound `sililoop`)

## Mission & Strict Resource Constraints
- **CPU-ONLY SURGICAL FINAL PATCH (~4 min).** NEVER touch GPU (`CUDA_VISIBLE_DEVICES=""`), multi-GB downloads, `epistemic_rag.sqlite`, `track-s194*`, or push externally (`external_pr_opened=false`).
- **HARD `NO-CLAUDE` RULE:** NEVER invoke Claude anywhere.
- **ZERO internal expedition/swarm IDs** (`Track S*`, `EXP-Q*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `#49xx`, `unix_home_path`) anywhere in outbound patch or `PR_DRAFT_LOOPEDQWEN.md`!

## Mandatory Source
- Read `$HOME/Projects/expedition/verification/reports/AUDIT-S199-LOOPEDQWEN-R2.md` (`sha256: fb80ec27...`) lines covering `R2-H1`, `R2-M1..M3`, and `R2-L1..L3` (`rg -n "R2-H1|R2-M1|R2-M2|R2-M3|R2-L1|R2-L2|R2-L3"` + `<= 80L` slices).

## Exact 7-Item Surgical Closure Checklist
1. **`R2-H1` (HIGH — Packed-Batch Sequence-Boundary `thinking_mask` + `ForCausalLM.forward` + Explicit Override):**
   - Fix `compute_thinking_token_mask` (`loop_guards.py:90-114`) so in 1D flattened vLLM packed batches it resets thinking state cleanly at sequence boundaries (using `positions == 0` / `cu_seqlens` reset mask, zero bleed from seq A into non-thinking seq B — reproduce and verify `0.0` diff on non-thinking seq B!), AND handles tagless decode slices cleanly (only infer tag-based thinking when `<think>`/`</think>` tokens or explicit `thinking_mask` are provided; document/guard tagless continuation honestly!).
   - Forward `thinking_mask` through `ForCausalLM.forward` AND let an explicit `thinking_mask` tensor override default `cd_thinking_buf=0` cleanly (zero `.item()`, `torch.compile(fullgraph=True)` verified!).
2. **`R2-M1` (MED — Launcher `EXTRA` Argument Validation):**
   - Harden generated `looped-qwen-cuda` launcher in `install_cuda.sh:212-246` to reject ALL spellings of TP override in `EXTRA` (`-tp`, `--tp`, `--tp=*`, `--tensor-parallel-size`, `--tensor-parallel-size=*`, `--tensor_parallel_size`, `--tensor_parallel_size=*` whenever value `!= 1`). Add unit test!
3. **`R2-M2` (MED — Atomic `sync_loop_cd_buffers` Before Weight Commit):**
   - Validate all `sync_loop_cd_buffers` parameters BEFORE committing adapter weights in `load_loop_adapters` / `reload_loop_adapters` so a bad config/sync NEVER leaves `0.1544` torn weights behind! Add unit test verifying `0.0` diff on sync failure!
4. **`R2-M3` (MED — Inbound `sililoop_inbound_proto.py:324` Zero-Norm Riccati Guard):**
   - Fix `n_prev <= 1e-12` bypass in `sililoop_inbound_proto.py:324` (`step=3.0` when `n_prev == 0` must be damped/bounded identically to `loop_guards.py`!). Add unit test!
5. **`R2-L1..L3` (LOW):**
   - `R2-L1`: Handle omitted `T_max` (`None`) cleanly without crashing or mis-clamping.
   - `R2-L2`: Fix 62-char truncated SHA-256 at `STAGE1_VERDICT.json:52` (full 64 hex chars!).
   - `R2-L3`: Clarify Flash absent-`version` metadata note & replace `~/` in `README` if flagged.
6. **Full Re-Verification & Hygiene:**
   - Regenerate `loopedqwen_p1_form_a.patch` (matching `git diff` 100%) & `PR_DRAFT_LOOPEDQWEN.md` (`0` internal IDs, `0` leaks).
   - Run `HF_HUB_OFFLINE=1 test_vllm_flash_plugin.py`, `3x -I test_loop_guards_and_compat.py` (incl. `torch.compile(fullgraph=True)`, packed-batch zero-bleed test, `EXTRA` TP reject test, atomic sync failure test), `3x -I test_s199_inbound.py`, and `pytest` — ALL PASS & bit-identical!
   - Regenerate `STAGE1_VERDICT.json` & `STAGE1_REPORT.md` (with 7-row R2->R3 closure table).
   - Run `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s199-loopedqwen-symbiosis" --scripts --safety-scan --include-host-hygiene --strict-ancestors` -> **`PASS (0 leaks, 0 bare asserts, 0 AST_DUP_DEF)`**.
   - Append R3 remediation receipt to `verification/AUDIT_LOG.md`.

## Mandatory Completion Handoff (`SOP-17`)
- Keep worker context `< 250K` tokens.
- Post `<= 12`-line `[done]` receipt to `@coordinator` via `post_message` (confirming `7/7` R2 findings closed, `fullgraph=True`, `3x -I` + `pytest` + `audit-check` PASS, new patch & verdict SHA-256s) AND call `swarm_wait` in the **same final turn**!
