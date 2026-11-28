# Worker Brief: `s199-r2-fix` — Close ALL R1 Audit Findings (`5H / 7M / 4L`) in Track S199 (`jasontitus/loopedqwen` Form-A PR + Inbound `sililoop`)

## Mission & Strict Resource Constraints
- **CPU-ONLY PURE-PYTHON/PYTORCH REMEDIATION (TINY MOCKS ONLY).** NEVER touch GPU (`CUDA_VISIBLE_DEVICES=""`), multi-GB model downloads, `epistemic_rag.sqlite`, `track-s193*`, or `track-s194*` (`s194-r2-fix-gpu` holds the GPU lock!).
- **HARD `NO-CLAUDE` RULE:** NEVER invoke Claude anywhere.
- **DO NOT push or open any external PR yet!** Keep changes strictly local inside `$HOME/.cache/p241-loopedqwen-pr/` and regenerate `$HOME/Projects/expedition/track-s199-loopedqwen-symbiosis/` (`loopedqwen_p1_form_a.patch`, `PR_DRAFT_LOOPEDQWEN.md`, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md`) for R2 external closure audit (`0H/0M`)!
- **ZERO internal expedition/swarm IDs** (`Track S*`, `EXP-Q*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `#48xx`/`#49xx`, `unix_home_path`) anywhere in outbound patch or `PR_DRAFT_LOOPEDQWEN.md`!

## Mandatory Source
- Read `$HOME/Projects/expedition/verification/reports/AUDIT-S199-LOOPEDQWEN-R1.md` (`sha256: 0819e47b...`) in bounded slices (`<= 120L`) and close **ALL `16/16` findings (`5H / 7M / 4L`)**!

## Exact 16-Item Closure Checklist
1. **5 HIGH Blockers (`H1`–`H5`):**
   - **`H1`:** Enforce the `TP=1` guard inside the generated `looped-qwen-cuda` launcher script (not just the installer!).
   - **`H2`:** Make `reload_loop_adapters` / `update_slices_` strictly **atomic** (validate + stage ALL replacement tensors BEFORE touching live weights; on ANY failure, leave live weights 100% unmodified with zero `0.292 -> 0.0` corruption!). Add explicit negative unit test reproducing failed mid-reload verifying live weights stay bit-exact!
   - **`H3`:** Make `LoopConfig.from_metadata` and `FlashLoopConfig.from_metadata` handle BOTH flat JSON metadata AND nested `T_max` metadata cleanly (zero `TypeError`!). Test both schemas!
   - **`H4`:** Address vLLM `thinking=False` gating cleanly — either support per-request / per-token mask (`thinking_mask` tensor) OR document & guard mixed-batch requests explicitly (fail-closed or per-request tensor gating so non-thinking requests never inherit a global `thinking=True` buffer!).
   - **`H5`:** Make `loop_guards.py` **100% `torch.compile(fullgraph=True)` / CUDA-Graph safe** — replace ALL `.item()` / Python-bool control-flow syncs in hot forward paths with pure tensor operations (`torch.where`, `torch.clamp`, tensor masks)! Add a `torch.compile(fullgraph=True)` (or graph-capture/zero-`.item()` AST + trace) regression test!
2. **7 MED Findings (`M1`–`M7`):**
   - **`M1`:** Refresh `cd_omega_buf` & `cd_thinking_buf` cleanly on adapter hot-swap.
   - **`M2`:** Handle `"none"` startup cleanly so `_loras_topology_frozen` state is consistent and deterministic.
   - **`M3`:** Clamp `residual_gates` safely and properly initialize/reset `LoRALinear` `_max_slot` (never uninitialized/sticky).
   - **`M4`:** Reject shape mismatch in `allow_partial=False` strictly BEFORE `.copy_()` (zero silent broadcasting!).
   - **`M5`:** Fix Riccati `n_prev <= 1e-12` zero-norm guard, preserve outlier RMS without distorting non-outlier scale, and cleanly wire opt-in `EchoLock` halting with unit tests.
   - **`M6`:** Sync exact `53.79 GB` figure in `PR_DRAFT_LOOPEDQWEN.md` AND add guard-enabled vLLM mock tests!
   - **`M7`:** Fix inbound `sililoop_inbound_proto.py`: eliminate `+0.288` `kl_tail` clamp bias, handle `tau` for `T=2` and `T > T_train` cleanly, and make `PreFoldedHotSwapLinear` swap strictly atomic!
3. **4 LOW Findings (`L1`–`L4`):** Fix Wagner approximation/f16 `inf`/`NaN` guard (`L1`), README env table + `run_mlx` omega override (`L2`), test/CLI polish (`L3`), and clean outbound leak boundary (`L4`).
4. **Full Re-Verification & Hygiene:**
   - Regenerate `loopedqwen_p1_form_a.patch` & `PR_DRAFT_LOOPEDQWEN.md` (`0` internal IDs, `0` leaks).
   - Run `HF_HUB_OFFLINE=1` upstream `test_vllm_flash_plugin.py`, `3x -I` `test_loop_guards_and_compat.py`, `3x -I` `test_s199_inbound.py`, and `pytest` — ALL PASS & bit-identical!
   - Regenerate `STAGE1_VERDICT.json` & `STAGE1_REPORT.md` (with 16-row R1->R2 closure table).
   - Run `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s199-loopedqwen-symbiosis" --scripts --safety-scan --include-host-hygiene --strict-ancestors` -> **`PASS (0 leaks, 0 bare asserts, 0 AST_DUP_DEF)`**.
   - Append R2 remediation receipt to `verification/AUDIT_LOG.md`.

## Mandatory Completion Handoff (`SOP-17`)
- Keep worker context `< 300K` tokens (`rg -n`, `<= 120L` slices).
- Post `<= 12`-line `[done]` receipt to `@coordinator` via `post_message` (confirming `16/16` R1 findings closed, zero `.item()` in hot forward path, atomic reload verified, `3x -I` + `pytest` + `audit-check` PASS, new patch & verdict SHA-256s) AND call `swarm_wait` in the **same final turn**!
