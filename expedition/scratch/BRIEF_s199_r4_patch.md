# Worker Brief: `s199-r4-patch` — Final 3-Minute Surgical R4 Patch (`1H / 2M / 4L`) for Track S199 (`jasontitus/loopedqwen` Form-A PR)

## Mission & Strict Constraints
- **CPU-ONLY SURGICAL FINAL PATCH (~3 min).** NEVER touch GPU (`CUDA_VISIBLE_DEVICES=""`), Claude, or push externally (`external_pr_opened=false`).
- **ZERO internal expedition/swarm IDs** (`Track S*`, `EXP-Q*`, `KG-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `#49xx`, `unix_home_path`) anywhere in outbound patch or `PR_DRAFT_LOOPEDQWEN.md`!

## Mandatory Source
- Read `$HOME/Projects/expedition/verification/reports/AUDIT-S199-LOOPEDQWEN-R3.md` (`sha256: 57188afc...`) lines covering `R3-H1`, `R3-M1`, `R3-M2`, `R3-L1..L4` (`rg -n "R3-H1|R3-M1|R3-M2|R3-L1|R3-L2|R3-L3|R3-L4"` + `<= 60L` slices).

## Exact 7-Item Surgical Closure Checklist
1. **`R3-H1` (`HIGH` — Exact Contiguous-Sequence Boundary `positions[i] != positions[i-1] + 1` + `query_start_loc`):**
   - In `compute_thinking_token_mask` (`loop_guards.py:135-141`), mark token `i > 0` as a new sequence boundary whenever **`positions[i] != positions[i - 1] + 1`** (this single pure-tensor rule catches `positions == 0`, backwards drops, equal decode positions `[45, 45]`, AND forward jumps `[45, 120]` / `[0, 1, 2, 12]` with ZERO `.item()` host syncs and `torch.compile(fullgraph=True)` intact!) AND consume `query_start_loc` / `cu_seqlens` when provided! Add unit tests for `[45, 120]`, `[45, 45]`, and `[0, 1, 2, 12]` proving `0.0` req-B bleed!
2. **`R3-M1` (`MED` — Catch Argparse `--tensor` Prefix in `install_cuda.sh`):**
   - Reject ANY flag starting with `-tp`, `--tp`, `--tensor` (including `--tensor 2`, `--tensor=2`, `--tensor-p*`, `--tensor_p*` whenever value != `1`) AND guard `shift` cleanly so missing arg never hits bash `set -u` unbound `$1` (`R3-L3`)! Add test!
3. **`R3-M2` (`MED` — First-Load `SlicedLoRALinear.__init__` / `_stage` Slice-Width Validation):**
   - Enforce strict slice-width validation inside `SlicedLoRALinear.__init__` and first-load `_stage` (rejecting `(1, 4)` silent broadcast on `out_proj.lora_b` with `ValueError`!). Add negative unit test!
4. **`R3-L1..L4` (`LOW`):**
   - `R3-L1`: Reject `NaN`/`inf` in `set_loop_cd_omega` (`not math.isfinite`).
   - `R3-L2`: Validate `cu_seqlens` monotonic & in-range (`0..N`) cleanly (reject out-of-range instead of silent clamp).
   - `R3-L3`: Safe `shift` arg-count check before `$2` in launcher bash script.
   - `R3-L4`: Stage new config fields in `refresh_loop_cfg_from_ckpt_json` before mutating object atomically.
5. **Full Re-Verification & Hygiene:**
   - Regenerate `loopedqwen_p1_form_a.patch` (exact `git diff`), `PR_DRAFT_LOOPEDQWEN.md`, `STAGE1_VERDICT.json`, `STAGE1_REPORT.md` (with 7-row R3->R4 table).
   - Run `HF_HUB_OFFLINE=1 test_vllm_flash_plugin.py`, `3x -I test_loop_guards_and_compat.py` (incl. `fullgraph=True`), `3x -I test_s199_inbound.py`, `pytest`, and `aletheia audit-check` PASS (`0` leaks/asserts/dups/`PYCACHE`).
   - Append R4 remediation receipt to `verification/AUDIT_LOG.md`.

## Mandatory Completion Handoff (`SOP-17`)
- Keep worker context `< 200K` tokens.
- Post `<= 12`-line `[done]` receipt to `@coordinator` via `post_message` (confirming `7/7` R3 findings closed, `fullgraph=True`, `3x -I` + `pytest` + `audit-check` PASS, new patch & verdict SHA-256s) AND call `swarm_wait` in the **same final turn**!
