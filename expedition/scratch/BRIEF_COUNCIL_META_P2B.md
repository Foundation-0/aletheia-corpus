# Worker Brief: `council-meta-p2b` (Blinded 2-Arch H4 Pre-Spend Audit of Meta Wave-2 Phase-2b `100% muse-ember-1.0`, `$33.50` Hard Cap)

**Mission:** Run a rigorous, blinded, zero-shared-code, H4-compliant (`0` Claude!) 2-architecture pre-spend audit (`vibe mistral-large-4-0` + `hermes deepseek/deepseek-v4.1-flash-1017`; skip `opencode-go`) of Meta Wave-2 Phase-2b (`#7057`, receipt `$HOME/Projects/expedition/scratch/META_WAVE2_P2B_DESIGN_RECEIPT.md`) for **`CLEAR_FOR_LIVE_SPEND (P0: 0 | P1: 0)`**!

**Read Profile First (Bounded `<=120L`):** `$HOME/.gemini/config/plugins/aletheia-research/profiles/council-router.md`.

## Hard Safety, Privacy & Spend Guardrails
- **ZERO LIVE META API CALLS (`$0.00` spend)!**
- **NEVER read or copy `chabi/*`, `credentials.toml`, OR raw `staged/`/`staged_phase2/` API outputs into the snapshot!** Stage ONLY the Phase-2b runner, test script, manifest, dry-run JSON, `SHA256SUMS`, and receipt (PLUS a redacted sample of 20 prompt rows from `staged_phase2b/` if helpful — leaving real `staged_phase2b/` strictly `0700`/`0600`!) in `$HOME/.cache/aletheia-snaps/meta_p2b_audit/` (`chmod -R a-w`, then `chmod -R u+w` + `rm -rf` + confirm `SNAP_GONE=1` post-verdict!).
- **STRICT H4 (0 Claude)** & **Clean-Prompt Rule:** ZERO vendor/model/tier/CLI names inside external reviewer prompts!
- **NEVER run unbounded `grep -R`**.

## Adversarial Pre-Spend Checklist (Verify Host + Reviewers)
1. **Hard Budget Cap (`<= $33.50 <= $35.009188`):** Verify Wave-1 (`14` shards, `10,080` rows) worst-case cost (`$32.173642 <= $33.50`), Wave-2 (`10` shards) dynamic unlock strictly enforcing `spent + next_wc <= $33.50` (cannot overshoot `$35.009` even on worst-case token billing or retries!).
2. **`100% muse-ember-1.0` Lock:** Verify `muse-wonder-1.0` and `muse-spark-1.3` are hard-blocked (`0` calls possible), dynamic canary gate works, and Option A1 `run_meta_wave2.py` (`89125640`) + `staged/`/`staged_phase2/` remain untouched!
3. **Zero Seed Overlap:** Independently confirm `0` prompt ID / theorem seed overlap against Phase-1 (`5,604`) & Option A1 (`8,800`).
4. **Privacy (`HOLD_PRIVATE_TOS`) & Permissions:** Verify runner enforces `0700` dir / `0600` files (`NON600=0`), zero HF/git upload paths, zero key logging.
5. **Host Re-Verification:** Re-run `3x -I` dry-run + `test_meta_wave2_p2b.py` (with live `leanchecker --fresh RC=0`) + `sha256sum -c SHA256SUMS` + `$HOME/.local/bin/aletheia audit-check` (`PASS`, `PYCACHE=0`, `0` `/home/` leaks, `SNAP_GONE=1`).
6. **Outputs:**
   - Report: `$HOME/Projects/expedition/verification/reports/AUDIT_META_WAVE2_P2B_DEC06.md`
   - Critiques: `$HOME/Projects/expedition/scratch/BLIND_AUDIT_META_P2B_CRITIQUES.md`
   - Append concise verdict block to `$HOME/Projects/expedition/verification/AUDIT_LOG.md` (append only!).

### Final Turn Rule (`SOP-17`)
Post ONE concise `post_message` (`<= 8` lines, `<= 1,500 B`) with `[done]`, verdict (`CLEAR_FOR_LIVE_SPEND` / `HOLD` + `P0|P1|P2` per reviewer), budget/overlap/`0600`/`3x -I`/Lean/`audit-check`/`SNAP_GONE=1` receipts, report SHA-256, and paths, then call `swarm_wait(since=...)` in the SAME final turn.
