# Assignment: SiliGoedel-V3 R4 ~25-Line Final Hotfix (`0` P0, Close Final 2 P1 + 5 P2, `$0`)

## Inputs (`<=120L` slices)
- R3 Audit Report: `$HOME/Projects/expedition/verification/reports/AUDIT_SILIGOEDEL_V3_R3_DEC05.md` (`sha256: 192f5b52...`)
- Staging Dir: `$HOME/hf-releases/SiliGoedel-V3` (`0` weight edits, keep `[PRE-AUDIT / LIVE-PREVIEW]`, `apros` preserved!).

## Mandatory Final Closures (`2/2 P1 + 5/5 P2`, ~25 lines total!)
1. **`P1-1` (`hf download --local-dir` `.cache/huggingface/*`):**
   - Exempt `.cache/huggingface` directory cleanly in `verify` (still rejecting symlinks, `..`, arbitrary dotfiles, and `__pycache__`, while keeping `.gitattributes` + `.cache/huggingface/*` safe so real `hf download ahrazzle/SiliGoedel-V3 --local-dir . && python3 verify_siligoedel_v3.py .` PASSES out of the box!). Add explicit `R5` tests verifying `.cache/huggingface/download/...` PASSES while `.evil` / `.cache/evil` REJECTS!
2. **`P1-2` (`run_audit_lean()` Prompt Anchoring):**
   - Anchor `run_audit_lean()` strictly against canonical `PURE_INIT_LEAN_PROMPTS`: require exact `len == 6`, exact matching problem IDs, and exact canonical theorem statement match for every entry (rejecting truncated `4/4` teacher lists AND `True := by trivial` statement substitutions!). Add explicit `R5` tests for BOTH!
3. **`P2-1..5`:** Close all 5 P2s cleanly: sanitize `os.walk` error echoes, reject empty unexpected dot-dirs, align `bench-3pass` `7.70`/`min_lean=1`, handle `s!r`, clean `PATH` for `lean`.
4. **Verify & Push Live:**
   - Resync `SHA256SUMS` (`3/3` LFS untouched), verify `3x -I` (`verify`, `selftest`, `audit-lean` `4/6->2/6->3/6`), `R5` (incl. `.cache/huggingface` & `run_audit_lean` anchoring!), `publish_hf_artifact.sh 9/9 PASS`, `audit-check --safety-scan --include-host-hygiene PASS`.
   - Upload updated `verify_siligoedel_v3.py` + `SHA256SUMS` (and `README.md` if touched) to `ahrazzle/SiliGoedel-V3` (`17/17` parity!).
   - Write receipt to `$HOME/Projects/expedition/scratch/SILIGOEDEL_HOTFIX_R4_RECEIPT.md` (`sha256sum`).
   - Final turn: `post_message` (`<=8L`, `<=1500 B`, `[done]`, new live HF commit SHA, `2/2 P1 + 5/5 P2` closure proof, `3x -I` + `R5` + `publish` verdicts, receipt path + SHA-256) AND call `swarm_wait` in the same turn.
