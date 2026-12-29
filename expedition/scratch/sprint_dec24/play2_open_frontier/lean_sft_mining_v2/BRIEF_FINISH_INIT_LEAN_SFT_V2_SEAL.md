# Brief: Finalize & Seal Staged `init-lean-437-sft-v2` Release + Deliverable + Clean Temp Dir

## Context
The mining & verification pass completed ALL 7 included Apache-2.0 `Foundation-0/math0` studies (`97/97` restored modules compiled, `26/26` CLI failure+repair pairs verified, `9/9` miner tests passed in all 3 R4 modes) and wrote `data/`, `sources/`, `LICENSE`, `NOTICE_UPSTREAM_LICENSE.txt`, `README.md`, and `verification_receipt.json` into `[REDACTED_SECRET:unix_home_path]/hf-releases/init-lean-437-sft-v2/`, then hit wall-clock timeout right before sealing `SHA256SUMS`, running `apros`, deleting `[REDACTED_SECRET:unix_home_path]/lean437v2.XlfvoRvb`, and writing the summary report.

## Fast Finish Checklist (No Lean Rebuilds Needed — Target <= 30 Turns!)
1. **Inspect existing staged release & deliverable:**
   - Check files in `[REDACTED_SECRET:unix_home_path]/hf-releases/init-lean-437-sft-v2/` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/lean_sft_mining_v2/deliverable/`.
   - Read `verification_receipt.json` (summary fields) and `README.md` in `[REDACTED_SECRET:unix_home_path]/hf-releases/init-lean-437-sft-v2/`.
2. **Leak & Path Scrubbing (STRICT):**
   - Scan ALL files in `[REDACTED_SECRET:unix_home_path]/hf-releases/init-lean-437-sft-v2/` (including `verification_receipt.json`, `README.md`, `data/*.jsonl`, `NOTICE_UPSTREAM_LICENSE.txt`) AND in `deliverable/` for forbidden strings: `[REDACTED_SECRET:unix_home_path]`, `lean437v2.`, `aletheia`, `LPI-`, `SOP-`, `CS-`, `EXP-Q`, `Track S`, `AUDIT-`, `Co-Authored-By`, `astra`, `opus`, `glm-5`, `hy4`, `codex`, `claude`.
   - If ANY path like `[REDACTED_SECRET:unix_home_path]/...` or `lean437v2.XlfvoRvb` leaked into `verification_receipt.json`, `README.md`, or `deliverable/`, replace it cleanly with relative paths (e.g. `sources/...`) without altering any measured counts or SHA-256 hashes of `data/` or `sources/` files! (If `verification_receipt.json` contains hashes of other files, re-verify them after any scrub.)
3. **Mandatory `apros` Gate:**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` if edits are needed.
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict` on `[REDACTED_SECRET:unix_home_path]/hf-releases/init-lean-437-sft-v2/README.md` AND on `deliverable/README.md` (if present; create/update if missing). Fix any failures/warnings cleanly until BOTH pass `0 failure(s), 0 warning(s)` while preserving every exact number from `verification_receipt.json`!
4. **R4 Miner Test Verification:**
   - Run the miner's unit tests inside `deliverable/` in all 3 R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONDONTWRITEBYTECODE=1`) and confirm 100% PASS with zero `__pycache__` left behind.
5. **Seal `SHA256SUMS` & Clean Up Temp Dir:**
   - Generate/update `SHA256SUMS` inside `[REDACTED_SECRET:unix_home_path]/hf-releases/init-lean-437-sft-v2/` (covering every file except `SHA256SUMS` itself, sorted cleanly) and verify `sha256sum -c SHA256SUMS` is 100% OK.
   - Generate/update `SHA256SUMS` inside `deliverable/` (confirming `WEIGHTS=0` and zero stray build dirs) and verify `sha256sum -c SHA256SUMS` is 100% OK.
   - Delete temporary scratch workspace `[REDACTED_SECRET:unix_home_path]/lean437v2.XlfvoRvb` (`rm -rf [REDACTED_SECRET:unix_home_path]/lean437v2.XlfvoRvb`) and confirm it is gone!
   - Do NOT upload to HF or push any git PR yet (independent blinded audit runs next!).
6. **Write Summary Report:**
   - Write a concise, exact report (<= 55 lines) to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/lean_sft_mining_v2/ASTRA_INIT_LEAN_SFT_V2_REPORT.md`
     Include: exact list of the 7 included studies (`#438`–`#445` commits/PRs, zero `Classical.choice`) & 6 excluded studies (exact `Classical.choice` gate), exact counts from `verification_receipt.json` (total exercises, per-task-type breakdown, train/val/test split counts, `97/97` restored modules compiled, `26/26` CLI pairs verified, total size/tokens), R4 test pass count, leak scan `0`, `SHA256SUMS` counts & hashes (HF release & deliverable), `apros 0/0`, and confirmation `[REDACTED_SECRET:unix_home_path]/lean437v2.XlfvoRvb` deleted.
