# 12h Math Collaborator Portals Pulse (Iteration 3): `1337isnot1337/*`, `mgpai22/*`, `dcherrera/*`

Run a disciplined, complete collaborator portal diff and interposition pass (`SOP-9/10/18/19/23/26`, `K-11` full-text reads, `PRIV=0`, `0` host paths leaked, `0` `lake build`s).

## Inputs
- State file: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/collaborator_portals_state.json`
- Interposition tool: `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title ... --text ... --json`
- Target ledgers in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/`: `collaborator_portals_state.json`, `frontier_portals.md`, `CONVERGENCE_WEAVES.md`, `EXPERIMENTATION_QUEUE.md` (enforce `<=25` open WIP!), `UPSTREAM_PR_QUEUE.md`.

## Tasks
1. **Enumerate Public Repos, Non-Main Branches, Open PRs, Recent Commits & Replies (`isPrivate==false` ONLY):**
   - Users: `1337isnot1337`, `mgpai22`, `dcherrera`.
   - Diff against `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/collaborator_portals_state.json` to find EVERY new repo, commit on `main` or non-`main` branches, open PR, or collaborator comment/review on any of our open PRs (especially `1337isnot1337/alpoge-lean-deobfuscated`, `1337isnot1337/solved-conjectures`, `mgpai22/math#2`, `dcherrera/Foundry#81`).
2. **Full-Text Excavation (`K-11`) & 7-Pillar Interposition (`SOP-19`):**
   - For EVERY newly pushed solve or meaningful commit/reply, fetch and read the FULL text (0 skimming!) — clone read-only to `$HOME/.cache/aletheia-work/collab_pulse_i3_<name>` if needed and `rm -rf` before exiting!
   - Strip labels (`Stage A -> B`) and run `portal_ingest_interpose.py` across our 7 pillars to check exact-operator convergences against `Foundation-0/*` and `Moissanite-Labs/*`.
3. **Update State & Ledgers (`SOP-7`):**
   - Update `collaborator_portals_state.json` with exact new SHAs/timestamps/branch counts.
   - Append concise entries for any genuine new discoveries or replies to `frontier_portals.md`, `CONVERGENCE_WEAVES.md`, `EXPERIMENTATION_QUEUE.md` (keeping `<=25` open WIP), and `UPSTREAM_PR_QUEUE.md`.
   - **Important policy:** Do NOT open any new 3rd-party PRs in this pulse (if `1337isnot1337` posted an explicit review/directive on one of our open PRs, flag it clearly as `ACTION_READY_1337` in the receipt; hold any `mgpai22` / `dcherrera` PR proposals for PI sign-off).
4. **Verification & Receipt:**
   - Run `$HOME/.local/bin/aletheia audit-check` on any modified/new markdown/json/python files under `scratch/collab_pulse_iter3/`.
   - Remove all temp clones under `$HOME/.cache/aletheia-work/collab_pulse_i3_*`.
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/collab_pulse_iter3_receipt.txt` (`<=25` lines) listing: delta counts per user (`1337isnot1337`, `mgpai22`, `dcherrera`), any replies on our PRs (`mgpai22/math#2`, `dcherrera/Foundry#81`, `1337isnot1337/*`), top new solves/convergences, `AUDIT_CHECK=PASS`, and `CLEANUP_OK`.
