# Brief: `sync-portals-375-380` — Sync Portals `375–380` to Disk Ledgers (`SOP-7`) & Team Org Issues

## Mandate
Both `scout-p375-377` (`scratch/PORTAL_375_377_REPORT.md`) and `scout-p378-380` (`scratch/PORTAL_378_380_REPORT.md`) have completed and retired.
Perform ONE clean, zero-conflict sequential sync:
1. Read ONLY the ready-to-append ledger snippets and executive summaries from `$HOME/Projects/expedition/scratch/PORTAL_375_377_REPORT.md` and `$HOME/Projects/expedition/scratch/PORTAL_378_380_REPORT.md`.
2. Append Portals `375–380` cleanly into `$HOME/Projects/expedition/cartography/frontier_portals.md`, append `EXP-P375..P380` into `$HOME/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md`, and append a single concise archival row to `$HOME/Projects/expedition/verification/AUDIT_LOG.md` (preserving existing lines verbatim — append-only!).
3. Verify `isPrivate == true` on `Foundation-0/wc-opti` and `Foundation-0/wc-spec`, then post ONE concise, collaborator-ready **Portal Augmentation Digest (`P375–P380`)** comment on:
   - `Foundation-0/wc-opti#1` (covering `P375` 0-axiom quotient Lean certs for `OptiEquiv.lean`, `P376` SM90 Machete / Humming row-0 quant kernel audit + read-only GDN tree, and `P379` `PocketRL` `ActGRA` + `vLLM` aliasing `-84%` RLVR mem stacking with `P3` `grpo_tree_plan`!)
   - `Foundation-0/wc-spec#1` (covering `P379` `PocketRL` `ActGRA` `-84%` RLVR mem + `4-bit RoundingRemainder` + `rstation_p40` `+21.4pp` prompt effect fused into `P4`, `P377` `LeMat-GenBench` Anti-Goodhart KL/Hull gate guarding `R_lex`, `P375` `crt12` `T4` CRT bridge, and `P378`/`P380` clean-room formal-math proof patterns with strict `P380` `license:null` quarantine!)
   - ZERO internal IDs (`Track S*`, `EXP-Q*`, `SOP-*`, `CS-*`, `AUDIT-*`, `[REDACTED_EXCLUDED:peer_doc]`), ZERO `/home/` paths, ZERO secrets in GitHub issue comments!
4. Run `audit-check` on the modified tail/comments (bounded, `0` findings!), and post a `<=6`-line `[done]` receipt to `@coordinator` with updated ledger SHA-256s + both Issue comment URLs, then call `swarm_wait` in the same final turn!

## Load Profile First
Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/shipper.md`.

## Strict Rules
- CPU-only (`CUDA_VISIBLE_DEVICES=""`), `PYTHONDONTWRITEBYTECODE=1`, standalone `gh` commands (no chaining).
- Note: Do NOT touch `wc-opti` or `wc-spec` git working trees (other Modal workers are active on them) — ONLY post the `gh issue comment`s on `#1` and update `expedition/` ledgers!
