# Brief: `SOP-8` Archival Sync — `Foundation-0/aletheia-corpus` Pass `#115`

## Mission
Run a clean, deterministic, secret-scrubbed **`SOP-8` archival sync (`Pass #115`)** of `Foundation-0/aletheia-corpus` (`corpus/bulk-initial-import`, currently at Pass `#114` `a4b9c18617c594c2b6558b0bd2233d2c4bb09e8a`) capturing ALL Dec-04 Wave 2 reports, verifiers, Pure-`Init` Lean proofs (`ThirdOrderPrinciple.lean` `13/13 []`), receipts, ledgers, `PRE_COMPACT_CHECKPOINT_DEC04_WAVE2.md`, and audit reports!

## Hard Guardrails (`SOP-8` + `SOP-20`)
- Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/shipper.md` (or check `$HOME/Projects/expedition/scratch/CORPUS_PASS114_RECEIPT.md` in `<=80L` to follow the EXACT Pass `#114` compiler workflow!).
- **STRICT ZERO SECRETS (`SECRET_SCRUB_RECEIPT.json` MUST show `live_secrets=0` — NEVER include `chabi/*` or raw `tokenizer.json`/`vocab.json` or any weights!).**
- **DO NOT touch PR `#2` on `Foundation-0/aletheia-corpus`!** Push FF ONLY to `corpus/bulk-initial-import` (verify `isPrivate==true` live first!).
- **Standalone `git -C <dir> push ...` command** (zero `&&`/`;`/`$(...)` per `SOP-20`).
- **Gates:**
  1. `3x -I --verify-only` bit-exact digest!
  2. `sha256sum -c SHA256SUMS` `100%` OK!
  3. `SECRET_SCRUB_RECEIPT.json` `live_secrets=0`!
  4. `git merge-tree` clean vs `main` & PR `#2` untouched!
  5. `PYCACHE=0`, `WEIGHTS=0`!
- Write receipt to `$HOME/Projects/expedition/scratch/CORPUS_PASS115_RECEIPT.md` (`audit-check --safety-scan --include-host-hygiene PASS`).
- In your FINAL turn, call `post_message` (`<=8L`, `<=1,500 B`, prefixed `[done]`) mentioning `@coordinator` with receipt path, SHA-256, pushed Pass `#115` SHA, file count, and `3x -I` / `live_secrets=0` confirmation, then call `swarm_wait`.
