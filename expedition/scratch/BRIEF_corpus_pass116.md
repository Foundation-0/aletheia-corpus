# Mission: SOP-8 Archival Sync Pass #116 — `Foundation-0/aletheia-corpus`

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/shipper.md` first.
Reference prior clean receipt: `$HOME/Projects/expedition/scratch/CORPUS_PASS115_RECEIPT.md` (`ebd75cd1aef7`).

## Requirements
- Run secret-scrubbed corpus compiler targeting `Foundation-0/aletheia-corpus` branch `corpus/bulk-initial-import` (FF push ONLY, standalone `git push`, `isPrivate==true`, DO NOT touch PR `#2` `@ 425ab56f49b9`!).
- Exclude all secrets (`chabi/*`), raw HF tokenizers (`tokenizer.json`/`vocab.json`), weights (`.slqw`/`.slhs`/`.slgb`/`.slqi`/`.parquet` if >95 MiB or outside `expedition/`), `__pycache__`, `.lake`, and preserve all existing carried-forward corpus files (`0` deletions).
- Pass ALL gates: `3x -I --verify-only` bit-exact, `sha256sum -c SHA256SUMS`, `SECRET_SCRUB_RECEIPT.json` (`live_secrets_remaining=0`), `0` merge conflicts vs `main` & PR `#2`, `audit-check --safety-scan` PASS on root scripts/receipts.
- Write receipt to `$HOME/Projects/expedition/scratch/CORPUS_PASS116_RECEIPT.md`. Post `<=8L / <=1,500 B` `[done]` to `@coordinator`, then `swarm_wait`.
