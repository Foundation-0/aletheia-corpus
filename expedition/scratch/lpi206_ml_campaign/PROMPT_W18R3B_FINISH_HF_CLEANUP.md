# W18-R3B — Resume & Finish 67 HF Card Cleanup + `0/67` Live Verification Gate (`opencode/subq-savant-1.4-free`)

## Context
Your prior pass (`W18-R3`) ALREADY fetched all 67 HF cards into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/w18r3_work/`, built `scripts/clean_w18r3_cards.py` (`21 KB`), and generated `w18r3_work/clean_summary.json` (`13.2 KB`) — then timed out right before pushing + running the post-push verification gate!

## Finish Checklist (Reuse Existing Work — Do NOT Restart From Scratch!)
1. Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/w18r3_work/` and `scripts/clean_w18r3_cards.py` + `clean_summary.json` to see which cards are already staged/pushed.
2. Review any remaining unintended `sili*` / `transverse-interp` / internal-ID / `/home/` hits in the staged cleaned cards (apply `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` voice cleanly, preserve all upstream licenses/attributions/verified metrics, keep heritage `Silicon Concordat` intact, ZERO fabricated numbers, ZERO repo visibility/weight deletions).
3. Push all changed `README.md` cards to Hugging Face (`ahrazzle/*`) using `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (`HF_HUB_OFFLINE=0`) with retry/backoff if rate-limited.
4. **Fail-Closed Post-Push Verification Gate:** Re-fetch live `README.md` for ALL **67** repos from Hugging Face after pushing and verify **`0/67`** unintended `(?i)\bsili(?!con\s*cordat)`, `(?i)transverse-interp`, internal ID (`\b(LPI|SOP|CS|EXP-Q|KG|AUDIT)-\d+|\bW1[0-9]-[A-Z]`), or `/home/` hits (fix and re-push any straggler until **`0/67`**!).
5. Write reusable fail-closed linter `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_hf_cards_clean.py` (`0` bare `assert`s) and run it to confirm `PASS (0/67)`!
6. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/HF_67_CARD_CLEANUP_AND_VALUE_AUDIT_W18R3.md` (full per-card update table + full 62-model consumer-value/format/GB audit highlighting `ahrazzle/Muse-Glimmer-1.5-30B-Dyadic-mlabs` and any other `POINTLESS_CUSTOM_OR_OVERSIZED` repos!).
7. Append `LPI-223` and `LPI-224` cleanly to `cartography/PI_INBOX.jsonl`, `cartography/PI_IDEAS_LEDGER.md`, and `KAIZEN_CHANGELOG.md` (if not already present).
8. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W18R3_HF_CARDS_CLEAN.md` (strictly **`<= 18 lines`**).
