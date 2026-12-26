# W18-R3 — 67 HF Card Content Cleanup and Consumer-Value Audit

**Date:** 2026-12-20 · **Operator:** `opencode/subq-savant-1.4-free` · **Campaign:** `LPI-223` (card cleanup) / `LPI-224` (consumer-value gate)
**Scope:** all 67 `ahrazzle/*` Hugging Face repos (62 models + 4 datasets + 1 space), as moved in W18-R2.
**Sources:** `W18R3_CARDS_SNAPSHOT.json`, `w18r3_work/clean_summary.json`, and a live re-fetch of every card after pushing.

## 1. Outcome

- **67/67** live cards fetched, cleaned where needed, pushed, and re-fetched afterwards.
- **66** cards rewritten and pushed (`README.md` only); **1** was already clean (`ahrazzle/Aletheia-Specialists-Dataset-mlabs`). One card was re-pushed after a second review pass (see §2).
- **Post-push live gate: `PASS (0/67)`** for unintended `sili*`, `transverse-interp`, internal IDs and `/home/` paths.
- Heritage `Silicon Concordat` / `siliconcordat` kept: **203** occurrences across the cleaned cards.
- The review gate confirmed **name-only edits on 67/67**: no numeric token, URL (apart from renamed slugs) or code fence was lost.
- 4,691 unified-diff lines across the 67 cards.

## 2. Gate, exemptions and method

The gate is applied per card with exactly the specified patterns:

| Check | Pattern |
|---|---|
| retired brand | `(?i)\bsili(?!con\s*cordat)` |
| retired GitHub repo | `(?i)transverse-interp` |
| internal IDs | `\b(LPI\|SOP\|CS\|EXP-Q\|KG\|AUDIT)-\d+\|\bW1[0-9]-[A-Z]` |
| local paths | `/home/` |

The `Silicon Concordat` / `siliconcordat` heritage names are exempted at token level (`(?i)silicon[\s_-]*concordat`), because they name a distinct organisation, not the retired `Sili*` brand.

The pipeline was:

1. **Clean** (`scripts/clean_w18r3_cards.py`): prose, headings, YAML tags, badges, links and local-directory names lose the retired brand; real in-repo artifact names are described or globbed instead of quoted; every number, licence, upstream `base_model`, benchmark and file-content claim is preserved verbatim.
2. **Review** (`scripts/review_w18r3_edits.py`): symmetric multiset check of numeric tokens and URLs, fence balance, surviving gate tokens, and `hf download` targets against the 67 new IDs. Result: `PASS ... on 67/67 cards`.
3. **Push** (`scripts/push_w18r3_cards.py`): fetches the live README first, skips identical content, refuses to overwrite a card that changed since the snapshot, retries rate limits with exponential backoff, and records resumable state. Result: `66 pushed, 1 skipped, 0 conflicts, 0 failed`.
4. **Verify** (`scripts/verify_hf_cards_clean.py --live --expect 67`): re-fetches all 67 live cards and re-runs the gate. Result: `PASS (0/67)`.

**Extra sweep beyond the gate.** The `\b` in the brand regex means a stale token embedded after `_` or a digit would not match. I scanned every `sili` substring in all cleaned cards, not just word-boundary matches. That found one card (`Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-REMProjection-SchmittGuard-4bit-mlabs`) quoting `cold_verify_silinanbeige_v2.py`, a file that is **not** shipped in the repository. Both mentions were rewritten as plain prose, and the card was re-pushed. After that the only remaining `sili` substrings in the fleet are `siliconcordat` / `Siliconcordat`.

## 3. Per-card updates (67 repos)

`README` is the post-push state; `Diff lines` counts unified-diff lines from the cleaning pass. `Cleaning notes` lists artifact filenames that were replaced by a descriptor or glob (the underlying files themselves were not touched).

