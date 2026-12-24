# W18-HF-TAG — Non-Destructive HF `archived-research` & `research-iteration` Tagging + Collection Cleanup + `LPI-225` Ledger Log (`opencode/subq-savant-1.4-free`)

## Explicit PI Directive (`LPI-225`, 2026-12-20)
Raz explicitly instructed:
1. **ZERO deletions and ZERO privating:** Oversized/pointless HF uploads do NOT get deleted — instead **flag/tag them as `archived-research`** and **remove them from ALL HF collections**!
2. **Usable-but-inferior iterations:** Tag usable models that are inferior to our best flagship builds as **`research-iteration`**!
3. **Preserve 100% of existing metrics, tables, links, licenses, and code fences**, and apply the **`apros` skill** (`[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`) to every new callout banner/note!

## Exact Execution Plan
1. **Read Primary Inputs:**
   - `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (`SOP-24` — mandatory for all HF card text!)
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W18_HF_CONSUMER_ROADMAP.md` (read the exact 62-model tables, especially the `2` `POINTLESS_CUSTOM_OR_OVERSIZED` models and the `6` `CANDIDATE_ARCHIVE_OR_CONSOLIDATE` + non-flagship iteration models!).
   - Use `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` (with `huggingface_hub.HfApi`) — NEVER `/usr/bin/python3`!
2. **Inspect All `ahrazzle` HF Collections First:**
   - List every collection owned by `ahrazzle` (`api.list_collections(owner="ahrazzle")`), save a pre-edit snapshot JSON to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/w18_hf_tag_collections_before.json`.
3. **Tier 1 — `archived-research` (Exact 2 Repos):**
   - `ahrazzle/Muse-Glimmer-1.5-30B-Dyadic-G64-4.49bpw-mlabs`
   - `ahrazzle/Gemma-3-27B-it-A16-BG128-b560s16-4.5bpw-GGUF-mlabs`
   - For BOTH repos:
     a. Fetch live `README.md`, add `archived-research` to YAML frontmatter `tags:` (idempotently, preserving all existing YAML fields/tags!).
     b. Prepend a short, direct, hype-free **`apros`** callout banner right below the H1 title (e.g. `> **Archived research artifact** — ...`) honestly stating why it is archived (BF16-expanding custom loader exceeding consumer GPUs / 52.74 GB F16 eval artifact rather than a consumer quantized build) and noting it is preserved for reproducibility while drop-in consumer builds are prepared separately.
     c. Push ONLY `README.md` (`commit_message="Tag as archived-research artifact"`).
     d. **Remove BOTH repos from EVERY `ahrazzle` HF collection** where they appear (`api.delete_collection_item(collection_slug=..., item_object_id=...)`), logging exact collection slugs and removed item IDs!
4. **Tier 2 — `research-iteration` (Usable-but-Inferior Non-Flagship Iterations):**
   - From `REPORT_W18_HF_CONSUMER_ROADMAP.md`, compile the clean list of usable-but-inferior research iterations:
     - All `6` `CANDIDATE_ARCHIVE_OR_CONSOLIDATE` models (`v1`/`v2`/superseded sweeps), PLUS any clearly superseded intermediate research iteration checkpoints among the custom-loader models (e.g., earlier `v1`/`v2`/ablation variants where a strictly better newer checkpoint of the SAME base model exists in `ahrazzle/...-mlabs`!).
     - **DO NOT** tag our top flagship/best models or our `14` `DROP_IN_STANDARD` production models as `research-iteration`! Be conservative and accurate — list every tagged model and its exact rationale in the report!
   - For each `research-iteration` repo:
     a. Add `research-iteration` to YAML frontmatter `tags:` (preserving all existing tags & YAML!).
     b. Prepend a concise 1-line `apros` note right below the H1 title (`> **Research iteration** — usable checkpoint preserved for reproducibility; superseded by or distinct from our flagship consumer releases.`).
     c. Push ONLY `README.md` (`commit_message="Tag as research-iteration checkpoint"`).
5. **Mandatory Post-Push Fail-Closed Verification:**
   - Verify **all `67` repos still exist publicly** (`0` deleted, `0` privated!).
   - Verify live via `HfApi` that:
     - Both Tier-1 repos carry tag `archived-research` AND appear in **`0` collections**!
     - Every Tier-2 repo carries tag `research-iteration` live!
     - Zero numeric tokens, URLs, or code fences were lost across every modified card!
   - Run `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_hf_cards_clean.py --live` → MUST report **PASS (`0/67`)**!
6. **Log `LPI-225` in Ledgers (`SOP-12`):**
   - Append `LPI-225` (non-destructive `archived-research` + collection removal + `research-iteration` tagging + dual-target RTX 3080 / Apple Silicon M1 Max flagship roadmap dropping Gemma 3, keeping Gemma 4, adding Inkling 2 Mini and Apple-Silicon-only Mistral 5 Nano) cleanly to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_INBOX.jsonl`.
   - Write detailed log to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W18_HF_TAGGING.md`.

## Output Receipt
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W18_HF_TAGGING.md` in strictly **`<= 18 lines`**: `archived-research` count (`2`) + collections cleaned (`0` remaining appearances), `research-iteration` count + list of base families, total repos deleted (`0`), `verify_hf_cards_clean.py --live` PASS (`0/67`), `LPI-225` ledger update confirmed, and report path.
