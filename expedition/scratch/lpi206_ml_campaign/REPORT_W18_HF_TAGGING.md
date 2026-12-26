# W18-HF-TAG — Non-Destructive HF Tagging, Collection Cleanup and `LPI-225`

**Date:** 2026-12-20 · **Operator:** `opencode/subq-savant-1.4-free` · **Campaign:** `LPI-225`
**Mode:** README-only edits plus collection-item removals. **0 repos deleted, 0 repos privated.**

---

## 1. PI directive

`LPI-225` (Raz, 2026-12-20), applied literally:

1. Oversized or pointless HF uploads are **not** deleted and **not** privated. They are tagged `archived-research` and removed from **all** HF collections.
2. Usable models that are inferior to the best flagship builds are tagged `research-iteration`.
3. Every existing metric, table, link, licence and code fence stays. Every new banner/note is written with the `apros` skill.

## 2. Primary inputs

- `~/.agents/skills/apros/SKILL.md` (SOP-24) for all new card text.
- `scratch/lpi206_ml_campaign/REPORT_W18_HF_CONSUMER_ROADMAP.md` (`LPI-224`): the 62-model classes, the 2 `POINTLESS_CUSTOM_OR_OVERSIZED` repos, and the 6 `CANDIDATE_ARCHIVE_OR_CONSOLIDATE` repos.
- Runtime: `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` with `huggingface_hub` 2.4.0 (`HfApi`). Authenticated as `ahrazzle`.

## 3. Collections: before and after

Snapshot saved to `scratch/lpi206_ml_campaign/w18_hf_tag_collections_before.json`: **6 collections** owned by `ahrazzle` (Previous Iterations, Best in Class (Custom Stack), Frontier Architecture POCs, Specialist Micro-Models, Best in Class (Standard Stack), Archival Data). `M-Labs` owns 0 collections.

| Tier-1 repo | Collection found | `item_object_id` | Action |
|---|---|---|---|
| `ahrazzle/Gemma-3-27B-it-A16-BG128-b560s16-4.5bpw-GGUF-mlabs` | `ahrazzle/best-in-class-standard-stack-6b060e6988afd65942cd7768` | `6b183e75864e15ff32a8d0f1` | removed with `api.delete_collection_item` |
| `ahrazzle/Muse-Glimmer-1.5-30B-Dyadic-G64-4.49bpw-mlabs` | none | — | nothing to remove |

Post-check re-listed every `ahrazzle` collection: **0 remaining appearances** for both repos. Log: `w18_hf_tag_collections_removed.json`.

## 4. Tier 1 — `archived-research` (2 repos)

README-only pushes, `commit_message="Tag as archived-research artifact"`. The YAML `tags:` list gained exactly one item and every existing field/tag was kept.

| Repo | New commit | Why archived (honest reason in the banner) |
|---|---|---|
| `ahrazzle/Muse-Glimmer-1.5-30B-Dyadic-G64-4.49bpw-mlabs` | `111f55c58dfa` | custom loader expands to BF16: 16.76 GB download → 80.37 GB runtime, fits no consumer GPU |
| `ahrazzle/Gemma-3-27B-it-A16-BG128-b560s16-4.5bpw-GGUF-mlabs` | `0912ed2e9f6e` | 52.74 GB F16 evaluation file, not a consumer quantized build; ≥64 GB memory |

Banners inserted directly below the H1:

> **Archived research artifact** — the custom loader expands these weights to BF16 before inference, so the 16.76 GB download becomes an 80.37 GB runtime that fits no consumer GPU. We keep it for reproducibility rather than as a usable release; drop-in GGUF and MLX builds of the same base are prepared separately.

> **Archived research artifact** — this is a 52.74 GB F16 evaluation file, not a consumer quantized build: the 4.5 bpw figure describes the modelled codebook while the weights are stored at 16 bits, so running it needs at least 64 GB of memory. We keep it for reproducibility because its measured KL against the matched Q4_K_M control is the evidence behind the bit-packed release, and that drop-in build is prepared separately.

Both repos remain public and complete. Nothing was deleted, moved or privated.

## 5. Tier 2 — `research-iteration` (9 repos)

README-only pushes, `commit_message="Tag as research-iteration checkpoint"`. Note inserted below the H1:

> **Research iteration** — usable checkpoint preserved for reproducibility; superseded by or distinct from our flagship consumer releases.

| # | Repo | Base family | Rationale |
|---:|---|---|---|
| 1 | `Goedel-Prover-V3-PCWSC-DRQ-LoRA-SchmittTrigger-v3.2-mlabs` | Goedel-Prover-V3 | `CANDIDATE`: v3.2 is a 4.6% tail of the 1,379-download v3 flagship |
| 2 | `Goedel-Prover-V3-D4-E8-8GB-SchmittTrigger-v3.1-mlabs` | Goedel-Prover-V3 | `CANDIDATE`: superseded by v3; v3.2 builds on it |
| 3 | `Nanbeige4.3-3B-DualLoop-PCWSC-DRQ-4bit-mlabs` | Nanbeige4.3-3B | `CANDIDATE`: un-refined sibling of the REMProjection-SchmittGuard variant |
| 4 | `Gemma-4-26B-A4B-it-FWHT-PCWSC-DRQ-4bit-mlabs` | Gemma-4-26B-A4B | `CANDIDATE`: lowest-demand Gemma-4 artifact; family roadmap covers the base |
| 5 | `Gemma-4-E4B-it-E8Y-PCWSC-C2-4.5bpw-mlabs` | Gemma-4-E4B | `CANDIDATE`: superseded on the same base by KVCompression-v3 |
| 6 | `Qwen2.5-1.5B-Instruct-Ternary-MXFP8-KVCache-Hadamard-mlabs` | Qwen2.5-1.5B-Instruct | `CANDIDATE`: lowest in its family; SloaneHadamard-MXFP8-SECDED covers the instruct slot |
| 7 | `Gemma-4-E2B-it-A16-BlockH4-CUDA-sm86-v1-mlabs` | Gemma-4-E2B | superseded intermediate: v2 is the definitive bare-metal engine on the same base |
| 8 | `SmolLM2-360M-A16-BlockH4-AdaptZeroCal-4.5bpw-mlabs` | SmolLM2-360M | ablation record; the QuadSnake-DownZeroCost sibling is the upgrade |
| 9 | `Qwen2.5-3B-A16-ProjTypeUniform-ZeroCal-4.5bpw-mlabs` | Qwen2.5-3B | ablation record; the QuadLPT-p0375 sibling is the upgrade |

**Deliberately not tagged:** every `DROP_IN_STANDARD` production model (including `Gemma-4-31B-it-OrthTriad-LoRA-GRPO` and its pre-existing-private `-Wave2` sibling), the top flagship engines (`Goedel v3`, `Inkling-2-Mini ZeroBackpropES`, `Qwen4-35B-A3B-SLQW4PLE`, `Gemma-4-E2B ZeroBackpropES`), the sub-MiB Aletheia specialists, the Holosphere/Caelis/Hone micro-models and the 8 GB SLQW engines with documented wins. The `Gemma-4-E2B` CUDA v2 and `Inkling-2-Mini` AVX512/v2 twins were also left alone: the report treats them as distinct kernel records, not as superseded copies.

## 6. Preservation and fail-closed verification

- **Frontmatter:** re-parsed live with `yaml.safe_load`; the new tag is present and all previous tags/fields are intact on 11/11 cards.
- **Hub tag propagation:** `api.model_info(repo).tags` shows `archived-research` on both Tier-1 repos and `research-iteration` on all 9 Tier-2 repos.
- **Content preservation:** per card, the set of numeric tokens and URLs in the live text is a superset of the original, and the count of ```` ``` ```` fences is unchanged (4→4, 8→8, 6→6, …). 0 numeric tokens and 0 URLs lost across 11/11 cards.
- **Verbatim push:** SHA-256 of each live README equals the locally approved file on 11/11.
- **Existence/publicness:** all **67/67** repos exist; **0 missing/deleted**, **0 newly privated**. One repo, `ahrazzle/Gemma-4-31B-it-OrthTriad-LoRA-GRPO-Wave2-mlabs`, was already private before this task and was left untouched.
- **Hygiene gate:** `python3 -I -B scripts/verify_hf_cards_clean.py --live` → **PASS (0/67)**.

## 7. Ledger

`LPI-225` appended to `cartography/PI_IDEAS_LEDGER.md` and `cartography/PI_INBOX.jsonl` (status `DONE`), including the dual-target RTX 3080 / Apple Silicon M1 Max roadmap note: drops Gemma 3, keeps Gemma 4, adds Inkling 2 Mini and Apple-Silicon-only Mistral 5 Nano.

## 8. Artifacts

| Artifact | Path |
|---|---|
| Collections snapshot (before) | `scratch/lpi206_ml_campaign/w18_hf_tag_collections_before.json` |
| Collections removed (log) | `scratch/lpi206_ml_campaign/w18_hf_tag_collections_removed.json` |
| Repo existence snapshot (before) | `scratch/lpi206_ml_campaign/w18_hf_tag_repos_before.json` |
| Push log with commit hashes | `scratch/lpi206_ml_campaign/w18_hf_tag_push_log.json` |
| Card originals / edited copies | `scratch/lpi206_ml_campaign/w18_tag_work/` and `w18_tag_work/modified/` |
| Receipt | `scratch/lpi206_ml_campaign/RECEIPT_W18_HF_TAGGING.md` |

## 9. Honest limits

- Tags are metadata, not a runtime gate: an `archived-research` card still downloads and still runs. The tag plus collection removal is the PI's non-destructive alternative to deletion, and it is fully reversible.
- The `research-iteration` set is a documented judgment from the `LPI-224` metadata and the cards' own claims, not a fresh benchmark of all 9.
- Collection membership was checked only for collections visible to the `ahrazzle` token (`ahrazzle` 6, `M-Labs` 0). A collection owned by another user could not be enumerated by this token.
