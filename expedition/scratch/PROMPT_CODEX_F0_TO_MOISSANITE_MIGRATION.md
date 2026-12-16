# Task: Non-Destructive Migration of Misrouted AI/ML Studies (`Foundation-0/f0#96..#106`) to `Moissanite-Labs` + Clean Cross-Org Mapping PR on `Foundation-0/f0`

## Mission & Canonical Org Taxonomy (`LPI-122`)
The PI clarified the exact org/repo boundary:
- **`Moissanite-Labs`** = **AI Lab** (ALL AI/ML-specific research studies, quantization, KV-serving, MoE routing, quantized training, speculative decoding, weight-edits/adapters, Looped-LM, interpretability).
- **`Foundation-0/silic0n`** = **Silicon / Hardware / Compute-Architecture Tech**.
- **`Foundation-0`** (`math0`, `ground0`, `bayt-al-hikma`, etc.) = **STEM Research Org** using AI advances for frontier science & mathematics.
- **`Foundation-0/f0`** = **Lightweight Mapping / Index Repo** pointing to canonical work in the repos above (NOT a holding tank for full AI/ML study scripts/essays!).
- **`aska-physical`** = **Practical Physical Engineering / Materials / Devices / Grid / Manufacturing** (`works`, `fibral-rigidity`, etc.).

During recent autonomous waves, 11 substantive AI/ML research-study PRs (`Foundation-0/f0#96..#106`) landed on `Foundation-0/f0` instead of `Moissanite-Labs`. Your job is to **migrate them cleanly and non-destructively** into their canonical `Moissanite-Labs` homes AND open one crisp **mapping-only PR** on `Foundation-0/f0` — **WITHOUT closing, deleting, or editing any existing open PRs (`f0#96..#106`)** so zero provenance is ever lost.

## Mandatory Hygiene & Constraints
1. **MANDATORY `apros` (`SOP-24`):** Before writing any Markdown, README, or PR body, read:
   - `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
   - `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md`
   Write in Raz's authentic voice (direct, dense conceptual connections, British spelling where natural, honest scope/novelty accounting, zero stock intros or generic AI filler).
2. **Strict Public Hygiene:**
   - ZERO internal IDs anywhere in committed files or PR bodies (NO `LPI-*`, `SOP-*`, `EXP-*`, `Track S*`, `M2ML-*`, `CS-*`, `KG-*`, `AUDIT-*`, `FS-0*`, `PQ-*`, `Wave 4`, `Cycle 99`).
   - ZERO host paths (`[REDACTED_SECRET:unix_home_path]`, `~/Projects/...`), ZERO secrets, ZERO AI vendor/model/CLI names, ZERO `Co-Authored-By`, `WEIGHTS=0`, `0` bare `assert`s.
   - Git author: `Ahraz Arifuddin <shahid@askaconsult.com>`.
   - **ZERO `lake build` (`LAKE_BUILDS=0`), ZERO GPU runs (`GPU_RUNS=0`), `SPEND_USD=0`, `THIRD_PARTY_PRS=0`.**
   - Work ONLY inside `$HOME/.cache/aletheia-work/f0-ml-migration/` using HTTPS clones, and `rm -rf $HOME/.cache/aletheia-work/f0-ml-migration` before finishing (`CLEANUP_OK=YES`).
   - **NEVER close or force-push existing open PRs `f0#96..#106` or touch any file edited by `siliquant#196..#201` or `transverse-interp#26..#30`!**

## Exact Execution Plan
### Step 1 — Inspect Live PR Trees & Disjointness
- Clone `Foundation-0/f0`, `Moissanite-Labs/siliquant`, and `Moissanite-Labs/transverse-interp` (and inspect `Foundation-0/silic0n` README/tree read-only via `gh api`) inside `$HOME/.cache/aletheia-work/f0-ml-migration/`.
- Fetch PR branches `pull/95/head` through `pull/106/head` on `Foundation-0/f0` so you have exact byte-level access to every study file & verifier script.
- Check the changed file lists of open PRs `Moissanite-Labs/siliquant#196..#201` and `Moissanite-Labs/transverse-interp#26..#30` via `gh pr view` so your new PRs are **100% file-disjoint** from all existing open PRs!

### Step 2 — PR 1: `Moissanite-Labs/siliquant` (Quantization, KV-Serving, MoE, Training & Spec-Decode Studies)
- Branch from `main`: `studies/exact-operator-quant-serving-suite`
- Place the 7 quantization/serving/MoE/training/spec-decode studies migrated from `Foundation-0/f0#96, #97, #100, #102, #104, #105, #106` cleanly under `studies/exact_operator_quant/<study_slug>/` (100% disjoint from `siliquant#196..#201`!):
  1. `wilkinson_caustics` (from `f0#96`, paired with `siliquant#196`)
  2. `riesz_simplex_snf` (from `f0#97`, paired with `siliquant#196`/`#198`)
  3. `pd_disagg_kv_serving` (from `f0#100`, paired with `siliquant#197`)
  4. `asym_kv_quantization` (from `f0#102`, paired with `siliquant#198`)
  5. `moe_router_caustics` (from `f0#104`, paired with `siliquant#199`)
  6. `quantized_training_ns` (from `f0#105`, paired with `siliquant#200`)
  7. `spec_decode_quantization` (from `f0#106`, paired with `siliquant#201`)
- Add a clean `studies/exact_operator_quant/README.md` (`apros` voice) indexing all 7 studies, their exact-$\mathbb{Q}$ verifiers, and their matching drop-in modules (`#196..#201`).
- Strip any leftover internal IDs or `Foundation-0/f0` self-paths from migrated Markdown/comments while preserving 100% of mathematical content, scripts, and exact certificates!
- Run EVERY migrated Python verifier under all 3 modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`), verify `0` bare `assert`s, and run `$HOME/.local/bin/aletheia audit-check --safety-scan` on the new directory.
- Push branch and open PR on `Moissanite-Labs/siliquant`.

### Step 3 — PR 2: `Moissanite-Labs/transverse-interp` (Interpretability, Looped-LM, Braid, NeurIPS 2026 & Multi-Adapter Studies)
- Branch from `main`: `studies/exact-operator-interp-adapter-suite`
- Place the 4 interpretability / Looped-LM / braid / NeurIPS-2026 / multi-adapter studies migrated from `Foundation-0/f0#98, #99, #101, #103` cleanly under `studies/exact_operator_interp/<study_slug>/` (100% disjoint from `transverse-interp#26..#30`!):
  1. `attention_looped_rl_operators` (from `f0#98`)
  2. `exact_operator_ml_braid` (from `f0#99`)
  3. `post_neurips26_audits` (from `f0#101`, paired with `transverse-interp#29`)
  4. `weight_edit_commutator` (from `f0#103`, paired with `transverse-interp#30`)
- Add a clean `studies/exact_operator_interp/README.md` (`apros` voice) indexing all 4 studies and their paired drop-in modules (`#26..#30`).
- Verify EVERY migrated Python verifier `3x -I/-O/-W`, `0` bare `assert`s, and `aletheia audit-check --safety-scan`.
- Push branch and open PR on `Moissanite-Labs/transverse-interp`.

### Step 4 — PR 3: `Foundation-0/f0` (Lightweight Cross-Org Canonical Work Map ONLY!)
- Branch from `main`: `docs/cross-org-canonical-work-map`
- Add ONE concise, clean mapping document (inspect `Foundation-0/f0` existing structure first so it fits naturally, e.g. `maps/CANONICAL_CROSS_ORG_MAP.md` and/or lightweight index update without conflicting with open PRs) that strictly respects `Foundation-0/f0`'s role as a **mapping repo**:
  - Maps the exact org/repo taxonomy (`Foundation-0/f0` = cross-org map, `Foundation-0/silic0n` = silicon/hardware tech, `Moissanite-Labs/*` = AI lab, `Foundation-0/*` = STEM research org, `aska-physical/*` = applied physical engineering).
  - Links every AI/ML study + production toolkit directly to its new canonical PRs in `Moissanite-Labs/siliquant` and `Moissanite-Labs/transverse-interp` (explicitly noting which superseded `f0#96..#106` drafts were migrated, WITHOUT closing them).
  - Maps the numerical/hardware arithmetic + Vector 4 work cleanly across `Foundation-0/silic0n`, `aska-physical/works#44..#47`, `Foundation-0/math0`, `Foundation-0/bayt-al-hikma#37..#38`, and `Foundation-0/ground0#57`.
- Run `aletheia audit-check --safety-scan` on the added mapping file(s), push branch, and open PR on `Foundation-0/f0`.

### Step 5 — Cleanup & Receipt
- Poll CI briefly (up to 90s) on all 3 new PRs and verify `0` failed checks.
- Delete `$HOME/.cache/aletheia-work/f0-ml-migration`.
- Write a `<=25`-line receipt to `$HOME/Projects/expedition/scratch/f0_to_moissanite_migration_receipt.txt`:
  `SILIQUANT_STUDIES_PR_URL=...`
  `SILIQUANT_STUDIES_SHA=...`
  `SILIQUANT_DISJOINT_FROM_196_201=YES`
  `SILIQUANT_VERIFIERS_3X_I=PASS (... scripts)`
  `TRANSVERSE_STUDIES_PR_URL=...`
  `TRANSVERSE_STUDIES_SHA=...`
  `TRANSVERSE_DISJOINT_FROM_26_30=YES`
  `TRANSVERSE_VERIFIERS_3X_I=PASS (... scripts)`
  `F0_MAP_PR_URL=...`
  `F0_MAP_SHA=...`
  `OLD_F0_PRS_CLOSED=0 (non-destructive, f0#96..#106 left intact for PI review)`
  `F0_95_SILICON_SPLIT_NOTES=...`
  `AUDIT_CHECK=PASS`
  `SAFETY_SCAN=PASS (0 findings)`
  `BARE_ASSERTS=0`
  `LAKE_BUILDS=0`
  `GPU_RUNS=0`
  `SPEND_USD=0`
  `THIRD_PARTY_PRS=0`
  `WEIGHTS=0`
  `CLEANUP_OK=YES`
