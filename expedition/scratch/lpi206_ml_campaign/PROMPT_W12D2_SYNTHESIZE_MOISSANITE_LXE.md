# W12-D2 · Synthesize `subq-savant` Retroactive `Moissanite-Labs` → `lxe/inference-optimization` Sweep (`codex/gpt-6.1-terra`)

## Context
`opencode/subq-savant-1.4-free` just executed a comprehensive 10-minute retroactive excavation of `Moissanite-Labs` (public repos, open PRs, non-`main` branches, skipping `exo`) and deduplication against `lxe/inference-optimization`, saving **1.22 MB of live structured JSONL trace** to:
- `scratch/lpi206_ml_campaign/w12d_moissanite_lxe_savant.log`

It hit timeout (`rc=124`) right before writing the final Markdown report. Your job is to **harvest 100% of that collected 1.22 MB trace** (using a quick Python JSONL parser — NEVER guess or drop data!), fill any small remaining verification gaps via `gh` / local `lxe_inference_opt_repo/techniques/` grep, and produce the complete, deduplicated, ranked report and receipt!

## Read & Harvest
1. Write a tiny temporary Python parser (in `/tmp` or stdout — leave zero stray temp files in `expedition/`!) to inspect all tool outputs & assistant notes inside `scratch/lpi206_ml_campaign/w12d_moissanite_lxe_savant.log` (`Moissanite-Labs` repo list, open PRs, merged PRs, non-`main` branches, code/receipts inspected, `lxe` technique matches).
2. Read `scratch/lpi206_ml_campaign/PROMPT_W12D_MOISSANITE_LXE_RETROACTIVE.md` for all required sections and exclusions (**SKIP `exo`** and any large irrelevant non-inference timesinks; log 1-line skip reason!).
3. Read `scratch/lpi206_ml_campaign/LXE_PR_DRAFT_READY.md` (already submitted as live PR `#25`: `hA16BG128` + `siliglimmer-cathedral-v1` — do NOT duplicate those 2!).
4. Check `scratch/lpi206_ml_campaign/lxe_inference_opt_repo/techniques/` directly via grep/python for EVERY candidate you include so deduplication against all `899` existing `lxe` entries is 100% exact (`NET_NEW_ENTRY` vs `UPGRADE_EXISTING_ENTRY` naming exact existing file vs `ALREADY_COVERED_OR_TOO_RAW`).
5. For the top candidates (especially any sitting in **open PRs** or **non-`main` branches** of `Moissanite-Labs` repos like `siliquant`, `silikernels`, `holosphere`, `holoemit`, `silisense`, `weft`, `transverse-interp`, `siliglimmer`, `optifab`, etc. — whatever `subq-savant` discovered!), verify exact live GitHub URLs, commit SHAs, exact equations, exact measured benchmark numbers, and honest caveats/failure modes (`Law 4`)!

## Deliverables
1. `scratch/lpi206_ml_campaign/REPORT_W12D_MOISSANITE_TO_LXE_RETROACTIVE.md`:
   - Full `Moissanite-Labs` repo triage table (`SKIP` with 1-line reason vs `SCANNED`),
   - Open-PR & non-`main`-branch discoveries (`SOP-9`),
   - Exact deduplication table against `lxe/inference-optimization`'s 899 entries (`NET_NEW_ENTRY` / `UPGRADE_EXISTING_ENTRY` / `BLOCKED_OR_DUPLICATE`),
   - Detailed candidate cards (1-line exact mechanism/equation, exact measured numbers, public GitHub URL/PR/commit SHA, honest caveats, target `lxe` `techniques/<category>/` path),
   - Recommended **PR Batching Plan** (Batch 2, Batch 3, Batch 4 — grouped into clean 2–4 entry thematic PRs ranked by community impact × public proof readiness, clearly flagging which ones are ready to draft immediately vs which need an org PR merge first!).
2. `scratch/lpi206_ml_campaign/RECEIPT_W12D_MOISSANITE_LXE.md` (`<=25` lines):
   - Total `Moissanite-Labs` repos scanned vs skipped (confirming `exo` skipped),
   - Open PRs & non-`main` branches audited,
   - Counts: `NET_NEW_ENTRY`, `UPGRADE_EXISTING_ENTRY`, `BLOCKED_OR_DUPLICATE`,
   - Top 5–7 highest-impact immediate candidates with 1-line metric, source repo/PR, and target `lxe` category.

## Hard Constraints
- Read-only against GitHub/HF (DO NOT push or open any PRs!).
- Zero host paths (`[REDACTED_SECRET:unix_home_path]`) in report prose.
