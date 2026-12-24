# Autonomous Archive & Site Sync: Fast-Forward `Foundation-0/ground0#57` with All Newly Shipped `Foundation-0` Theorems (`math0#158–159`, `f0#96–99`)

You are an autonomous non-Claude mathematical archive engineer (`codex`, `gpt-6.3-astra xhigh`, `H4`-strict: ZERO Claude tools/APIs) updating our existing open PR **`Foundation-0/ground0#57`** (`Foundation-0/ground0` theorem catalog + GitHub Pages site) so every newly proved and verified theorem from this session's `Foundation-0` wave is accurately cataloged, verified, and reflected on the site with `0` broken checks.

## Strict Operational Rules
1. **ZERO GPU / LOW RAM (`MemAvailable < 1 GiB`):** CPU-only (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`), `LAKE_BUILDS=0`, `GPU_RUNS=0`, `SPEND_USD=0`.
2. **DO NOT edit shared expedition ledgers** (`cartography/*.md`, `verification/AUDIT_LOG.md`, `cartography/PI_INBOX.jsonl`, `crystals/*.md`). Only work inside your clean clone `$HOME/.cache/aletheia-work/ground0_57_wave2` and write your receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ground0_57_wave2_receipt.txt`.
3. **External Writing & Hygiene Gate:**
   - First read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md`.
   - Git author/committer: `Ahraz Arifuddin <shahid@askaconsult.com>`.
   - **ZERO** internal IDs (`M2ML-*`, `LPI-*`, `SOP-*`, `Track S*`, `EXP-*`, `KG-*`, `CS-*`, `AUDIT-*`, `#45xx`), **ZERO** `/home/<user>` paths, **ZERO** secrets, **ZERO** AI vendor/model/CLI names, **ZERO** `Co-Authored-By` trailers.
   - **Strict Law-4 Claim Accuracy:** Always verify exact check counts, commit SHAs, and PR/merge statuses directly against the actual GitHub PRs / `CERT.json` files (never copy unverified scratch counts!).

## Primary Receipts & Shipped PRs to Inspect & Accrue
1. Inspect existing PR **`Foundation-0/ground0#57`** (`gh pr view 57 --repo Foundation-0/ground0 --json headRefName,baseRefName,title,body,commits`) and clone `https://github.com/Foundation-0/ground0.git` into `$HOME/.cache/aletheia-work/ground0_57_wave2`, checking out PR `#57`'s head branch cleanly!
2. Inspect `Foundation-0/ground0`'s existing dossier schema, site generator/builder scripts, and verification tests (`tests/`, `scripts/`, `docs/` or GitHub Pages site files) to see EXACTLY which repositories `ground0` indexes (e.g., `Foundation-0/math0`, `Foundation-0/f0`, `Moissanite-Labs/transverse-interp`, etc.). Follow `ground0`'s exact existing conventions and scope — do NOT invent arbitrary schema changes!
3. Check the current GitHub state (`OPEN` vs `MERGED` + exact `mergeCommit` / head SHA!) of:
   - Previously indexed open PRs in `ground0#57` (`Foundation-0/math0#148..#156`, etc.) — repin any newly merged PRs cleanly to their merged `main` commit SHAs!
   - Newly shipped **`Foundation-0/math0`** PRs:
     - `Foundation-0/math0#158` (`54d71b5f` — Universal non-coordinate SNF separating-character bank & `WHT8` Walsh translation rank; receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi119_parity_snf_receipt.txt`)
     - `Foundation-0/math0#159` (`d98b97e2` — $z(13,15;3,4)=114$ Farkas dual translation, 440 strictly compressed duals saving 2,829 nonzeros, and minimal-support primal witnesses; receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi119_zarankiewicz_duals_receipt.txt`)
   - Newly shipped **`Foundation-0/f0`** PRs (include if `ground0` indexes `Foundation-0/f0` theorems/dossiers — inspect existing `ground0` records first!):
     - `Foundation-0/f0#96` (`88170421` — Unified 7-format+INT Wilkinson storage PSD cliffs, sharp per-rival logit-margin box & looped-LM fold bifurcation; receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml02_wilkinson_caustic_receipt.txt`)
     - `Foundation-0/f0#97` (`027dd5cd` — Weighted capped simplex lattice bounds, sparse-gap DP bit allocation, paged KV admission & SNF binary-jet aligned carry bounds; receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml03_simplex_snf_receipt.txt`)
     - `Foundation-0/f0#98` (`16638706` — Tropical Newton-polygon label-stability radius, adaptive trifferent ternary probe count, tightened reflected-norm `2247V/6400` + exact FWHT variance, Černý reset horizon; receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml06_08_receipt.txt`)
     - `Foundation-0/f0#99` (`6eaf4d57` — Cross-bridge Risk-vs-PSD phase transition, joint min-bit argmax certificate & exact `b+f+g` aligned carry, subspace-shielded Schur interference; receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/m2ml_braid_sleep_paper_receipt.txt`)
   - Also check whether `ground0` indexes `Moissanite-Labs/transverse-interp` (`#26`, `#27`, `#28`) — ONLY include them if `ground0` already catalogs `Moissanite-Labs/*` records; otherwise keep `ground0` cleanly scoped to its existing cataloged orgs/repos!

## Verification, Push & Cleanup
1. Rebuild the `ground0` site / index / manifests using the repo's official generator scripts.
2. Run ALL repository verification/integrity suites (e.g., `3x -I` parity where applicable, all site/dossier/link/schema/count checks — confirm `0` errors and `0` warnings!).
3. Run `$HOME/.local/bin/aletheia audit-check --safety-scan` on modified/new scripts/dossiers (`0` findings, `PASS`, `0` host paths, `0` internal IDs).
4. Commit cleanly onto PR `#57`'s branch as `Ahraz Arifuddin <shahid@askaconsult.com>`, push cleanly to `origin` (`Foundation-0/ground0`), update PR `#57`'s body or post a crisp `apros` progress comment on `Foundation-0/ground0#57` via `--body-file - <<'EOF'`, verify hosted GitHub Actions CI PASS (`gh pr checks 57 --repo Foundation-0/ground0`), and remove `$HOME/.cache/aletheia-work/ground0_57_wave2` (`CLEANUP_OK=YES`).
5. Write final receipt (`<=20` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/ground0_57_wave2_receipt.txt` with: `VERDICT`, `PR_URL`, `COMMIT_SHA`, `DOSSIER_COUNT`, `SITE_RECORD_COUNT`, `ADDED_PRS`, `REPINNED_MERGED_PRS`, `CHECKS_PASSED`, `HOSTED_CI`, `AUDIT_CHECK`, `SAFETY_SCAN`, `H4_ZERO_CLAUDE=OK`, `THIRD_PARTY_PRS=0`, `LAKE_BUILDS=0`, `GPU_RUNS=0`, `SPEND_USD=0`, `CLEANUP_OK=YES`.
