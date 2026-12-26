ALETHEIA-SCOPE: ui

# W19-SITE — Update `Moissanite-Labs/interp#37` With Unified Paper 2 v2 & Verified Exact Pre-PR Homepage Layout (`claude-opus-5-5 --effort high`)

## Strict Scope Boundary (`H4` Clean — Pure Frontend Web UI/UX Only!)
You are updating an existing open GitHub Pages PR (**`Moissanite-Labs/interp#37`**, branch `site/value-brake-headline-paper`) in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage_w18p5_interp_site`.
- **DO NOT** invent or modify any scientific claims, experimental numbers, equations, or technical content from Paper 2 v2! Consume ONLY the finalized static files from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper_v2/` verbatim!
- **MANDATORY `apros` + `clean-writing` Skill (`SOP-24`):** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` FIRST (now including ALL of `clean-writing`!) before editing ANY headline, summary, blurb, HTML copy, or PR description.
- **HARD MECHANICAL GATE (ZERO EM DASHES ANYWHERE):** Every single modified/generated `.html`, `.md`, `.tex`, `.svg`, and `.pdf` MUST pass:
  ```bash
  PYTHONDONTWRITEBYTECODE=1 "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes <files...>
  ```
  with exit code `0` (`0` em dashes `—`/`&mdash;`/`---`, `0` spaced en dashes, `0` spaced `--`, `0` banned AI clichés)!

## Exact User Specification (`LPI-226` + `LPI-227`)
1. **Verify & Preserve the EXACT Pre-PR Homepage (`origin/main` `6460996`) Layout:**
   - First inspect `git diff 6460996..HEAD -- docs/index.html` inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pr_stage_w18p5_interp_site`!
   - Raz explicitly clarified: **"the site should land on the same homepage as it did last time, not to the inner papers pages... the site should be the same as it is now (before your PR) except the new papers page showing the papers and the homepage showing the new headline paper linked instead of paper 1, so if your earlier change made the homepage the papers page then that needs to be reverted."**
   - Make sure `docs/index.html` preserves the **exact original homepage structure, hero, sections, and visual layout of `origin/main` (`6460996`)**, updating stale `transverse-interp` URLs to `interp`, and swapping **ONLY the paper showcase element** on `docs/index.html` so it showcases the updated **Paper 2 v2** (*When a Value Brake Fails to Predict Bit Allocation in Qwen2.5* — now including the unified RMSNorm Tikhonov resolvent, radial annihilation, live `TANG_KRON` 2-bit clipping, and `modded-nanogpt` transfer), linking straight to:
     - **Read on Site:** `paper/value-brake-bit-allocation/`
     - **Download PDF:** `paper/value-brake-bit-allocation/value-brake-bit-allocation-qwen25.pdf`
     - **Read on AlphaXiv:** `https://www.alphaxiv.org/abs/2612.value-brake-bit-allocation-qwen25`
     - Plus a clean link to **All Papers (`paper/`)** without changing the homepage's layout!
   - Also check `docs/index.html` for ANY em dashes (`—` or `&mdash;`) in our updated showcase text (and remove any we introduced so `verify_apros_gate.py` passes!).
2. **Consume Finalized Paper 2 v2 Assets Verbatim:**
   - Source directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/interp_headline_paper_v2/`
   - Replace the v1 files in:
     - `docs/paper/value-brake-bit-allocation/value-brake-bit-allocation-qwen25.pdf` (exact copy of `interp_headline_paper_v2/paper.pdf`)
     - `docs/paper/value-brake-bit-allocation/cover.jpg` (exact copy of `interp_headline_paper_v2/cover.jpg`)
     - `docs/paper/value-brake-bit-allocation/figures/` (all verified SVGs from `interp_headline_paper_v2/figures/`)
     - `papers/value-brake-bit-allocation/` (`paper.md`, `paper.tex`, `references.bib`, `generate_figures.py`, `figures/`)
   - Rebuild the on-site reader `docs/paper/value-brake-bit-allocation/index.html` via `scripts/build_value_brake_reader.py` (updating the builder cleanly if needed for the new sections, equations, tables, and figures `fig_05` & `fig_06`!), ensuring `0` KaTeX errors, `0` raw TeX, `0` horizontal overflow on desktop (`1440×900`) and mobile (`390×844`), and **`0` em dashes (`verify_apros_gate.py` rc=0)**!
3. **Papers Index Subpage (`docs/paper/index.html`):**
   - Clean subpage listing **both interpretability papers**:
     1. **Headline Paper (v2, December 2026):** *When a Value Brake Fails to Predict Bit Allocation in Qwen2.5* (updated summary reflecting the unified RMSNorm Tikhonov resolvent + live `TANG_KRON` resolution, `0` em dashes!) — Read on Site / Download PDF / Read on AlphaXiv (`2612.value-brake-bit-allocation-qwen25`).
     2. **Companion Paper:** *Sleep-Derived Consolidation Operators for Neural Networks* (`sleep-consolidation-resolvent/`, preserving legacy `docs/paper/sleep-consolidation-resolvent.pdf`!) — Read on Site / Download PDF / Read on AlphaXiv (`2612.sleep-consolidation-woodbury-tikhonov-filtering`).
4. **Full Verification Suite (ALL MUST PASS BEFORE PUSHING):**
   - `python3 -I -B tests/test_repo_hygiene.py` PASS (`0` failures)
   - `PYTHONDONTWRITEBYTECODE=1 "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py"` PASS (`rc=0`) on `docs/index.html`, `docs/paper/index.html`, `docs/paper/value-brake-bit-allocation/index.html`, `docs/paper/value-brake-bit-allocation/value-brake-bit-allocation-qwen25.pdf`, `papers/value-brake-bit-allocation/paper.md`, `papers/value-brake-bit-allocation/paper.tex`, and all SVGs in `docs/paper/value-brake-bit-allocation/figures/`!
   - Exact PDF SHA-256 parity between `interp_headline_paper_v2/paper.pdf` and `docs/paper/value-brake-bit-allocation/value-brake-bit-allocation-qwen25.pdf`!
   - Link checker (`0` broken internal links/anchors across all 4 pages) + headless Chromium `1440×900` & `390×844` visual verification (`0` horizontal overflow, `0` broken images/SVGs, `0` KaTeX errors, `0` HTTP 4xx, `0` console errors; save fresh preview PNGs to `lpi206_ml_campaign/site_previews_v2/`).
5. **Commit, Push & Update PR #37:**
   - Author/Committer: `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`.
   - Commit cleanly on `site/value-brake-headline-paper` and push to `origin` (NO force-push!).
   - Update PR `#37` description via `gh pr edit 37 -R Moissanite-Labs/interp` (in clean `apros` prose with `0` em dashes!).

## Receipt
Write a `<=18L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W19_SITE_V2.md` with commit SHA, PR `#37` URL, `git diff 6460996..HEAD -- docs/index.html` summary proving original homepage layout preservation, `verify_apros_gate.py` PASS across all pages + PDF, PDF SHA-256 parity, link/Chromium/KaTeX/hygiene counts.
