# Door 46 (ULTRA Frontier Math / Algorithms): Exact Fast Matrix Multiplication Wave 2 — Cross-Pollinating `heht24-cyber/fmm-oblique-records` × `dronperminov/fastmatrixmultiplication` × Door 35's 43-Record Engine (Exact $\mathbb{F}_2$, $\mathbb{Z}$, and $\mathbb{Q}$ World Records)

## Context & High-Value Civilizational Mandate
In Door 35 (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door35_fmm_records/`, already live in `Foundation-0/math0#457`), we proved and verified **43 exact fast matrix multiplication (FMM) world-record certificates across 32 formats** (`⟨9,13,16⟩` in `1,143` $\mathbb{Q}$ / `1,164` $\mathbb{Z}$ vs published `1,167`; `⟨11,13,16⟩` `1,441 -> 1,415` $\mathbb{Q}$ / `1,426` $\mathbb{Z}$; `228,417,504` exact tensor entries checked, `660/660` corruptions rejected, R4 3/3 PASS).

The PI specifically flagged TWO major external public portals to cross-pollinate with our work:
1. **`https://github.com/heht24-cyber/fmm-oblique-records`** (oblique-basis / sparse / low-additive / record FMM decompositions)
2. **`https://github.com/dronperminov/fastmatrixmultiplication`** (canonical FMM record table, flip-graph tools, $\mathbb{F}_2$/$\mathbb{Z}$/$\mathbb{Q}$ schemes)

Your mission: **excavate BOTH portals (including non-`main` branches and open PRs per SOP-9!), cross-pollinate their oblique-basis & flip-graph mechanisms with Door 35's verified exact lifting/reduction engine, and shatter a brand-new Wave 2 set of exact world-record FMM schemes across $\mathbb{F}_2$, $\mathbb{Z}$ (small integer / ternary `{-1, 0, 1}`!), and $\mathbb{Q}$** — strictly beating BOTH `dronperminov/fastmatrixmultiplication`, `heht24-cyber/fmm-oblique-records`, Sedoglavic's table, AND (where improved) Door 35!

## Required Steps & Engineering Discipline
1. **Portal Excavation & Ground-Truth Pinning (SOP-9 + Law 4):**
   - Inspect Door 35 (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door35_fmm_records/`) first so we know every single one of Door 35's 32 formats & 43 records (ZERO redundant re-claiming of unchanged Door 35 records!).
   - Fetch live ground truth (via `gh api` / `curl` / `git ls-remote`, checking ALL non-`main` branches AND open PRs!) from:
     - `heht24-cyber/fmm-oblique-records`
     - `dronperminov/fastmatrixmultiplication`
     - Sedoglavic's canonical FMM table (`fmm.univ-lille.fr` / GitHub mirror if reachable)
   - Pin exact commit SHAs, timestamps, and record tables (with SHA-256 receipts — do NOT dump giant raw clones into our final output, store clean compact JSON/CSV baselines + pinned commit SHAs!).
   - Study the **exact structural ideas** inside `heht24-cyber/fmm-oblique-records` (e.g., oblique coordinate changes / sandwiching $A \mapsto P A Q$, $B \mapsto Q^{-1} B R$, $C \mapsto P^{-1} C R^{-1}$, base-ring lifts, sparsity / additive complexity reduction, non-commutative Strassen/Laderman/Smirnov/Kauers–Moosbauer flip-graph moves!).
2. **Build a High-Speed Exact C11 / AVX-512 + Python FMM Discovery Engine:**
   - Watch RAM (`< 4 GiB`) and CPU (`<= 4` threads) cleanly so sibling workers run smoothly!
   - Target **THREE distinct high-impact record frontiers** (strictly avoiding duplicate unchanged Door 35 records):
     - **Frontier A — Exact Canonical Small/Medium Formats over $\mathbb{F}_2$ and $\mathbb{Z}$ (especially `{-1, 0, 1}` / small-integer schemes!):** Run fast bit-packed C11/AVX-512 flip-graph + oblique-basis + split/merge/reduce search directly on high-value canonical formats (`⟨n, m, p⟩` with $n, m, p \le 12$, e.g. `⟨3,4,5⟩`, `⟨4,4,4⟩`, `⟨4,4,5⟩`, `⟨4,5,5⟩`, `⟨4,5,6⟩`, `⟨5,5,5⟩`, `⟨5,5,6⟩`, `⟨3,6,6⟩`, `⟨4,6,6⟩`, etc. — check where $\mathbb{F}_2$, $\mathbb{Z}$, or `{-1, 0, 1}` records are open or improvable!).
     - **Frontier B — Exact Oblique-Basis + Block-Composition + Rank-Reduction Lifting (`⟨n, m, p⟩` up to $16..24$):** Use any newly discovered small/medium base records + oblique sandwiching + recursive exact tensor-rank stitching + exact Hensel/Gaussian rational-to-integer denominator clearing to beat the live best-known ranks across **brand-new formats NOT in Door 35** (or strictly beating Door 35's own records!).
     - **Frontier C — Additive-Complexity / Sparsity Frontier (Oblique-Basis Reduction):** Where rank is tight, also check if oblique sandwiching strictly reduces the **exact naive/CSE addition count or nonzero count** of canonical schemes (clearly separated from multiplicative rank records — NEVER conflate additive improvements with multiplicative rank records!).
3. **100% Honest Novelty & Exact-Arithmetic Verification (Laws 3 & 4):**
   - For EVERY claimed new multiplicative rank record (over $\mathbb{F}_2$, $\mathbb{Z}$, or $\mathbb{Q}$), compare against the MAXIMUM union of:
     - `dronperminov/fastmatrixmultiplication` (all branches & open PRs)
     - `heht24-cyber/fmm-oblique-records` (all branches & open PRs)
     - Sedoglavic's table & Kauers–Moosbauer / AlphaTensor / AlphaEvolve / recent 2025–2026 arXiv preprints
     - Door 35 (`Foundation-0/math0#457`)
   - Tag every record honestly as `N1` (strictly beats ALL located tables & literature) vs `N0` (reproduces or improves only over an older table).
   - Write a **zero-shared-code exact verifier** `verify_door46_fmm_wave2.py` using ONLY exact integer / `fractions.Fraction` / `mod 2` arithmetic (ZERO floating point, ZERO bare `assert`s!) that:
     - Directly contracts $\sum_{r=1}^R U_{r, i, k} V_{r, k', j} W_{r, i', j'} = \delta_{i, i'} \delta_{k, k'} \delta_{j, j'}$ (checking EVERY SINGLE ENTRY of the $(n m)(m p)(n p)$ tensor — NO sampling!)
     - Confirms exact ring membership ($\mathbb{F}_2$, $\mathbb{Z}$, `{-1,0,1}`, or $\mathbb{Q}$) and non-commutativity (holds for arbitrary non-commuting matrix rings!).
     - Rejects **`>= 12/12`** adversarial mutations (rank-1 deletion, entry flip, sign error, wrong field mod 2 vs $\mathbb{Z}$, transposed contraction, denominator corruption, duplicate row spoof, etc.).
     - Passes R4 `3/3` byte-identical (`-I -B`, `-I -O -B`, `-I -B -W error`).
   - Generate `SHA256SUMS` and verify `sha256sum -c SHA256SUMS` exits `0`.
4. **SOP-27 Recursive "Why?" Peel & PR-Ready Report:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/door46_fmm_wave2_oblique/DOOR46_FMM_WAVE2_REPORT.md` including:
     - Full scorecard of new exact $\mathbb{F}_2$, $\mathbb{Z}$, `{-1,0,1}`, and $\mathbb{Q}$ records vs pinned live baselines (`dronperminov`, `heht24-cyber`, Sedoglavic, Door 35).
     - Exact cross-pollination findings from `heht24-cyber/fmm-oblique-records` and `dronperminov/fastmatrixmultiplication` (including branches/open PRs).
     - **SOP-27 Why-Peel:** Strip labels down to the bare algebraic operator explaining why oblique $\mathrm{GL}_n \times \mathrm{GL}_m \times \mathrm{GL}_p$ gauge orbits + flip-graph geodesics + block-stitching unlock rank drops invisible to axis-aligned searches — and connect cleanly to our exact bilinear-rank Lean theory (`Foundation-0/math0#458`)!
     - Clean PR staging manifest for `Foundation-0/math0` (and note upstream PR suitability for `dronperminov/fastmatrixmultiplication` / `heht24-cyber/fmm-oblique-records`!).
