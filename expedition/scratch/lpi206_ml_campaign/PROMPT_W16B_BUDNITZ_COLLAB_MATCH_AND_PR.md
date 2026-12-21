# Task W16-B: Deep Jacob Budnitz Collaboration Match (All 504 Manuscripts x `Foundation-0/math0` + Concrete Feedback + Build-on-Top Candidate)

You are running in `$HOME/Projects/expedition`. Do NOT write anything to `/tmp`; put all working files inside `scratch/lpi206_ml_campaign/w16b_budnitz_collab/`.
DO NOT push anything to GitHub or open PRs in this pass (read-only on `repos/math0` / `repos/continuum` so we confirm exact live `origin/main` URLs first and propose the sharpest build-on-top PR cleanly!).

## Context
Jacob Budnitz (`https://jacobbudnitz.com/mathematics/`, 504 unique manuscripts already indexed locally in `scratch/lpi206_ml_campaign/w15b_portals/budnitz_catalog.json` and `budnitz_entries.json`) just reached out to Raz asking to collaborate on his work.
We want to give Raz:
1. **Verified, live `Foundation-0/math0` links** (verified to exist on `origin/main` or live merged/open PRs — ZERO 404/local-only links!) that directly overlap with Budnitz's mathematical machinery.
2. **Sharp, concrete, constructive technical feedback** on Budnitz's manuscripts (grounded 100% in his actual PDFs — zero hand-waving, zero fluff!).
3. **Top 2–3 concrete "build-on-top / improvement / formalization" strikes** we can immediately ship into `Foundation-0/math0` for him (e.g., exact-Q + Lean 4 formalization of `reduced-graphs-attaining-inertia-equality` for general `k >= 6`, exact-Q / Lean replay of his `conway-99-obstructions` rational LP dual certificates, or another high-signal overlap from the 504-manuscript catalog!).

## Tasks
1. **Full 504-Manuscript Cross-Index Against Our Actual Repos (`repos/math0`, `repos/continuum`, `repos/quotient-lp` if present):**
   - Write a deterministic Python script `scratch/lpi206_ml_campaign/w16b_budnitz_collab/match_504_to_math0.py` (0 bare asserts!) that parses ALL 504 manuscripts in `scratch/lpi206_ml_campaign/w15b_portals/budnitz_catalog.json` / `budnitz_entries.json` AND indexes all actual packages, studies, projects, theorems, and `origin/main` paths in `repos/math0` (and `repos/continuum`, plus `gh pr list --repo Foundation-0/math0 --state merged --limit 40` / `--state open --limit 30` only if needed, or git log on `origin/main`).
   - Find the **Top 15 genuinely strongest operator-level matches** between Budnitz's 504 papers and our existing verified `Foundation-0/math0` / `continuum` theorems (e.g., Schur complement / Haynsworth inertia / `unified-schur-cayley-lean`, Farkas / rational LP duals / `strassen-positivstellensatz-converse` / `quotient-lp`, Erdős problems, Conway 99, graph spectra / signed graphs / inertia, coding / Hamming / sphere packing, Ramanujan / Fourier / cyclic correlations, log-concavity / hypersimplex, Markov chains / mixing, number theory / primes / `abc` / `BSD`).
   - Explicitly flag any vocabulary-only false positives (`FALSE_BEDROCK_SUSPECT`) so Raz never pitches a mirage!

2. **Deep Audit of Top 5 High-Signal Budnitz PDFs for Concrete Constructive Feedback & Improvement Opportunities:**
   - Re-audit the ALREADY downloaded PDFs in `w15b_portals/` & `w15b3_work/`:
     - `budnitz_reduced_graphs.txt` (`reduced-graphs-attaining-inertia-equality`)
     - `budnitz_conway-99-obstructions.txt` (`conway-99-obstructions`)
     - `budnitz_arbor-cap.txt`, `budnitz_coherent-paths.txt`, `budnitz_third-deck-depth.txt`, and `typed-memory` if downloaded (`ls w15b_portals/`).
   - PLUS fetch (`curl -fsSL`) and `pdftotext` the **Top 3 newly discovered highest-overlap manuscripts** from Step 1 (e.g., `line-signature-density`, `appointment-rounding`, or any Erdős / Schur / spectral / LP / number-theory manuscript in the 504 catalog that directly hits our `math0` packages!).
   - For each audited manuscript, identify:
     (a) What is mathematically strong / already verified by us in exact `Q` (`test_budnitz_inertia_exact.py` 5/5 PASS),
     (b) Any **concrete technical gap, edge case, missing machine-readable certificate, or tightening / generalization opportunity** (e.g., in `conway-99-obstructions`: missing machine-readable rational LP dual files + check exact numbers/bounds in the PDF; in `reduced-graphs-attaining-inertia-equality`: check whether the $k$-family construction generalizes or whether there are subtle hypotheses / edge cases at $k=5$ or $k \ge 7$ that we can verify in exact `Q` right now!),
     (c) Exact live `https://github.com/Foundation-0/math0/...` links verified against `git -C repos/math0 ls-tree origin/main` (or verified GitHub PR numbers) that map to it!

3. **Run One Concrete Exact-Q Extension Check on `reduced-graphs-attaining-inertia-equality` ($k = 5, 6, 7, 8$):**
   - Extend `scratch/lpi206_ml_campaign/w15b3_work/test_budnitz_inertia_exact.py` into `w16b_budnitz_collab/check_budnitz_general_k.py` (0 bare asserts, 3x R4 byte-identical!) to test Budnitz's closed-form Schur complement `S = I - A(D) + ((k-5)/(k-1)) J` and exact inertia equality `2p = q(q+1)` across **$k = 5, 6, 7, 8$** (including edge cases: $k=5$ where $a = (k-5)/(k-1) = 0$, empty matching, max matching, non-matching degree-2 path deletion witness showing negative eigenvalue!).
   - Verify whether any new insight, boundary case, or Lean 4 formalization skeleton emerges that we can immediately package into a `Foundation-0/math0` PR!

## Deliverables
1. `scratch/lpi206_ml_campaign/REPORT_W16B_BUDNITZ_COLLAB_BRIEF.md` (comprehensive collaboration dossier: exact verified `Foundation-0/math0` live links, Top 15 matches from all 504 papers, concrete constructive feedback on audited PDFs, exact-Q $k=5..8$ extension results, and ranked "ship-to-math0 PR" plan).
2. `scratch/lpi206_ml_campaign/RECEIPT_W16B_BUDNITZ_COLLAB.md` (strictly `<=20` lines: top verified live `math0` URLs, top concrete feedback points, exact-Q $k=5..8$ result + SHA-256, and top ready-to-ship PR candidate).
