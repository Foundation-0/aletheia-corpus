# LPI-260B Finisher (`codex/gpt-6.1-terra --thinking medium`): Finish `verify_lpi260b_space_axioms.py` + Turn-0 Interpose + Report & Receipt

## Context
The prior worker already excavated `https://mkanat.github.io/axioms/space/space_from_reason_alone.html`, the full nested `mkanat.github.io/axioms/` site DAG, and `mkanat`'s public GitHub repos into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi260_portals/fetched/` (`idx_*.html`, `gh_repos.json`, `link_dag.txt`, `formalized.txt`, etc.), AND wrote the 944-line exact verifier `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi260_portals/verify_lpi260b_space_axioms.py` (`35,117 B`), which ran up to line 889 (`ValueError: X6_L4_rounded_square: expected at least one law violation`) right as the 900s deadline hit!

## Strict Rules
- **DO NOT re-download the whole site!** Read directly from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi260_portals/fetched/` and `verify_lpi260b_space_axioms.py` (only fetch a missing single URL if genuinely absent from `fetched/`).
- **STRICT PRIVACY AIR-GAP:** NEVER access `[REDACTED_SECRET:private_org_ref]/` or `[REDACTED_SECRET:unix_home_path]/[REDACTED_SECRET:private_org_ref]/`.
- **EXACT ARITHMETIC ONLY:** ZERO floats, ZERO complex literals, ZERO bare `assert`s (`raise ValueError(...)`). Verify `verify_lpi260b_space_axioms.py` under all 3 R4 modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) with identical stdout SHA-256 (`<=10s` runtime).
- **ZERO EM DASHES (`\u2014`)** in ALL markdown files (verify via `rg -c $'\xe2\x80\x94'` returning 0)!

## Exact Steps
1. Inspect lines 840-944 of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi260_portals/verify_lpi260b_space_axioms.py` and `run1.out`/`run1.err`. Diagnose honestly why `X6_L4_rounded_square` did not violate the tested law (is it a genuine mathematical fact that `L_4` satisfies the tested subset and needs a stronger test like parallelogram law / Jordan-von Neumann `||u+v||^2 + ||u-v||^2 = 2(||u||^2 + ||v||^2)` on `u=(1,0), v=(0,1)` where `||u+v||_4^4 = 2` so `||u+v||_4^2 = sqrt(2) != 2`?! Or a bug in the test harness?). Fix cleanly with honest exact rational/algebraic witness (`int`/`Fraction` ONLY, zero floats!) and run all 3 R4 modes (`out_b1.txt`, `out_b2.txt`, `out_b3.txt`) confirming identical SHA-256!
2. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title "LPI-260B: Space from Reason Alone (mkanat axioms)" --text "<concise Stage-B bare-operator summary>" --json > [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi260_portals/turn0_interpose_260b.json` (if not already present).
3. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi260_portals/REPORT_LPI260B_SPACE_REASON_AXIOMS.md` (`0` em dashes!):
   - Exact source summary, nested `mkanat.github.io/axioms/` site DAG (`SOP-18`), and `mkanat` GitHub public repos + branches/PRs (`SOP-9/10`).
   - Complete axiom-by-axiom Steelman (`Law 2`) + adversarial counterexample audit (`Q^d`, `S^{d-1}`, `F_p^d`, ultrametrics/p-adic, `L_4` rounded square, incentre-lattice subdivisions) + strongest repaired theorem (`Law 2b`).
   - Turn-0 RAG hits across our 7 pillars (`turn0_interpose_260b.json`).
   - Exact Stage-1 verifier results (check count, 3-mode R4 SHA-256, `0` floats/`0` asserts).
   - Mandatory `SOP-27` Why-Peel (`T1-T4` sieve) + public-safe cross-pillar bridges (`incentre-lattices`, `HoloSphere`, `point-charges`, `Tidepool` spherical geometry, `math0`).
4. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi260_portals/RECEIPT_LPI260B_SPACE_REASON_AXIOMS.md` (`<=25L`, `0` em dashes!) summarizing exact axioms, strongest repaired theorem vs counterexamples, site/repo counts, Turn-0 RAG hits, verifier check count + 3-mode R4 SHA-256, and top cross-pillar unlocks.
