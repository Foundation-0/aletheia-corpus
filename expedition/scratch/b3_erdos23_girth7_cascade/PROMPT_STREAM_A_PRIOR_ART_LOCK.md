# Stream A: Definitive Law-4 Prior-Art Lock (EGS 1992 + Odd-Girth >= 2k+1) & Registry/Template Check

You are running **Stream A** of the `SOP-29 B3` Breakthrough Cascade for our end-to-end Lean 4 proof of Erdos's odd-girth `>= 7` bipartization bound (`D_2(G) <= N^2 / 49`, sharp for balanced `C_7` blow-ups) and low-`C_5` bound (`#C_5 <= N^5 / 60000 => D_2(G) <= N^2 / 25`).

**Hard constraints:**
- Zero em dashes (`U+2014`) and zero en dashes (`U+2013`) in ALL output markdown files.
- Never fabricate citations, theorem numbers, or page numbers. Verify everything directly from primary sources / live web/API queries / local files.
- Enforce `SOP-29` Rule #1 (Exact Object & Prior-Art Lock): keep *proved theorem*, *registry omission*, and *open conjecture* strictly separated.

## Tasks
1. **Read existing prior-art notes first (do not duplicate work blindly):**
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi278_jsp_and_pingpong/PRIOR_ART_ERDOS23_DEEP_CHECK.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi278_jsp_and_pingpong/ODD_GIRTH7_STATUS_CHECK.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi278_jsp_and_pingpong/ODD_GIRTH7_EXHAUSTIVE_SUMMARY.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi278_jsp_and_pingpong/ODD_GIRTH7_CITATION_SWEEP.md`
2. **Close the ONE remaining provisional item: Erdos-Gyori-Simonovits 1992 (EGS 1992) full-text / exact theorem audit:**
   - Paper: P. Erdos, E. Gyori, M. Simonovits, *"How many edges should be deleted to make a triangle-free graph bipartite?"*, Colloq. Math. Soc. Janos Bolyai 60, Sets, Graphs and Numbers, Budapest (1991/1992), pp. 239-263.
   - Search online (via `curl`/Python against Semantic Scholar, OpenAlex, arXiv, Renyi/REAL repository, MathSciNet/zbMATH snippets, Google/DuckDuckGo, and papers that cite EGS 1992 in full detail such as Furedi-Simonovits `arXiv:1306.5167`, Sudakov 2007 `arXiv:math/0609027`, Balogh-Clemen-Lidicky `arXiv:2103.14179`, Fox-Himwich-Mani `arXiv:2102.10220`, Liu-Pikhurko-Sharifzadeh, Norin-Yepremyan, Hu-Lidicky-Martins-Norin-Volec, etc.) to establish with full precision:
     - What exact theorems EGS 1992 actually proves (e.g., dense triangle-free graphs with `e(G) >= n^2/5` are close to `C_5` blow-ups / `D_2(G) <= e(G) - ...`? Any `{K_3, C_5}`-free result? Any `C_7` blow-up theorem?).
     - Whether ANY paper through December 2026 proves `D_2(G) <= n^2 / 49` for all `{K_3, C_5}`-free (odd girth `>= 7`) graphs, OR proves any dedicated odd-girth `>= 7` bipartization bound better than the general triangle-free bound (`n^2/23.5` from BCL 2021 / `n^2/18` from EFPS 1988).
     - Whether ANY paper proves `D_2(G) <= n^2 / (2k+1)^2` for any `k >= 3`, OR proves `#C_5 <= c n^5 => D_2(G) <= n^2 / 25` (check Balogh-Clemen-Lidicky / Fox-Himwich-Mani / Sudakov / Korandi-Sudakov / Hatami-Hladky-Kral-Norine-Razborov / etc.!).
     - Check whether `C_5`-free triangle-free graphs with `e(G)` large have a known `C_7` blow-up theorem (e.g. Andrasfai-Erdos-Sos / Jin / Brandt / Thomassen / Chen-Jin-Koh / Gyori-Li / Lv-Lu / etc. for homomorphisms to `C_7` or chromatic number of `{K_3, C_5}`-free graphs, vs unconstrained edge-deletion `D_2(G)`!). Clearly distinguish minimum-degree / homomorphism theorems (like `delta(G) > 2n/7 => bipartite` by Andrasfai-Erdos-Sos 1974!) from unconstrained edge-deletion `D_2(G) <= n^2/49`!
3. **Check live registries & PR #309:**
   - Check `https://www.erdosproblems.com/23` (exact current status, comments, forum notes if accessible) and `https://erdosproblems.ai/problems` (whether #23 appears).
   - Check `google-deepmind/formal-conjectures` via `gh api` for `FormalConjectures/ErdosProblems/23.lean` (exact file content & statement if present, and how it compares to our `Erdos23EndToEnd.lean` statement!).
   - Check `Foundation-0/math0` PR #309 (`gh pr view 309 --repo Foundation-0/math0 --json state,mergeable,reviewDecision,statusCheckRollup,comments`), any open Breakthrough Tracker issue on `Foundation-0/math0` (`gh issue list --repo Foundation-0/math0 --state open --limit 15`), and locate the canonical `paper.tex` template and Palomar spec examples in `[REDACTED_SECRET:unix_home_path]/Projects/math0`.

## Deliverables (write BOTH files)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/b3_erdos23_girth7_cascade/PRIOR_ART_LOCK_EGS92.md` (full verified evidence table, exact citations, URLs/DOIs/arXiv IDs, exact distinction between AES min-degree / EGS dense / EFPS / BCL / FHM / FS Conj 14.12 / our Theorems A & B, plus `formal-conjectures` #23 comparison, `math0` template paths, and final Law-4 verdict).
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/b3_erdos23_girth7_cascade/PRIOR_ART_LOCK_SUMMARY.md` (`<= 28` lines, concise receipt for coordinator).
