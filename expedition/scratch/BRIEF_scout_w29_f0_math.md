# Scout Brief: `scout-w29-f0-math` — Wave-29 Excavation (`Foundation-0/math0` PR `#1` Merge + `Ergodex-Labs/Ramsey-6-6-result` & Full `Ergodex-Labs` Org Portfolio)

## 0. Strict Rules & Context Hygiene
- **STRICTLY READ-ONLY CPU SCOUT:** ZERO GPU, ZERO edits to shared cartography ledgers (`VALUE_CAPTURE_LEDGER.json`, `UNIFIED_OPERATOR_ATLAS.md`, `AUDIT_LOG.md`, `frontier_portals.md`, `epistemic_rag.sqlite`), ZERO git pushes/PR edits.
- **Public Boundary (`SOP-9/10/18`):** Verify `isPrivate == false` on EVERY GitHub repo before inspecting/citing. ZERO CAPTCHA/paywall bypasses.
- **Strict Law-2 + Law-4 Discipline (`N0` Default / Extraordinary-Claim Quarantine):** For `Ramsey-6-6-result` and every other `Ergodex-Labs` math claim, NEVER dismiss prematurely AND NEVER accept from README titles — inspect actual proof files/verifiers/Lean/SAT/combinatorial witnesses line-by-line, check for `sorry`/`axiom`/`native_decide`/truncation/bugs/exact scope (lower bound vs upper bound vs conditional vs finite subgraph!), and design independent exact-$\mathbb{Q}$/SAT/Lean falsifiable checks!
- Keep context lean (`<=120L` slices, `rg -n`, `PYTHONDONTWRITEBYTECODE=1`, `$HOME`/relative paths only — ZERO `unix_home_path` leaks!).

## 1. Targets to Excavate Deeply (`SOP-9`, `SOP-10`, `SOP-18`, `SOP-19`, `SOP-16`, `SOP-22`)
1. **`Foundation-0/math0` PR `#1` JUST MERGED (HIGHEST PRIORITY FOR PILLAR B: `aletheia` $\times$ `cave-expedition` $\times$ `continuum` $\times$ `Foundation-0/*`!):**
   - Inspect `gh pr view 1 -R Foundation-0/math0` (merge SHA, merged timestamp, files changed, theorem inventory!) and `gh pr list -R Foundation-0/math0 --state open --json number,title,mergeable,mergeStateStatus` (check whether ANY of our open PRs `#59..#66`, `#71` now have merge conflicts with newly merged `main`!).
   - Catalog the exact bulk of theorems/modules/proofs merged via PR `#1` into `Foundation-0/math0` (pure-`Init` vs Mathlib, Lean version, exact mathematical families: OEIS, combinatorics, number theory, spectral/LP/algebra, certificates).
   - Map exact-operator cross-pollination (Law 5 `OWN_TERMS_FIRST`) from the newly merged `math0` theorems into **`Foundation-0/aletheia` (the method), `Foundation-0/cave-expedition` (the seed), `Foundation-0/continuum` (the roots), `quotient-lp-bounds`, `ramanujan`, `spectral-inertia`, `bayt-al-hikma`** (and note any already-proved lemmas that naturally double as opportunistic `lefttosolve` bonus matches without making that primary!).
2. **`https://github.com/Ergodex-Labs/Ramsey-6-6-result` + FULL `Ergodex-Labs` PUBLIC ORG PORTFOLIO (`SOP-9/10/18`):**
   - Verify `isPrivate == false` on `Ergodex-Labs/Ramsey-6-6-result` AND enumerate **ALL public repos in `Ergodex-Labs`** (`gh api orgs/Ergodex-Labs/repos` or `users/Ergodex-Labs/repos` + symmetric Hugging Face org/author check + contributors' public repos `SOP-10`!) — the user explicitly flagged `"& new math proof: Ergodex-Labs/Ramsey-6-6-result & other results"`!
   - Inspect ALL non-`main` branches and open PRs across `Ergodex-Labs` repos (`SOP-9`).
   - Deep-inspect `Ramsey-6-6-result` (actual Lean/Python/C++/SAT/DRAT/certificate/graph files — check exact claim: e.g. $R(6,6) > 102$? $R(6,6) \le 160$? exact value? Check whether a concrete vertex-coloring adjacency witness exists and can be independently verified for clique-freeness $K_6$ / $\overline{K_6}$, or whether Lean files have hidden `sorry`/`axiom`/`native_decide`/statement bugs!).
   - Deep-inspect every other significant public result repo in `Ergodex-Labs` with the same Law-2 Steelman + Law-4 Verification lens!

## 2. Mandatory Turn-0 Interposition & Forward-Unlock Ranking
1. Run `python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" --title "Wave-29 Math0-PR1 Ergodex Ramsey-6-6" --text "<domain-stripped primitives>" --json` (`SOP-19`, across ALL 7 pillars + `SOP-16` `Bayt al-Ḥikma` heritage check, Law 5 `OWN_TERMS_FIRST`).
2. Score top `U-1..U-5` Stage-1 falsifiable experiments (`EXP-Q116a..e`) via pure-$\mathbb{Q}$ Smith `EV/cost` (`tools/forward_unlock_explorer._score_path_smith_pure_q`, `fractions.Fraction`, `0` floats, strictly monotonic order!) specifically targeting **`aletheia` / `cave-expedition` / `continuum` / `math0` / `quotient-lp-bounds` / `ramanujan`** theorems with concrete `< 10 min` kill gates (`KILL_IF`).

## 3. Deliverables & Verification
1. Write cycle-free link DAG JSON to `$HOME/Projects/expedition/scratch/WAVE29_MATH_DAG.json` (verify Kahn topological sort `cycle_free_verified == true`).
2. Write comprehensive Law-4 excavation report to `$HOME/Projects/expedition/scratch/WAVE29_MATH_MATH0PR1_RAMSEY66.md`.
3. Verify BOTH files via `PYTHONPATH="$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine" python3 -B -m aletheia audit-check <PATH> --safety-scan --include-host-hygiene --strict-ancestors` (`PASS`, `0` leaks, `0` CRLF).
4. Close with `post_message` (`<=8L / <=1,500 B` `[done]` summarizing `math0` PR `#1` theorem inventory + open-PR conflict check, `Ergodex-Labs/Ramsey-6-6-result` & sibling repos verdict/audit, top `EXP-Q116*` ranked unlock, and both file SHA-256s) + `swarm_wait` in the same final turn.
