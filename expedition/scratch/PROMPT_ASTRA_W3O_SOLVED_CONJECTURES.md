# Wave 3O · Full Excavation, Adversarial Audit, `SOP-19` Interposition & PR-Ready Contribution for `1337isnot1337/solved-conjectures`

You are working in `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3o-solved-conjectures` (create this fresh local directory; NO pushes, NO remote PR creation yet, NO Lean/Lake builds while `/tmp/astra_lean_pool.lock` is busy, NO GPU, NO paid APIs). Keep peak RSS < 250 MiB and run strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`).

## Mission (PI Collaborator Portal: `https://github.com/1337isnot1337/solved-conjectures/`)
Perform a thorough, mathematically rigorous Aletheia excavation of `https://github.com/1337isnot1337/solved-conjectures/` (a past collaborator's repository; contributing PRs are welcome once verified):

### Step 1 — Complete Repo, Branch, PR & Author-Graph Excavation (`SOP-9`, `SOP-10`, `SOP-18`)
1. Clone `https://github.com/1337isnot1337/solved-conjectures.git` (fetching ALL remote branches) into `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3o-solved-conjectures/repo`.
2. Enumerate ALL branches, recent commits, open/closed PRs, and open/closed issues via `gh api` / `gh pr list` / `gh issue list` (read-only).
3. Run **`SOP-10` Author-Graph Expansion**: list public repos of `1337isnot1337` (`gh repo list 1337isnot1337 --visibility public --limit 50 --json name,description,updatedAt,url`) to map sibling math/verification portals without missing context!
4. Map outbound references/papers/conjectures linked inside the repo (`SOP-18`, public links only, 0 CAPTCHA bypass).

### Step 2 — Turn-0 Domain-Stripped Interposition (`SOP-19`) & `Foundation-0/ground0` Bridge
1. Strip domain labels to bare mathematical operators (`Stage A -> B`) for the core conjectures/proofs in the repo.
2. Run our local interposer tool on the stripped summary:
   `python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" --title "1337isnot1337/solved-conjectures" --text "<stripped operator summary>" --json`
   (save JSON output to `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3o-solved-conjectures/interpose_hits.json`).
3. Explicitly check Law-5 exact-operator connections (NO vocabulary smuggling!) to our `Foundation-0/ground0` theorem vault, `math0`, `incentre-lattices`, `rigid-realizations`, `gravity`, `continuum`, `bayt-al-hikma`, and today's Barba unique completion (`astra-m1-stepanov`)!

### Step 3 — Independent Forensic & Adversarial Verification (`Laws 2, 3, 4`) + `SOP-27` Recursive "Why?" Peeling
1. Audit EVERY conjecture/proof/formalization/script in the repository thoroughly (no skimming, `K-11` anti-skim depth!):
   - If Lean/Coq files exist: inspect EVERY theorem statement vs the actual conjecture (check for definition mismatches, vacuous/unused hypotheses, `sorry`/`admit`/`axiom`/`native_decide`, hidden classical axioms, or subtle boundary off-by-ones — static audit + exact-$\mathbb{Q}$ Python cross-check; do NOT run `lake build` unless strictly needed and ONLY under `flock -w 900 /tmp/astra_lean_pool.lock`, NEVER run `leanchecker --help`!).
   - If Python/C/LaTeX proofs exist: independently verify key claims with zero-shared-code `fractions.Fraction`/`int` oracles, test boundary cases and small-parameter exhaustive checks, and search for any missing guard, rounding bug, edge-case gap, or proof strengthening!
   - Steelman before critiquing (`Law 2`): separate prototype friction from genuine mathematical structure; grade each conjecture honestly (`VERIFIED` / `PARTIAL` / `GAP_FOUND` / `FALSIFIED`, plus `N0`/`N1` scope!).
2. Apply **`SOP-27` Recursive "Why?" Peeling** (Layers 1 → Bedrock, 0 metaphysics) to the strongest verified theorem(s) in the repo: *Why does this conjecture hold? What structural/algebraic generator causes it to surface? Where is its exact sharpness boundary?*

### Step 4 — Stage the Highest-Value PR-Ready Contribution Locally
Identify the **#1 highest-value, concrete, mathematically rigorous contribution** we can offer back to `1337isnot1337/solved-conjectures` as a clean PR (for example: fixing a verified gap/edge case/vacuous hypothesis, adding an independent exact-$\mathbb{Q}$ / C11 verification certificate & R5 mutation suite, tightening a bound / closing an open subcase, or formalizing/simplifying an unverified lemma):
- Implement it cleanly on a local branch `feat/independent-cert-and-strengthening` (or a domain-specific clean branch name) inside `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3o-solved-conjectures/repo` (ZERO pushes yet!).
- Zero bare `assert`s, `3x -I -B` byte-identical verification, `>= 20` R5 mutants killed (`100%`), zero internal IDs (`Wave 3O`, `Astra`, `SOP-*`, `CS-*`, `LPI-*`, `[REDACTED_SECRET:unix_home_path]`) anywhere in tracked repo files!
- Also note which verified general theorems/lemmas (cleanly attributed & license-respecting!) qualify to accrue to `Foundation-0/ground0`!

## Deliverables
1. Full report `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3o-solved-conjectures/EXCAVATION_REPORT.md` + `SHA256SUMS` (`sha256sum -c SHA256SUMS`).
2. Crisp `<=35`-line executive receipt at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W3O_SOLVED_CONJECTURES_DEC11.md` with repo inventory, author-graph highlights, per-conjecture audit verdicts, `SOP-27` "Why?" bedrock summary, exact Law-5 interposition hits, and the staged PR-ready contribution (branch, commit SHA, test/mutant counts, SHA-256s).
