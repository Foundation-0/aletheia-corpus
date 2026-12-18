# Teorth Record Strike T1 — C49a (Sunflower / Triple-Conflict Hypergraph Exchange + Integer Perron Certificate)

You are executing a pure-mathematics record strike targeting **constant `49a`** in `teorth/optimizationproblems` (`main` pinned at `965c866653906f1a4bf5373ff30e21528bca0b3c`), guided by `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/TEORTH_OPT_PORTAL_CONVERGENCE.md` (Section 2, Strike #2) and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/TEORTH_OPT_STRIKE_SPEC.json`.

## Live Frontier to Beat (Check Fresh via `gh` First!)
- `teorth/optimizationproblems` `constants/49a.md` on `main`: `1.570428740017865` (unstarred), `> 1.571635112267*`.
- Best open PRs at portal snapshot: `#1093` (`> 1.571635184070193*`), `#1127` (`> 1.571642688886*`, `rho(M)^(1/15) ≈ 1.5716426888865005`; 10 states, 51 edges, 3536 words, 709 ordered state triples).
- First check `gh pr list --repo teorth/optimizationproblems --state open --search "49a"` to make sure no newer PR has raised the bar since the snapshot!

## Mathematical Strategy (Exact-Operator Transfer from Our Orgs)
1. Fetch the exact seed data, word lists, transition matrix `M`, state triples, and verification scripts from `teorth/optimizationproblems` (`constants/49a.md` and `#1127` / `#1093` via `gh` / public git/links). Replay `#1127`'s exact spectral radius and word-walk verification completely first.
2. Apply our triple-conflict hypergraph exchange & forward-closure machinery (cf. `Foundation-0/math0#155` joined puncture search, `#170` connected triple contact accounting, `Foundation-0/gfq-codes#22` 3-point hierarchy):
   - Build the conflict hypergraph for candidate 15-bit edge words (and test whether extending the edge/state graph or performing 1-for-2, 2-for-3, or Perron-weighted maximal independent exchanges on the 51 edge lists increases the exact spectral radius `rho(M)^(1/15)` strictly past `#1127`!).
   - Test both fixed-base-relation exchanges and relation-changing exchanges with full recomputation of reachable ordered state triples (`011` state-layer lifting / binary sunflower no-weight-2 coordinate predicate).
   - Also explore whether a slightly richer automaton (e.g. 11–12 states or refined edge split / higher block length if compatible with the exact asymptotic walk-extension lemma) strictly beats `#1127` with a compact exact integer Perron certificate `M v >= lambda v`, `v > 0`!
3. **Exact Certification & Kill Gates (Laws 3 & 4):**
   - Zero forbidden reachable triples, complete initial/terminal gluing cover, exhaustive verification of accepted-word interactions, strictly positive integer vector `v > 0`, exact rational/integer certificate proving `rho(M)^(1/15)` strictly exceeds `#1127`'s exact spectral radius (isolate old `rho(M)` by exact Sturm/integer arithmetic if needed).
   - Build an independent 0-shared-code exact-integer verifier (`int`/`fractions.Fraction`, `0` core floats, `0` bare `assert`s), run `>= 15` adversarial mutation kills, and pass `3/3` R4 parity (`python3 -I -B`, `-I -O -B`, `-I -B -W error`).

## Deliverables & Strict `SOP-23` / `teorth` Human-Review Policy
- **DO NOT open any PR on `teorth/optimizationproblems` directly!** (`teorth` requires human review before `gh pr create`.)
- **If `RECORD_BEATEN=YES`:**
  1. Open a PR on `Foundation-0/math0` in strictly disjoint directory **`teorth_c49a/`** (branch `feat/teorth-c49a-record`, author `Ahraz Arifuddin <shahid@askaconsult.com>`, `apros` prose, `0` internal IDs/host paths/model names/Co-Authored-By).
  2. Push a clean fork branch `ahrazzle/optimizationproblems:49a-lower-bound-improvement` (based on latest `teorth/optimizationproblems:main`) updating `README.md`, `constants/49a.md`, and any required verification artifacts matching `teorth`'s exact format (keep `*` consistent with `teorth`'s README legend).
  3. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/teorth_49a_pr/{diff.patch,body.md,VERIFICATION.md}` (`body.md` in crisp `apros` voice with concise AI disclosure per `CONTRIBUTING.md`, ZERO `"The asterisk stays..."` line, ZERO internal IDs/host paths/model names).
- **If `RECORD_BEATEN=NO`:**
  - Report exact best achieved value vs `#1127` and the verified structural obstruction. Open a `Foundation-0/math0` PR in `teorth_c49a/` ONLY if you prove a genuine `N1` exact structural theorem/impossibility certificate; otherwise save full notes to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/teorth_49a_pr/VERIFICATION.md`.

## Required Receipts (Write BOTH Identically, `<=20` Lines!)
Write identical key=value receipts to BOTH:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/teorth_c49a_receipt.txt`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/teorth_c49a_ext_receipt.txt`
Keys: `STATUS`, `RECORD_BEATEN` (`YES`/`NO`), `OLD_MAIN_BOUND`, `BEST_OPEN_PR`, `BEST_OPEN_PR_BOUND`, `NEW_BOUND`, `GAIN`, `MATH0_PR_URL`, `TEORTH_FORK_BRANCH`, `TEORTH_FORK_SHA`, `DIFF_PATH`, `BODY_PATH`, `VERIFICATION_PATH`, `INDEPENDENT_ORACLE`, `MUTANTS_KILLED`, `R4_PARITY`, `CORE_FLOATS`, `BARE_ASSERTS`, `PYCACHE`, `CLEANUP_OK`.
Clean up all temporary clones in `/tmp` via `shutil.rmtree` before exit.
