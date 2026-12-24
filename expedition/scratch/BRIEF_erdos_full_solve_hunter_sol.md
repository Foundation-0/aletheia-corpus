# Pure-Mathematics Research Survey: Genuinely Open, Full-Closure Erdős Problems (`LPI-129`)

## Objective
Identify **15 genuinely open, unclaimed Erdős problems** from `teorth/erdosproblems` that are **amenable to a complete YES/NO resolution (full proof OR full finite/explicit counterexample)** — NOT mere asymptotic constant improvements or optimization-bound tweaks.

## Inputs Already on Disk
- Cached database (refresh from live `teorth/erdosproblems` main first!):
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/problems.yaml`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/COLLAB_SWEEP_1337_0THERNES.md` (read summary/patterns of what `1337isnot1337` and `0thernes` actually solved — AND exclude every problem number they already solved or claimed!)
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/ERDOS_7PILLAR_CONVERGENCE_MATRIX.md` (note our own exact-operator strengths: lattices, $p$-adic valuations/Newton polygons/Kummer-Lucas, Schur complements/Delsarte LP/Farkas certificates, covering systems/CRT, graph/hypergraph extremal constructions, Sidon/unit-fraction/binomial combinatorics).

## Mandatory Step-by-Step Protocol
1. **Fresh Live Database & Claim Check (CRITICAL — Zero Duplicate or Already-Solved Targets!):**
   - Fetch the latest `data/problems.yaml` from `https://raw.githubusercontent.com/teorth/erdosproblems/main/data/problems.yaml` and save to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/problems_live.yaml`.
   - Query live open PRs on `teorth/erdosproblems` via `gh pr list -R teorth/erdosproblems --state open --limit 100 --json number,title,url` and recently merged PRs (`--state merged --limit 60 --json number,title,mergedAt`) so you exclude ANY problem with an active or recently merged solution PR!
   - Also check `gh api repos/1337isnot1337/solved-conjectures/git/trees/main?recursive=1` (or recent commits) to exclude every problem solved in `1337isnot1337/solved-conjectures` as of today.
   - Filter `problems_live.yaml` strictly to problems where `status.state` is `open`, `falsifiable`, or `verifiable` (i.e., genuinely unresolved — exclude `proved`, `disproved`, `solved`, `proved (Lean)`, `disproved (Lean)`, `solved (Lean)`, `decidable` if already resolved, `not provable`, `independent`).

2. **Triage for Full Binary Closure (NOT Constant Tweaks!):**
   - From the genuinely open pool, filter OUT:
     - Famous multi-decade brick walls (`prize` >= `$500`, or iconic named conjectures like Erdős–Straus, Erdős–Turán, Collatz-like, ABC-like, Roth/Szemerédi quantitative gaps, Twin/Goldbach-adjacent).
     - Pure optimization / asymptotic constant questions ("find the best constant $c$", "improve the exponent $o(1)$", "determine the exact growth rate of $f(n)$") UNLESS the problem asks a crisp **YES/NO** existence/characterization/finiteness/counterexample question that closes the problem completely!
   - Prioritize **four high-yield full-closure archetypes**:
     - **Class A — Finite Counterexample / Disproof (`falsifiable` tag or universal "for all $n$ / all graphs / all sets / all $k$" claim):** Where a finite witness (via SAT/CP-SAT/ILP, C++ search, CRT/modular construction, algebraic graph/hypergraph, cyclotomic/Paley/Cayley/Golay/finite-field construction, or exact rational/integer example) immediately **DISPROVES** the problem completely!
     - **Class B — Elementary Number Theory / $p$-adic / Valuation / Divisibility / Binomial / Unit-Fraction / Factorial / Covering / Base-Representation Closure:** Where Kummer/Lucas/LTE/$p$-adic Newton polygons, elementary modular obstructions, CRT, covering constructions, or finite case splits can completely resolve the problem (`YES` or `NO`) — and ideally formalize cleanly in Lean 4!
     - **Class C — Graph / Hypergraph / Ramsey / Coloring / Sidon / Set-System / Discrete Geometry Explicit Construction or Obstruction:** Where a clean explicit construction (algebraic, projective, tensor, blowup, Cayley, lattice, probabilistic-alteration derandomization) or exact LP/Delsarte/spectral/Cauchy–Schwarz obstruction completely resolves the problem (`YES` or `NO`)!
     - **Class D — Low-Attention / Old Hand-Computation Frontier:** Open problems from the 1960s–1990s where small-case checks stopped early (or were never revisited with modern exact computation + algebra) and NO one has posted a solution or fatal partial obstruction in the `erdosproblems.com` comments!

3. **LIVE Verification on `erdosproblems.com/<N>` (MANDATORY FOR EVERY SHORTLISTED CANDIDATE!):**
   - For your top `~35–45` candidate problem numbers, fetch the actual live HTML page `https://www.erdosproblems.com/<N>` AND `https://www.erdosproblems.com/forum/thread/<N>` (if linked/available; check how comments appear on `erdosproblems.com/<N>` or `/forum/thread/<N>`).
   - Extract:
     - The **exact full verbatim mathematical statement** (including all LaTeX / conditions / edge cases!).
     - Every **forum comment / note / partial progress / claimed solution / reference**!
   - **IMMEDIATELY REJECT** any problem where:
     - A forum comment or paper already proves/disproves it (even if `problems.yaml` hasn't been updated yet!), OR
     - Comments reveal it reduces directly to a famous unsolved conjecture (e.g., Schinzel's Hypothesis H, Bunyakovsky, Cramér, GRH, Hadamard conjecture, etc.), OR
     - The problem is ambiguous/ill-posed in a way Tao or commenters already flagged as unfixable.

4. **Quick Empirical Sanity Probe on Top 15 (Optional 10–30s Python check per Class-A candidate):**
   - For the top Class-A (disproof-candidate) problems, you may run tiny fast Python sanity checks (`<=5s` each) to confirm small-$n$ behavior and verify the problem is crisp, well-defined, and genuinely interesting (note if you spot an immediate small counterexample — verify carefully against the exact statement!).

5. **Deliverables:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/FULL_SOLVE_CANDIDATES_RANKED.json` containing structured records for the **top 15 vetted genuinely open full-closure candidates** (5 Class A Disproof, 5 Class B Number Theory/Algebra/Covering, 5 Class C Graph/Hypergraph/Geometry/Combinatorics), each with:
     - `problem_number`, `url`, `archetype` (`A`/`B`/`C`), `yaml_status`, `tags`, `prize`, `formalized`
     - `exact_statement` (verbatim from `erdosproblems.com/<N>`)
     - `forum_status` (verified date + summary of comments/references + `OPEN_CONFIRMED: true`)
     - `full_closure_direction` (`DISPROOF_COUNTEREXAMPLE` | `EXPLICIT_CONSTRUCTION` | `EXACT_PROOF` | `OPEN_EITHER_WAY`)
     - `why_solvable_now` (exact mathematical/computational wedge + connection to our exact-operator toolkit if applicable)
     - `recommended_solver_cli` (`gpt-6.3-astra ultra`, `claude-opus-5-5 high`, `qwen4-max`, `devin fusion`)
     - `lean4_feasibility` (`HIGH` | `MEDIUM` | `LOW`)
     - `falsification_trap_check` (subtle edge cases or misreadings to guard against!)
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/FULL_SOLVE_CANDIDATES_RANKED.md` (clean readable report of all 15 targets + list of rejected candidates with exact reasons why they were filtered out).
   - Write a compact `<=25`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_full_solve_hunter_receipt.txt` summarizing:
     - `STATUS=DONE`
     - `LIVE_YAML_OPEN_COUNT=<N>`
     - `CANDIDATES_SCRAPED=<N>`
     - `REJECTED_ALREADY_SOLVED_OR_BLOCKED=<N>`
     - `TOP_6_IMMEDIATE_TARGETS=<list of 6 best #N with 1-line archetype + direction + recommended CLI>`
     - Paths to JSON + MD outputs.

## Hygiene
- Do NOT write `__pycache__` (`PYTHONDONTWRITEBYTECODE=1`), do NOT leave stray temp repos, keep all outputs inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/`.
- Be ruthlessly honest (`Law 4`): never inflate a well-known hard conjecture as "easy" — pick targets where a concrete mathematical or computational mechanism genuinely has a real shot at **full closure**.
