# Mission: Register LPI-126 (Paul Erdős Portal & Lattice Convergence) + Fetch Live Erdős Open-Problem Dataset

## Scope & Constraints (Light Tier `gpt-6.1-terra`)
- `LAKE_BUILDS=0`, `GPU_RUNS=0`, `PYCACHE=0`, `THIRD_PARTY_PRS=0`, `SPEND_USD=0`, `WEIGHTS=0`.
- Zero host-path leaks (`[REDACTED_SECRET:unix_home_path]/...`) in any tracked ledger/audit entry where relative paths are used; follow exact existing schemas of every file you edit!

## Step 1: SOP-12 Registration of `LPI-126`
Inspect the tail (last ~40 lines) of each file to match exact formatting, then update cleanly:
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md`:
   - Add **`LPI-126`** (`ALIVE`, timestamp UTC): *Paul Erdős Oeuvre & Open Problems Portal × Lattice-Heavy Exact-Operator Convergence* — dual-model offensive assigning `gemini-4-neon-xhigh` to 7-pillar bare-operator convergence (`Foundation-0/*`, `Moissanite-Labs/*`, `Bayt al-Ḥikma`) and `codex` `gpt-6.3-astra` (`xhigh`) to frontier pure-math strikes on verified-open Erdős problems (especially lattice geometry, unit/distinct distances, integer distance sets, covering systems, binomial/$p$-adic carries, Erdős–Moser/Faulhaber, Sidon/additive bases, polynomial roots, and extremal/spectral bounds).
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_INBOX.jsonl`:
   - Append one valid JSON line matching the exact schema (`id`, `kind`, `ts_utc`, `text`, `status`, `active_operators`, `pointers`) for `LPI-126`.
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md`:
   - Check current open WIP count (must stay `<= 25`! Currently ~`16/25`).
   - Add 2 crisp preregistered queue entries:
     - `EXP-ERDOS-CONVERGE-1` (`gemini-4-neon-xhigh` 7-pillar bare-operator convergence & verified-open strike matrix across Erdős oeuvre + `teorth/erdosproblems`)
     - `EXP-ERDOS-ASTRA-MATH-1` (`codex` `gpt-6.3-astra` `xhigh` frontier pure-math exact-$\mathbb{Q}$/algebraic/lattice strikes on top verified-open Erdős targets)
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md`:
   - Append a SHA-256 preregistration block for `LPI-126` (`EXP-ERDOS-CONVERGE-1` & `EXP-ERDOS-ASTRA-MATH-1`) matching the exact format used for `LPI-125` (inspect the `LPI-125` entry at the tail of `AUDIT_LOG.md` first!).
   - Verify no syntax/JSONL break and no new host-path leaks.

## Step 2: Fetch Live Canonical Erdős Open-Problems Dataset & Local Prior-Art Inventory
Create `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/` and populate:
1. Fetch live `data/problems.yaml` from `https://github.com/teorth/erdosproblems` (via `gh api repos/teorth/erdosproblems/contents/data/problems.yaml --jq .download_url` or `curl -fsSL https://raw.githubusercontent.com/teorth/erdosproblems/main/data/problems.yaml` — also check latest commit SHA of `teorth/erdosproblems` `main` via `gh api repos/teorth/erdosproblems/commits/main --jq .sha`). Save raw file to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/problems.yaml`.
2. Also check `https://github.com/google-deepmind/formal-conjectures` or `teorth/erdosproblems` repo metadata (`gh repo view teorth/erdosproblems`, open PRs / recent commits count) and list any existing Erdős-related work already in:
   - `Foundation-0/math0`, `Foundation-0/incentre-lattices`, `Foundation-0/point-charges`, `Foundation-0/continuum`, `Foundation-0/fractals`, `Foundation-0/quotient-lp` (via `gh search` or repo tree/PR search — do NOT clone huge repos, use `gh api` / `gh pr list` cleanly!)
   - `cartography/frontier_portals.md` and `cartography/CONVERGENCE_WEAVES.md` (via `rg -ni "erdos|erdős"`).
3. Write a clean stdlib Python parser script (run with `python3 -I -B`, zero `__pycache__`, zero bare `assert`s) that parses `problems.yaml` and writes:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/ERDOS_OPEN_INDEX.json`: full structured index of all problems with `status.state` (`open`, `proved`, `disproved`, `solved`, etc.), counts by status, counts by tag, and all **OPEN** (and `falsifiable`/`verifiable`) problems annotated with `number`, `prize`, `status`, `tags`, `oeis`, `formalized`.
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/ERDOS_LATTICE_AND_OPERATOR_SHORTLIST.md`: compact, readable Markdown catalog grouped into 6 high-leverage buckets matching our exact-operator arsenal:
     1. **Lattice Geometry, Distances, Convexity & Discrete Point Sets** (`geometry`, `distances`, `convex`, `lattices`, `unit distances`, `distinct distances`, `planar`, `discrepancy`)
     2. **Binomial Coefficients, $p$-Adic Valuations, Factorials & Powers** (`binomial coefficients`, `factorials`, `powers`, `divisors`, `number theory`)
     3. **Covering Systems, Unit/Egyptian Fractions & Diophantine Equations** (`covering systems`, `unit fractions`, `diophantine`, `egyptian`)
     4. **Sidon / $B_h$ Sets, Additive Bases, Turán/Ramsey & Extremal Hypergraphs / LP-Delsarte** (`sidon sets`, `additive basis`, `additive combinatorics`, `ramsey theory`, `graph theory`, `hypergraphs`, `combinatorics`)
     5. **Polynomials, Roots, Equidistribution & Harmonic/Spectral Analysis** (`polynomials`, `analysis`, `complex`, `irrationality`, `transcendence`)
     6. **Existing Local Foundation-0 / Collaborator Overlap Check** (so we never duplicate solved problems!).
   - Keep `ERDOS_LATTICE_AND_OPERATOR_SHORTLIST.md` clean and well-structured (`<= 600` lines) with exact Erdős problem numbers (`#N`), tags, prizes, OEIS IDs, and `formalized` status so `gemini-4-neon-xhigh` can read it rapidly and fetch full problem statements from `erdosproblems.com/<N>` or `teorth/erdosproblems` for its top candidates!

## Step 3: Receipt
Write a concise receipt (`<= 22` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi126_erdos_ingest_receipt.txt` containing:
- `LPI_ID=LPI-126`, `PREREG_SHA256`, `QUEUE_WIP`, `TEORTH_SHA`, `TOTAL_PROBLEMS`, `OPEN_PROBLEMS`, `LATTICE_GEOM_OPEN`, `BINOM_PADIC_OPEN`, `COVERING_FRAC_OPEN`, `SIDON_EXTREMAL_OPEN`, `POLY_ANALYSIS_OPEN`, `LOCAL_OVERLAPS_FOUND`, `SHORTLIST_PATH`, `INDEX_JSON_PATH`, `HYGIENE=PASS`, `PYCACHE=0`.
