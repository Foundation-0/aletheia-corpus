# Full Portal Excavation, Author-Graph Sweep, SOP-19 Interposition, SOP-12 Ledger Registration & Approved 3rd-Party PR Inventory (`2026-12-28`)

**CRITICAL EXECUTION RULES:**
- NEVER call `self.wait`; run synchronous bash commands only.
- Cap every command at `<= 45s` (`timeout 45`). Never leave temporary clones in `expedition/` (clone into `/tmp/portal_exc_dec28/` and clean up when done).

## Output Target
Write your complete structured report to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec28/PORTALS_DEC28_EXCAVATION.md`
Include a crisp `## Executive Triage Table` (`<= 30` lines) at the very top ranking all discoveries by +EV for immediate Opus 5.6 / Astra strikes!

## Part 1 — Excavate ALL 5 GitHub Portals + Full Branches, Open PRs & Author Graphs (`SOP-9`, `SOP-10`, `SOP-18`)
Use `gh api` / `gh repo view` / shallow clones in `/tmp/portal_exc_dec28/` (public repos only, `isPrivate == false`, 0 CAPTCHA bypass):
1. **`Matthew-Eucaristo/math-problems`** (cited for Conjecture 1.5 of `arXiv:2612.37543`) + ALL public repos of user **`Matthew-Eucaristo`** (`SOP-10`).
   - Check EVERY branch, EVERY open PR, EVERY math problem solved/attempted, Lean files, scripts, and open gaps/bugs/upstream contribution opportunities!
2. **`Infinilux/xiaoti-kuangzuo`** (cited for Conjecture 1.5) + ALL public repos of user **`Infinilux`** (`SOP-10`).
   - Check EVERY branch, open PR, math problem, proof gaps, and novel techniques/conjectures!
3. **`LyLyTM/lubellposet-lab`** (also cited for Lubell poset experiments) + ALL public repos of user **`LyLyTM`**.
4. **`WissiW/aurel`** + ALL public repos of user **`WissiW`** (`SOP-10`).
   - Full code/README/architecture/branch/PR excavation! What is `aurel`? Exact bare operators, mathematical/engineering primitives, bugs/upstream PR opportunities, and cross-pollination with our stack!
5. **`waltonfuture/Riemann-8K`** + ALL public repos of user **`waltonfuture`** (`SOP-10`).
   - Full code/README/architecture/branch/PR excavation! What is `Riemann-8K`? Exact bare operators, datasets/models/proofs/benchmarks, bugs/upstream PR opportunities, and cross-pollination with our stack!

## Part 2 — Fetch Exact OEIS `A380592` Specification
- Fetch `https://oeis.org/A380592` and `https://oeis.org/A380592/internal` (via `curl -sL`) and record:
  - Exact mathematical definition of `A380592` (Double round-robin tournament problem),
  - Current published terms `a(1)..a(8)` (and check if `a(9)` or `a(10)` are already listed or not yet!),
  - Formulas, code, author, references, cross-references (`cf.`).
  - Record the PI's raw X-post claimed values:
    - `n(9)  = 6939097800033895442470737`
    - `n(10) = 121040215950296718995771508111153`

## Part 3 — Turn-0 Domain-Stripped Interposition (`SOP-19`)
For EACH of the 6 portals (`Matthew-Eucaristo/math-problems`, `Infinilux/xiaoti-kuangzuo`, `LyLyTM/lubellposet-lab`, `WissiW/aurel`, `waltonfuture/Riemann-8K`, `OEIS A380592`):
- Strip domain labels to bare mathematical operators (`Stage A -> Stage B`),
- Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title "<title>" --text "<bare-operator summary>" --json` (do NOT pass `--rag-db`!),
- Record top exact-operator hits and genuine transfers/obstructions (zero vocabulary smuggling, Law 5).

## Part 4 — `SOP-12` Living Ledger Registration (Zero-Drop, `<= 25` WIP Cap!)
Update disk-backed ledgers cleanly (preserving exact formatting):
1. Append 4 JSONL entries (`LPI-413` Conjecture 1.5 math portals `Matthew-Eucaristo`/`Infinilux`/`LyLyTM`, `LPI-414` `WissiW/aurel` & `waltonfuture/Riemann-8K`, `LPI-415` OEIS `A380592` `n(9)/n(10)` verification & `n(11)` push, `LPI-416` PI third-party PR approval wave) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_INBOX.jsonl`.
2. Add concise entries to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_IDEAS_LEDGER.md`, `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md`, and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md` — **strictly enforcing `<= 25` open WIP rows** in `EXPERIMENTATION_QUEUE.md` (archive/mark closed any completed Play 1 / Play 3 / FMM #438 rows 1-for-1!).

## Part 5 — Inventory ALL Staged & Approved 3rd-Party PR/Comment Candidates (`SOP-23`)
Raz just explicitly **approved third-party PR(s) posting**!
Scan `cartography/UPSTREAM_PR_QUEUE.md` and `scratch/sprint_dec24/` + `scratch/astra_blitz2_dec27/` for EVERY staged, verified, held 3rd-party PR or technical issue comment waiting on PI sign-off, specifically checking:
1. `google-deepmind/formal-conjectures` (`held_candidate/Bridge.lean` for Sharp Lubell Conjecture 1.5 `#12704`/`#12705`, plus any other held formal-conjectures candidates like Erdős `#811` if verified!),
2. `Cyphrme/factoring-trust` (check `scratch/` for any staged verified PR/bugfix/report!),
3. `jschmied/slrn#135` (check exact staged comment file!),
4. `heht24-cyber/fmm-oblique-records` & `dronperminov/fastmatrixmultiplication` (`peer_contributions/sparse_reader.patch`, `rational_parity.patch`!),
5. `unitaryfoundation/qldpc-challenge` (check exact staged code/PR files and leaderboard rules!),
6. Any other freshly staged held 3rd-party PRs from Dec 25–28!
For each candidate, list: exact repo, live `isPrivate`/`license`/`CONTRIBUTING.md` status, exact local file paths, whether blinded audit + `apros 0/0` is already DONE or STILL NEEDED before posting, and exact recommended PR/comment target!

Clean up `/tmp/portal_exc_dec28/` before finishing.
