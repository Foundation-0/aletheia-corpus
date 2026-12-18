# Pure-Mathematics Survey: The 70 `open (Lean)` / `falsifiable (Lean)` / `verifiable (Lean)` Erdős Problems (`LPI-129b`)

## Objective
Our first `LPI-129` survey (`FULL_SOLVE_CANDIDATES_RANKED.md`) deliberately excluded the **70 genuinely open Erdős problems** whose status in `problems_live.yaml` is `open (Lean)`, `falsifiable (Lean)`, or `verifiable (Lean)`.
Those 70 problems are HIGH-LEVERAGE FULL-CLOSURE GOLD because:
1. They are STILL **OPEN** (only their *statement* has been formalized in Lean 4 in `google-deepmind/formal-conjectures`, NOT their proof!).
2. Having an official Lean 4 statement eliminates statement ambiguity AND enables instant, irrefutable **Lean 4 formal full-solve verification**!

## Protocol
1. Filter `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/problems_live.yaml` strictly to rows where `status.state` is in `{"open (Lean)", "falsifiable (Lean)", "verifiable (Lean)"}` (~70 rows).
2. Exclude:
   - Any problem already solved/claimed in live `teorth/erdosproblems` open/merged PRs, `FormalConjectures` open/merged PRs, `1337isnot1337/solved-conjectures`, `0thernes`, or our own previously worked tracker problems.
   - Famous multi-decade brick walls (`prize >= $500` or iconic named conjectures).
   - Pure optimization/asymptotic-constant problems without a crisp binary YES/NO full-closure endpoint.
3. For ALL remaining non-brick-wall candidates (aim to vet all ~30–45 of them!), fetch live `https://www.erdosproblems.com/<N>` + forum thread + the exact `FormalConjectures/ErdosProblems/<N>.lean` file (from GitHub raw or API) to confirm:
   - Truly open (`OPEN_CONFIRMED: true`, zero unpublished/forum solutions!).
   - Exact Lean 4 theorem statement (and check whether the Lean 4 formalization has any bug/loophole — NEVER exploit a Lean formalization bug! Only target genuine mathematical full solves of the real Erdős problem!).
4. Rank the **TOP 10 GENUINELY OPEN `*(Lean)` FULL-CLOSURE TARGETS**, prioritizing:
   - `falsifiable (Lean)` / finite counterexample / disproof targets (instant full solve via SAT/ILP/C++/algebraic witness + Lean `decide`!).
   - Elementary NT / covering / $p$-adic / binomial / divisor / Sidon / graph / hypergraph / Ramsey / discrete-geometry problems closable by complete proof or explicit construction.
5. Save:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/FULL_SOLVE_OPEN_LEAN_RANKED.json`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/FULL_SOLVE_OPEN_LEAN_RANKED.md`
   - Compact `<=20`-line receipt `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_open_lean_hunter_receipt.txt` listing `STATUS=DONE`, total `*(Lean)` open count, rejected count, and the `TOP_6` with 1-line closure angle + recommended solver CLI.

## Hygiene
- `PYTHONDONTWRITEBYTECODE=1`, no stray temp files outside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/erdos_portal/`.
- Ruthless honesty: never recommend a Lean-statement bug as a solve, and verify live forum status on every ranked target.
