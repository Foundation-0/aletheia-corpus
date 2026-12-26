# W18-AP3 — T1 False-Bedrock Peel: Exact `check_problem` Audit of Our 23 Verified `math0` Erdős + Top OEIS Holdings vs `mcp.autoprize.org/mcp`

## Objective (`SOP-25` × `SOP-27`)
`W18-AP2` stopped at a **T1 query-budget false bedrock**: it found **`153` Lean-verified `math0` results** (including **`23` Erdős problem numbers**: `10, 142, 319, 367, 409, 723, 750, 775, 816, 834, 835, 1000, 1008, 1010, 1026, 1048, 1098, 1119, 1121, 1136, 1148, 1180, 1193` and **`112` OEIS conjectures**), yet **NEVER called `check_problem`** on ANY of those 23 Erdős numbers because it hit its 25-request cap on generic searches and session retries!

Your job (strictly **READ-ONLY**, **ZERO calls to `report_attempt` or any write endpoint**, staying well within `120 req/min`) is to:
1. Reuse ONE clean MCP session against `https://mcp.autoprize.org/mcp` (check `raw/mcp_search_results.json` from `W18-AP2` to see exact MCP JSON-RPC headers/session format & exact `check_problem` / `list_problems` parameter schema!).
2. Query `check_problem` (or `get_problem`) for ALL **23 verified `math0` Erdős problems** (`10, 142, 319, 367, 409, 723, 750, 775, 816, 834, 835, 1000, 1008, 1010, 1026, 1048, 1098, 1119, 1121, 1136, 1148, 1180, 1193`) — only ~25 HTTP requests total, well under 120 req/min!
3. Also check if `list_problems` supports filtering by `source=oeis` or `status=open` (1–3 calls!) to compare against our `112` Lean-verified `repos/math0/results/oeis-*` holdings locally in Python without hammering the API!
4. For EVERY hit where `mcp.autoprize.org/mcp` shows **`open`** (or `conflict` / partial), compare the EXACT formal statement in `mcp.autoprize.org` against our EXACT Lean theorem in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/repos/math0/results/...` (distinguish **FULL_STATEMENT_SOLVE** vs **SUB_PART / VARIANT_ONLY** — ZERO overclaiming per Law 4!).
5. Write a clean **`SOP27_WHY_PEEL_W18AP_AUTOPRIZE.md`** completing the mandatory **`T1–T4` false-bedrock sieve** (explaining the T1 query-budget artifact in `W18-AP2`, T2 representation check of full-conjecture vs formal-conjectures sub-variants, T3 dual question of whether AutoPrize's `mcp.autoprize.org` is a registry of open statements vs formal-conjectures declarations, and T4 verified bedrock verdict!).

## Strict Guardrails
- **ZERO** calls to `report_attempt` or any POST/write submission endpoint (`SOP-23` intact!).
- **NEVER** write to `/tmp`; save raw JSON to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/autoprize/raw/mcp_exact_check_w18ap3.json`.
- **ZERO** bare `assert`s.

## Output Files
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/autoprize/SOP27_WHY_PEEL_W18AP_AUTOPRIZE.md` — full exact-match table for all 23 verified Erdős + OEIS intersection + explicit `T1–T4` sieve!
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/autoprize/RECEIPT_W18AP3_EXACT_MATCH.md` — strictly **`<= 18 lines`** with exact counts (`erdos_checked=23`, `erdos_open_full_match`, `erdos_open_variant_match`, `erdos_already_solved`, `oeis_checked`, `oeis_open_matches`), top actionable hits (if any), and explicit confirmation `0 external writes/submissions made`.
