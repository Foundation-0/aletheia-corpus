# RECEIPT — W18-AP3 exact `check_problem` audit vs mcp.autoprize.org/mcp

- Endpoint: `https://mcp.autoprize.org/mcp` (Open Problems Registry), JSON-RPC, read-only tools only (`check_problem`, `list_problems`, `list_categories`).
- HTTP requests: **37** total (1 initialize + 23 `check_problem` Erdős + 2 A-number probes + 11 `list_problems`/`list_categories` OEIS pages); ~0.4 s spacing, far under 120 req/min.
- `erdos_checked=23` · registry: **open=7** (10, 142, 319, 367, 409, 723, 835), **solved=15**, **conflict=1** (1119: formal_conjectures=solved / erdosproblems_db=independent).
- `erdos_open_full_match=0` (no registry-open problem fully solved by our Lean artifacts — Law 4 zero overclaiming).
- `erdos_open_variant_match=4` (10 grechuk_example, 367 higher_full_parts, 723 prime_power_is_projplane_order, 835 johnsonGraph k=9 instance); plus 3 misformalization refutations on open problems (142, 319, 409).
- `erdos_already_solved=15` (+1 conflict whose fc source says solved).
- `oeis_checked=112` result dirs (110 unique A-numbers) vs registry OEIS (406 open / 230 solved, 399 unique A-numbers): overlap **0** — registry OEIS is a small upstream subset; `oeis_open_matches=0`.
- T1–T4 sieve completed: T1 W18-AP2 "no match" was a query-budget artifact (zero `check_problem` calls); T2 registry status = main statement, our proofs = fc variants (two layers, no contradiction); T3 AutoPrize is a multi-source registry (status_by_source), not an fc mirror; T4 bedrock now VERIFIED with exact data.
- Top actionable hits: none requiring action; erdos-1119 conflict → read `get_evidence` before any future work.
- Raw evidence: `raw/mcp_exact_check_w18ap3.json`; full report: `SOP27_WHY_PEEL_W18AP_AUTOPRIZE.md`.
- External writes/submissions made: **0** (`report_attempt` and all write endpoints never called).
