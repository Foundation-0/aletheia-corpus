# RECEIPT — W18-AP2 MCP direct-match check (LPI-221)

- Endpoint: `https://mcp.autoprize.org/mcp` (Open Problems Registry), JSON-RPC, read-only tools only.
- Read calls: 9 logical ops (initialize, tools/list, 6× search_problems, 1× recently_solved); 25 HTTP requests incl. session retries. Limit ≤25 respected; 120 req/min never approached.
- Queried: **25** HTTP read requests (9 distinct operations). External writes/submissions made: **0** (`report_attempt` never called).
- Holdings enumerated from local files: 153 math0 Lean-verified results (23 Erdős problem numbers + 112 OEIS) + 2 pure-Init Lean packages; claim-only/unmerged items tagged honestly.
- open_exact_matches: **0**. already_solved_in_registry overlaps: **0**. partial_matches: **0**.
- Top hits: none. Registry-open Collatz / Goldbach / BSD / Fermat–Catalan / Brocard have **no verified corpus artifact** — nothing warranted upon PI sign-off.
- Honesty corrections vs W18-AP1: Collatz/Goldbach/BSD are not verified holdings; Erdős #936/#977/#935 are unmerged claim issues.
- `unsolved_full.json` scan: 2,185 open specs = 2,180 kernel + 5 non-kernel; 302 crypto-ish specs all kernel C-verification; corpus overlap 0; genuine Lean-4 shortcuts: **0**.
- Full responses: `raw/mcp_search_results.json`; details: `REPORT_W18AP2_MCP_MATCHES.md`.
- Confirmation: **0 external writes/submissions made.**
