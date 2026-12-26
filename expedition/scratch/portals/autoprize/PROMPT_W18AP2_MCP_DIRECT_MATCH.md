# W18-AP2 — Fast Read-Only Direct-Match Check Against `mcp.autoprize.org/mcp` (`LPI-221`)

## Objective
`W18-AP1` discovered 3 tracks on `autoprize.org`:
1. `$1,000` FP32 GEMM vs OpenBLAS (`20,942` entries — no direct match from our corpus).
2. `2,185` open Lean 4.36.0 `Init/Std` specs (`2,180` Linux Kernel Verification + 5 non-kernel: Raft, PBFT, red-black delete, k-limb Montgomery REDC, TLS 1.3 — `0` direct matches in our corpus).
3. **`https://mcp.autoprize.org/mcp`** — Open Problems Registry (`~3,000` problems: Erdős, DeepMind `formal-conjectures`, Millennium/Hilbert, OEIS, MathOverflow), which `W18-AP1` did NOT query yet!

Your job is a **fast, strictly READ-ONLY** (`<= 90s`) direct-match query of `https://mcp.autoprize.org/mcp` (ONLY read tools: `initialize`, `tools/list`, `search_problems`, `check_problem`, `get_problem`, `recently_solved` — **NEVER call `report_attempt` or any write/submission endpoint!**).

## What to Check
1. Enumerate our **already-verified, Lean-4-checked / exact-proved holdings** from `Foundation-0/math0` and `cartography/PI_IDEAS_LEDGER.md` (specifically our verified Erdős solves, `formal-conjectures` / `atlas-lean` solves, Fermat–Catalan / Brocard–Ramanujan / BSD / Schur-complement / Strassen / Collatz / Goldbach / etc. — check actual local files/PRs in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/repos/math0` or `cartography/UPSTREAM_PR_QUEUE.md` & `cartography/PI_IDEAS_LEDGER.md` so every item is 100% verified, zero hallucination!).
2. Query `https://mcp.autoprize.org/mcp` via HTTP JSON-RPC (`search_problems` / `check_problem` / `get_problem`) for those exact verified problems (staying well under the 120 req/min limit — batch <= 25 read calls total!).
3. Also scan `raw/unsolved_full.json` (already downloaded in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/autoprize/raw/unsolved_full.json`) for ANY mathematical / algebraic / crypto / bit-vector / inequality Lean 4.36.0 spec among the `2,185` open specs where our exact-arithmetic or Lean-4 automation gives a genuine shortcut (e.g., X25519 / Montgomery / modular / bitwise invariants — tag honestly!).

## Outputs
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/autoprize/REPORT_W18AP2_MCP_MATCHES.md` — table of every queried problem: Problem ID/Name, Registry Status (`open` / `solved` / `not_found`), Our Verified Proof Artifact (repo/file/PR/commit/Lean verification status), Match Quality (`EXACT_SOLVE` / `PARTIAL_ADVANTAGE` / `ALREADY_SOLVED_IN_REGISTRY` / `NO_MATCH`), and whether reporting it is warranted upon PI sign-off.
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/autoprize/RECEIPT_W18AP2_MCP_MATCHES.md` — strictly **`<= 18 lines`** with counts (`queried`, `open_exact_matches`, `already_solved`, `partial_matches`), top actionable hits (if any), and explicit confirmation `0 external writes/submissions made`.
