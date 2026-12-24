# Task: 60-Second `rg`-Fast Trust-Chain Audit of `ec-dlog-lean-v1` Export (`vibe/mistral-5-0-flash`)

**DO NOT run `json.loads` line-by-line over all 678 MB of `solve.ndjson`!** Previous Nano runs timed out doing that. Use `rg` (ripgrep — <1 second on 678 MB!) or read the ALREADY-COMPUTED tool outputs from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/w2_hexagon_trust_chain_finish2.log` and `w2_hexagon_trust_chain_nano.log`!

## Exact 3 Fast Checks (<60 seconds total!)
1. Locate all 57 `opaque` declarations in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_hexagon_lean_verify/proof_archive/` (`solve.ndjson` / `statement.ndjson`) using `rg -n '"opaque"'` (takes <1 second!). Classify every single one: how many are standard `Init`/`Std`/`Lean`/`Mathlib` vs ANY in `ECSolve`/`DLog`/`Expected`/`Links`/project namespaces!
2. Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_hexagon_ecdlp_audit/ec_dlog_lean/checks/Expected.lean` and `checks/Links.lean`, AND pull the EXACT exported entries for `Links.search`, `Links.single`, `Expected.SearchAt`, `Expected.AllFieldsAt`, `Expected.rate`, `Expected.halts`, `Expected.correct` from `statement.ndjson` / `solve.ndjson` using `rg` (or targeted byte-seek!). Verify:
   - Do the exported theorem types in `statement.ndjson` match `checks/Expected.lean` + `ECSolve/Specification.lean` with ZERO hidden vacuity or `opaque` specification trick?
   - What exact constant `c` is proved in `Links.search` / `elliptic_discrete_logarithm` (`∃ c, ...` or explicit constant)?
3. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_hexagon_lean_verify/TRUST_CHAIN_AUDIT.md` (**STRICTLY `<=30` lines**):
   - Breakdown of all 57 `opaque` declarations (`N` standard Lean/Mathlib vs `M` project-local, listing any project-local ones verbatim).
   - Exact exported type verification of `Links.search`, `Links.single`, `Expected.*` vs `checks/Expected.lean` + constant `c`.
   - Final forensic verdict: `AIRTIGHT_EXPORT_TRUST_CHAIN` vs `STATEMENT_OR_OPAQUE_ANOMALY`.
