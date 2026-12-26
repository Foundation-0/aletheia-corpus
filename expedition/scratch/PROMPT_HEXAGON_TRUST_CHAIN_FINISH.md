# Task: 60-Second Harvest of `TRUST_CHAIN_AUDIT.md` (`vibe/mistral-5-0-nano`)

A prior pass already ran `audit_opaque.py`, `audit_keys.py`, `audit_links.py`, and `audit_opaque_kind.py` inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_hexagon_lean_verify/`, and ALL their tool outputs are ALREADY stored in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/w2_hexagon_trust_chain_nano.log` (276 KB)!

## Do NOT Re-Parse the 678 MB `solve.ndjson` From Scratch Unless Needed!
1. Write a tiny 10-line Python script to read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/w2_hexagon_trust_chain_nano.log` and extract EVERY tool stdout/output from `audit_opaque.py`, `audit_keys.py`, `audit_links.py`, and `audit_opaque_kind.py` (takes <1 second!).
2. If anything is missing (e.g., the final output of `audit_opaque_kind.py` or `checks/Expected.lean`), run ONLY that single quick lookup (using `rg` on raw text if querying `.ndjson`!).
3. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_hexagon_lean_verify/TRUST_CHAIN_AUDIT.md` (**STRICTLY `<=30` lines**):
   - Exact breakdown of ALL 57 `opaque` declarations (`N` standard Lean/Init/Std/Mathlib vs `M` project-local; list any project-local `opaque` verbatim!).
   - Exact exported type verification of `Links.search`, `Links.single`, and `Expected.*` in `statement.ndjson` vs `checks/Expected.lean` + exact constant `c` proved!
   - Final airtight forensic verdict (`AIRTIGHT_EXPORT_TRUST_CHAIN` vs `STATEMENT_OR_OPAQUE_ANOMALY`).
