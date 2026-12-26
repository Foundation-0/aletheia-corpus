You are excavating a brand-new high-signal mathematical portal (`https://erdosproblems.ai/problems`) announcing 7 newly resolved Erdős problems:
- Number theory: `#361`, `#535`
- Graph theory: `#1017`
- Polynomial interpolation: `#1132`
- Group theory: `#1160`, `#1162`, `#1163`
("Six are fully verified in Lean. Our computer-assisted proof of #1160 is partially formalized.")

Follow Laws 1, 4, 5 and SOP-10, SOP-12, SOP-18, SOP-19 strictly. NEVER leak any private repo data.

### Exact Tasks
1. **Deep Portal & Nested-Link Excavation (`SOP-18` & `SOP-10`):**
   - Fetch `https://erdosproblems.ai/problems` and inspect the linked pages, GitHub repositories, Lean files, preprints, and proof methods for ALL 7 problems (`#361, #535, #1017, #1132, #1160, #1162, #1163`). Use Python `urllib` / `curl` / `gh` to read full source pages and linked repos (no title-memory!).
   - Record who runs `erdosproblems.ai`, what public GitHub repo(s) host the Lean proofs (`isPrivate==false`, open PRs/branches per `SOP-9`/`SOP-10`), exact license(s), and exact Lean/Mathlib toolchain version(s).
   - Specifically inspect **`#1160`** (group theory, computer-assisted, *partially formalized in Lean*): identify the EXACT remaining unformalized gap / certificate / `sorry` / Python script in `#1160` so we know whether we can complete or tighten it!
   - Also inspect **`#1017`** (graph theory) for any overlap or cross-pollination with our Brouwer `gap_2(G) > 2 - sqrt(2)` non-split graph theorem, **`#1132`** (polynomial interpolation) for cross-pollination with our Delsarte/Chebyshev/spectral work, **`#361/#535`** (number theory) for exact-operator primitives (label-stripped!), and **`#1162/#1163`** (group theory) for finite-group / covering / Conway-99 bridges.
2. **Turn-0 Domain-Stripped Interposition (`SOP-19`):**
   - Strip labels (`Stage A -> Stage B`) for the core mathematical operators used across the 7 solves and run:
     `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title "erdosproblems.ai 7 resolved Erdos problems (#361,#535,#1017,#1132,#1160,#1162,#1163)" --text "<concise domain-stripped operator summary>" --json`
   - Record top non-trivial hits across our 7 pillars and apply Law 5 (exact operator transfer vs obstruction — zero vocabulary smuggling!).
3. **Unlock & Contribution Scan (`SOP-22` / `SOP-23`):**
   - Identify concrete immediate strikes:
     (a) Can we complete the remaining Lean formalization of **`#1160`** (or independently audit/verify all 7)?
     (b) Are there adjacent **open** Erdős problems on `erdosproblems.ai` / `erdosproblems.com` where the exact techniques of these 7 solves (or our own verified toolkit: exact integer `LDL^T`, zero-axiom Lean, Griesmer slicing, Delsarte LP, Kirchhoff/Schur) immediately bite?
4. **Disk-Backed Logging (`SOP-7` & `SOP-12`):**
   - Append a concise entry to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md` (read tail first, keep formatting consistent).
   - Append 1 JSONL entry to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/PI_INBOX.jsonl` (`LPI-276`, `erdosproblems.ai` 7 solves + `[REDACTED_SECRET:private_org_ref]` PR `#12` pointer — ZERO private text in public files, only generic repo-move pointer if needed, or keep `PI_INBOX.jsonl` strictly focused on the public `erdosproblems.ai` portal!).
   - Write the full structured excavation report to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi276_erdos_ai/ERDOS_AI_FULL_REPORT.md` AND a crisp `<=30`-line executive summary to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi276_erdos_ai/ERDOS_AI_SUMMARY.md` (zero em/en dashes!).
