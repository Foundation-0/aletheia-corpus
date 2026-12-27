# Independent Blinded Audit — Two Third-Party Upstream PR Bundles (meridian + fulcrum)

You are performing a strict, independent, read-only audit of TWO staged upstream pull request bundles located in `r1/meridian/` and `r1/fulcrum/`.

## Audit Scope
Inspect ALL files in `r1/meridian/` and `r1/fulcrum/`:
- All `.patch` files (`01-*.patch`, etc.)
- `PR_DRAFT.md` in each bundle
- `pytest_results.json`, `LICENSE`, `BASE_COMMIT`, and `README.md`

## Required Checks (Adversarial & Exact)
1. **`meridian/` PR Bundle:**
   - Verify EVERY patch (`01-benchmark-distances.patch`, `02-atlas-coverage.patch`, `03-novelty.patch`, `04-append-cap.patch`, `05-landmark-route.patch`) is mathematically sound, minimal, backward-compatible, and free of regressions, bare `assert`s in production code (pytest assertions in test files are fine!), or hidden bugs.
   - Verify EVERY claim and test count in `meridian/PR_DRAFT.md` matches `meridian/pytest_results.json` and the actual patch diffs verbatim!
2. **`fulcrum/` PR Bundle:**
   - Verify `01-mean-evidence.patch` retains default behavior cleanly, implements the opt-in reciprocal/safe bound mathematically soundly, and introduces zero regressions.
   - Verify EVERY claim, formula, and test count in `fulcrum/PR_DRAFT.md` matches `fulcrum/pytest_results.json` and the actual patch diff verbatim!
3. **Upstream Hygiene & Style Gate (BOTH `PR_DRAFT.md` files + patches):**
   - ZERO local host paths (`[REDACTED_SECRET:unix_home_path]`, `[REDACTED_SECRET:macos_users_path]`, `/tmp/...`)
   - ZERO internal research/tracking IDs (`Track S*`, `EXP-*`, `KG-*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `R4`, `Wave-*`, `Round-*`)
   - ZERO secrets, API keys, or emails
   - ZERO em-dashes (`—`, U+2014), clean concise honest tone, subtle disclosure footer (`> Automated posting by agentic team with human oversight.`) present once at the end of each `PR_DRAFT.md`
   - Honest scope (explicitly notes CPU-only pytest validation where no CUDA tests were run).

## Output Format
Return a concise structured verdict directly in your final response (do NOT write files — read-only mode):
- **MERIDIAN VERDICT:** `PASS` or `FAIL`
- **FULCRUM VERDICT:** `PASS` or `FAIL`
- **BLOCKING DEFECTS (P0/P1):** numbered list with exact file:line (or `NONE`)
- **NON-BLOCKING NOTES (P2):** brief list (or `NONE`)
- **EXACT CHECK TABLE:** pass/fail per check (1-3).
