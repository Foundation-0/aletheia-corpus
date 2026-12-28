# Blinded Independent Audit — Exact CSS QLDPC Study (`qldpc_break150`)

You are an independent, adversarial mathematical & code verifier performing a blinded 8-gate audit.
**CRITICAL EXECUTION RULES:**
- NEVER call `self.wait`; run synchronous bash commands only.
- **STRICT TIME-BUDGET DISCIPLINE (`<= 8 min` total, `<= 30s` per command):** Never run slow multi-minute Python loops or `timeout 280` differential fuzzers! Use Python big-int bitset XOR for GF(2) Gaussian elimination (`820x820` takes `< 0.1s` in bitset Python!) and cap any synthetic differential test of `exclude.cpp` at `<= 15s` (`timeout 15`). Clean up any temporary `audit_work/` directory (including any leftover `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/qldpc_break150/audit_work/`) before writing the final report, and write `BLINDED_AUDIT_PLAY2_QLDPC.md` BEFORE minute 10!

## Target Directory
- Primary report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/qldpc_break150/ASTRA_PLAY2_QLDPC_REPORT.md`
- Deliverable package: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/qldpc_break150/deliverable/`

## Mandatory 8 Gates (Execute All Independently, Zero Shared Code Where Feasible)
1. **SHA256SUMS, Tree & Cleanliness:**
   - Verify `sha256sum -c SHA256SUMS` inside `deliverable/`.
   - Verify zero `__pycache__`, zero `.pyc`, zero bare `assert`s in deliverable Python files, zero secret/home-path leaks (`unix_home_path`), zero weight files.
   - Verify `reproduce.sh` / R4 Python parity (`-I -B`, `-I -O -B`, `-I -B -W error`) on tests.
2. **Independent Exact Verification of `Period 127` (`[[1270, 254]]`) Witness & Parity-Check Matrices:**
   - Independently load the `P=127` `H_X`, `H_Z` matrices and verify exact byte-for-byte match against `Foundation-0/math0` PR #425 (or local copy) if present, exact dimensions `508 x 1270` / `635 x 1270` (or actual row count), `w_X = w_Z = 8`, `H_X H_Z^T = 0 (mod 2)`, `rank_F2(H_X) = rank_F2(H_Z) = 508`, `k = 254`.
   - Independently verify the claimed weight-32 logical witness: `wt(w) == 32`, `H_X w = 0 (mod 2)` (or `H_Z w = 0`), and `rank_F2([H_Z; w]) == 509` (strictly non-trivial logical!).
3. **Adversarial Audit of the `P=127` `d >= 25` Branch-and-Bound Solver (`<= 24` Exclusion):**
   - Read the exact C/C++/Python branch-and-bound solver source code in `deliverable/src/` line by line!
   - Check EVERY pruning rule, lower bound, partition completeness across the 30 partitions, symmetry reduction (including the X <-> Z reflection isomorphism!), integer overflow risk, and bitmask indexing.
   - Run an independent small-case differential check (e.g., on a small synthetic or sub-problem CSS code with known `d_min`, or confirm the solver finds the known weight-32 witness / does not miss planted weight-24 words if a synthetic test is run!).
   - State clearly whether the `d >= 25` exclusion is **SOUND**, **CONDITIONAL (re-run needed)**, or **BUGGED** (with exact file:line evidence).
4. **Independent Exact Verification of Both `1,344,800`-Qubit Product Codes (`w=8` `kd^2/n = 225`, `w=6` `kd^2/n = 313600/1681`):**
   - Independently reconstruct the `820 x 820` base classical parity-check matrix `H` from the 20 cyclic layers of 41 bits with shifts `13^i mod 41` (DO NOT blindly trust the deliverable script!).
   - Compute `rank_F2(H)`, `dim ker(H)`, `dim ker(H^T)`, row weights, column weights, AND verify whether `H^T` is truly permutation-isomorphic to `H` (critical: `d_HGP = min(d(ker H), d(ker H^T))` — if `d(ker H^T)` wasn't certified or isn't equal to `d(ker H)`, flag it!).
   - Verify the exact hypergraph product formulas for `n`, `k`, `w_X`, `w_Z`, `d_X`, `d_Z`, and `kd^2/n`.
   - Independently check the explicit minimum weight-300 (`w=8`) and weight-280 (`w=6`) quantum witnesses: zero syndrome, non-trivial (odd overlap with dual witness!), exact weights.
   - Audit the exhaustive classical distance proof (`1,597,882,383` and `222,436,611` seed orbits, `ker(H)` weight enumeration / circular gap reduction) for any missing orbit case or off-by-one bug!
5. **External Context & Rule Check (Unitary Foundation QLDPC Challenge & Scope Honesty):**
   - Check local repo/notes (e.g., `scratch/` or `Foundation-0/math0`) for the exact rules of `unitaryfoundation/qldpc-challenge` (specifically whether there is a physical qubit cap `n`, check-weight definition, and current leaderboard).
   - Verify whether the report is 100% honest about the `n = 1,344,800` scale vs finite-`n` benchmarks (`[[1600, 404, 24]]`, `[[1512, 382, 24]]`, `[[1270, 254]]`) and about the `O(N^2)` growth of `kd^2/n = (K D / N)^2` in hypergraph products.
6. **Prose / Hygiene Gate (`apros`):**
   - Verify `README.md`, `RESULTS.md`, and `ASTRA_PLAY2_QLDPC_REPORT.md` against `verify_apros_gate.py --dupes --strict` if available, plus zero internal IDs (`Track S*`, `EXP-Q*`, `SOP-*`, `LPI-*`, `CS-*`, etc.) in `deliverable/`.
7. **Minimal Counterexample / Gap Check:**
   - Document any weakness, unproven assumption, or missing check (e.g. if `d(ker H^T)` or branch-and-bound replay wasn't independently checked).
8. **Final Verdict & Compact Report:**
   - Write your complete audit report to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/play2_open_frontier/qldpc_break150/BLINDED_AUDIT_PLAY2_QLDPC.md`
   - Put a clean `## Verdict` header at the very top (`VERDICT: PASS`, `VERDICT: PASS_WITH_CAVEATS`, or `VERDICT: FAIL`) with a concise summary table of all 8 gates, exact SHA-256 digests, and any required fixes before shipping to `Foundation-0/math0` or `unitaryfoundation/qldpc-challenge`.
