# Independent Blinded Verification Audit — 12 Zero-Axiom Difference Triangle Set `DTS(n, k)` Records & 8 Girth-5 Turán Records

You are an independent adversarial auditor verifying TWO untrusted submission packages before repository publication (`CUDA_VISIBLE_DEVICES=""`, `OMP_NUM_THREADS=2`). Do NOT modify any file inside either source directory! Copy them to `$HOME/.cache/aletheia-snaps/audit_dts12_girth8/` (`chmod -R u+w` on cleanup, delete completely before finishing!).

## Package A: 12 Difference Triangle Sets (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local23_combinatorial_designs_records/deliverable` & `difference-triangle-sets.zip`)
## Package B: 8 Girth->=5 Turán Graphs (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local20_extremal_c4_golomb_records/deliverable` & `girth-five-graphs.zip`)

## Mandatory 7-Point Adversarial Audit Checklist (For BOTH Package A AND Package B!)
1. **Archive & Checksum Integrity:** Verify `sha256sum -c SHA256SUMS` exits 0 in BOTH sandboxes (`30/30` for A, `19/19` for B) AND after extracting BOTH zip archives. Confirm ZERO `.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`, or build junk in either `deliverable/`.
2. **Independent Zero-Shared-Code Exact Verification:**
   - **Package A:** Write a fresh short Python verifier checking ALL 12 `DTS(n, k)` families (`k=6`: `n=6..11,13` scopes `143,169,194,219,245,271,320`; `k=7`: `n=9..11,13..14` scopes `316,350,389,460,497`): every ruler strictly increasing starting at 0, max mark `<= scope`, and ALL positive pairwise differences across ALL rulers in each family strictly distinct (total 121 rulers, 2,940 positive differences)!
   - **Package B:** Write a fresh short Python verifier checking ALL 8 primary girth-$\ge 5$ graphs (`n=137..144`, edges `715,724,733,742,750,759,767,776`) plus the 23 separated rows: simple undirected graphs with exact vertex/edge count and ZERO triangles ($C_3$) and ZERO 4-cycles ($C_4$)!
   - Also run each package's submission C++/Python oracles across `-I -B`, `-I -O -B`, `-I -B -W error` + tamper tests.
3. **Lean 4.37.1 Clean Rebuild & Fresh Kernel Check (`Init`-only):**
   - For BOTH A (`Triangles`) and B (`Girth`): confirm `lean-toolchain` is `v4.37.1`, ONLY `Init` imported (NO Mathlib, NO `sorry`, NO custom `axiom`), run `lake build --wfail` (`RC=0`), verify axiom reports (A: ALL 15 empty / zero axioms; B: standard axioms only), and run `lake env "$HOME/.local/bin/leanchecker" --fresh -v <Module>` (`RC=0`).
   - **CRITICAL RAM SAFETY RULE:** NEVER invoke bare `leanchecker`, `leanchecker --help`, or `leanchecker --version`! ONLY run `lake env "$HOME/.local/bin/leanchecker" --fresh -v <Module>` inside each sandbox's `lean/` directory!
4. **Honest Scope Check:** Confirm both READMEs honestly state baselines and keep global priority open (and B clearly separates the 8 genuine records from the 23 deletion rows).
5. **External Prose & Hygiene Gate:** Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" <README> --dupes --strict` (`0` failures, `0` warnings) on both. Scan all files in both `deliverable/` trees for `/home/`, `/Users/`, internal IDs (`LOCAL20`, `LOCAL23`, `LPI-`, `SOP-`, `Track S`, `EXP-Q`, `AUDIT-`, `CS-`), or secrets (`0` hits).
6. **Clean Teardown:** Remove `$HOME/.cache/aletheia-snaps/audit_dts12_girth8/` completely and confirm BOTH source `deliverable/` trees still pass `sha256sum -c SHA256SUMS` untouched.
7. **Verdict Receipt:** Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/AUDIT_FLASH_LOCAL20_LOCAL23_VERDICT.md` (`<= 40 lines`) with explicit `7/7 PASS` or `FAIL` tables for BOTH Package A and Package B, exact counts, both `SHA256SUMS` digests, and any defects found.
