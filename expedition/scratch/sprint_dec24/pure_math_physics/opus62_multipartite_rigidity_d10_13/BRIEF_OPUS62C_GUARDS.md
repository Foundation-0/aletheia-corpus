# Surgical Guard & Proof Polish (`VIBE-OPUS62C-GUARDS`) — Complete Multipartite Rigidity $2 \le d \le 16$

Work in: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/opus62_multipartite_rigidity_d10_13`

The blinded independent re-audit (`REAUDIT_OPUS62B_VERDICT.md`, read it completely first!) confirmed **100% of the classification through $d=16$** (`1,110/1,110` rigid bases, `1,015/1,015` exception deficits, `170/170` ranks, `14,907/14,907` checks, `151/151` mut, all 7 original blockers PASS) and identified **4 compact remaining blockers (`B1`–`B4`) and 5 targeted polish items (`W3`/`W5`)**.

Apply ALL fixes cleanly without breaking any existing exact theorem or mathematical result (remember: filenames in this repo use `opus62` prefixes locally, e.g., `verify_opus62.py`, `mutate_opus62.py`, `run_r4.py`, `MANUSCRIPT.md`, `OPUS62_RIGIDITY_D10_13_REPORT.md` — inspect `ls` first!).

## Required Fixes (Zero Exceptions)

1. **`B1` — Strict Fail-Closed Input & Metadata Validation (`verify_opus62.py`):**
   - Validate exact record arity (every base/exception/certificate record has exact expected length/keys; reject any extra 4th certificate field such as `["merge", [-1, 0]]`!).
   - Validate genuine Python `int` types (`type(x) is int`, NOT `isinstance(x, int)` which accepts `bool`, and reject `float`/`str`/`None`!) on all counts, dimensions, surplus/deficit pairs, violator counts, and certificate indices before normalization.
   - Validate dataset metadata (`sealed_dmax`, counts, required top-level keys) strictly against expected sealed constants.

2. **`B2` — Mandatory Coverage & Pinned Identifiers (`verify_opus62.py`):**
   - In S7 (four-part wedge spans), independently assert the exact expected set/tuple of wedge graph identifiers (including $K_{17,8,6,5}$, $K_{10,6,4}$, etc.), strict uniqueness (no duplicate entries!), and minimum/exact assignment counts per graph.
   - In S5 (rank verification), never silently skip rank comparisons if rational or first-prime rank returns `None` or is omitted — require non-`None` exact rank computations whenever full-rank mode is active, and verify expected non-zero computation counts!

3. **`B3` — Fail-Closed CLI Parsing (`verify_opus62.py`):**
   - Reject unknown CLI flags, unknown `--only` section names (e.g. `--only S4x` MUST fail with non-zero exit code!), invalid `--dmax` ranges, and any run with `0` executed checks (`checks == 0` MUST NEVER return PASS!).

4. **`B4` — Unconditional Proof of Proposition 6(a) (`MANUSCRIPT.md`):**
   - Repair the proof of Proposition 6(a) so it does NOT assume every exception violates STAR or TRI in unrestricted dimensions:
     - Adding a part of size 2 while increasing $d$ by 2 preserves $m = n - d - 1$ (check exact parameter change carefully in `MANUSCRIPT.md`!).
     - Every existing Gale dependency / infinitesimal flex extends by zero on the two newly added vertices (verify the exact Gale-matrix / rigidity-matrix zero-extension statement so the dependency dimension cannot decrease and flexibility persists unconditionally!).
     - Combine with the existing Maxwell and pair-bound arguments to finish Proposition 6(a) cleanly without relying on the unresolved sufficiency conjecture.

5. **`W3` & `W5` — Exact Diagnostic & Documentation Polish:**
   - **Non-tautological S5c / S8:** Ensure S5c does NOT assign expected rank directly before comparing it (compute or explicitly gate criteria-only vs rank mode cleanly without misleading output claiming second-configuration rank verification when criteria-only ran!), and ensure S8 does NOT silently auto-pass 67 family-membership checks outside the sealed range.
   - **Exact nonzero truncation correction count:** Fix the counting predicate in `verify_opus62.py` (around S10) so it does NOT count the center itself when counting nonzero truncation corrections — confirm the exact count is **`50,447`** qualifying center representatives (out of `156,825`) and update `MANUSCRIPT.md`, `OPUS62_RIGIDITY_D10_13_REPORT.md`, and `verify_opus62.out.txt` consistently!
   - **Pin standalone whole-split lists across ALL $d \le 16$** (not only $d=10$), matching `MANUSCRIPT.md` honestly!
   - **Small-dimension diagnostic (`--only S10 --dmax 2`):** Do not demand dimension 3 coverage when `--dmax 2` is explicitly passed; ensure `--only S10 --dmax 2` runs cleanly and verifies the genuine dimension-2 correction cases (`4,174`).
   - **AST arithmetic hygiene (`S0`):** Flag raw `BinOp(Div)` on non-`Fraction` / integer literals (such as `26 / 2`) while explicitly allowing exact `Fraction(...) / Fraction(...)` divisions only.

6. **Expanded Regression Mutation Suite (`mutate_opus62.py`) + Full Regeneration + `3x R4` + `SHA256SUMS.txt`:**
   - Add deterministic regression mutants covering EVERY single new guard in `B1`–`B3` and `W3`/`W5`:
     - extra 4th certificate field with negative indices;
     - boolean `[False, True]` surplus/deficit;
     - float violator count;
     - altered `sealed_dmax`;
     - deleted $K_{17,8,6,5}$ wedge case;
     - duplicate four-part wedge case replacing $K_{17,8,6,5}$;
     - omitted/`None` rational rank computation;
     - unknown `--only S4x` section;
     - substituted $d=14$ whole-split list entry;
     - raw `26 / 2` integer true-division injection in S0 AST check.
   - Re-run producer (if needed for exact counts), `verify_opus62.py`, `mutate_opus62.py` (**100% kill rate, 0 survivors**), `python3 -I -B run_r4.py` (generating fresh `R4_PARITY.json` & `verify_opus62.out.txt` across `-I -B`, `-I -O -B`, `-I -B -W error` with byte-identical stdout and `0` stderr!), and regenerate `SHA256SUMS.txt` verifying `sha256sum -c SHA256SUMS.txt` RC=0!
   - Write a compact receipt `OPUS62C_GUARDS_RECEIPT.md` summarizing every fix (`B1`–`B4`, `W3`, `W5`), exact check count, exact `50,447` correction count, exact mutation count (`0` survivors), `3x R4` SHA-256, and `SHA256SUMS.txt` RC=0.
