You are finishing the Round-2 SOP-27 Why-Peel for Combo 3 (`pp_combo3_posdiff`, `Foundation-0/math0#307`) in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi278_jsp_and_pingpong/pp_combo3_posdiff/`.

CRITICAL TIME BUDGET: Do NOT run any new C++ or brute-force searches! You already created `verify_posdiff_why_peel.py` (8.9 KB) and proved exact `h(8)=7`, `h(9)=8`, `h(10)=8` (and verified `n <= 7`). Your ONLY job now is to:
1. Inspect `verify_posdiff_why_peel.py` (and any existing files/outputs in this directory and `SOP27_WHY_PEEL*.md` if present). Ensure `verify_posdiff_why_peel.py` uses ZERO bare `assert` statements and ZERO floating-point arithmetic (`int`/`fractions.Fraction` only; raise `RuntimeError` on check failures). Patch it ONLY if needed for R4 compliance.
2. Run 3-mode R4 parity on `verify_posdiff_why_peel.py`:
   - `python3 -I -B verify_posdiff_why_peel.py`
   - `python3 -I -O -B verify_posdiff_why_peel.py`
   - `python3 -I -B -W error verify_posdiff_why_peel.py`
   Confirm all 3 modes exit 0 with identical deterministic stdout and record exact runtime + SHA-256 of `verify_posdiff_why_peel.py`.
3. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi278_jsp_and_pingpong/pp_combo3_posdiff/SOP27_WHY_PEEL_POSDIFF_R2.md` with:
   - Exact theorem/computation table for `h(n)` (exact values `n=1..10`, highlighting new exact `h(8)=7, h(9)=8, h(10)=8`), witness configurations, lower/upper certificates, and whether `h(n) = n - 1` fails at `n = 10` (`h(10) = 8 < 9`!) or what exact structural mechanism forces the drop!
   - Full SOP-27 Recursive "Why?" Peel (Stage A->B bare operator, Future-Back Inversion, Layers L0->L4+ down to certified bedrock passing the T1-T4 false-bedrock sieve: distinguish prototype friction vs irreducible geometric/combinatorial obstruction; explain exact dimension threshold `d`, sign-pattern/oriented-matroid/Helly/Radon obstruction, why `h(10)=8` happens if verified!).
   - Concrete SOP-22 `U-1..U-5` unlocks (asymptotic scaling, `n=11..12` next strike, exact Lean formalization roadmap for `math0#307` follow-up, strict Law-5 cross-pillar audit with zero label smuggling).
   - Exact 3-mode R4 parity receipt + SHA-256.
4. Write a concise `<= 22`-line summary to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi278_jsp_and_pingpong/pp_combo3_posdiff/WHY_PEEL_POSDIFF_R2_SUMMARY.md` containing: exact verified values (`h(1)..h(10)`), SHA-256 of `verify_posdiff_why_peel.py`, 3-mode R4 parity status, headline Why-Peel bedrock, and top 2 unlocks.

STYLE RULES (STRICT):
- ZERO em dashes (U+2014) and ZERO en dashes (U+2013) anywhere in either markdown file! Use commas, colons, parentheses, or hyphens (`-`) only.
- ZERO internal ticket/SOP jargon in theorem statements, ZERO model/vendor names, ZERO `/home/` absolute paths inside `SOP27_WHY_PEEL_POSDIFF_R2.md`.
- Honest Law-4 tags (`N0`/`N1`/`N2`, `exact`/`sampled`).
