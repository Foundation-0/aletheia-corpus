# Focused Blinded Micro-Delta Verification: `spin3_chirality_homology` (4 Final Items)

You are performing a fast, focused blinded micro-delta verification on the read-only mathematical bundle in the current working directory. A prior delta audit already verified all 15 theorems, all exact arithmetic proofs, `U - 3P` vs `U - 4P`, and the general Theorem 13 disc proof (`P0:0 | P1:1 | P2:3`), leaving exactly 4 surgical items.

## Your Exact 4-Item Verification Checklist
Copy the read-only bundle to a temporary working directory under `/tmp` (never try to write into the read-only snapshot directory; delete your `/tmp` copy before exiting) and check strictly:
1. **Integrity & Replay:**
   - `sha256sum -c SHA256SUMS.txt` (all 7 sealed files OK).
   - Run `PYTHONDONTWRITEBYTECODE=1 python3 -I -B run_r4.py --check --jobs 2` on the copy -> verify exit 0, 3-mode parity, zero survivors/misattributed/exception-only, `PYCACHE=0`.
2. **Former P1 (Prose Binding on `MANUSCRIPT.md:13-29` overview rows & `STUDY_REPORT.md` quartic correction):**
   - Test a real edit changing a numeral inside the `MANUSCRIPT.md` overview table (`l <= 4` or another overview row) AND a real edit changing the standalone quartic correction numeral in `STUDY_REPORT.md`: verify BOTH are caught by `--check` AND refused on a fresh `--write` (leaving seals untouched!).
3. **Former P2 #2 (Theorem 7 `"odd"` precision):**
   - Confirm `"odd"` is accurately stated in Theorem 7's overview row and template, matching the exact verified parity sum.
4. **Former P2 #3 (`run_r4.py` pre-commit `R4_FAILURE.json` usability & top-level filesystem error guards) & Former P2 #4 (Theorem 8 `"generically"` / multiplicity convention):**
   - Inspect `run_r4.py` directly to confirm `R4_FAILURE.json` writability check + top-level missing-input / staging / commit filesystem error handling.
   - Confirm Theorem 8 states `"generically"` and documents the multiplicity convention accurately (including degenerate counts).
5. **Cleanliness Spot Check:**
   - Confirm zero personal paths, zero internal tracking tokens, zero model/vendor strings, and zero unexpected files in the 7 sealed files.

## Output
Write your concise verdict (`<= 45 lines`) to `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/opus73c_micro_verdict.md` starting on line 1 with:
`VERDICT: PASS | P0:0 | P1:0 | P2:0` (or `PASS_WITH_FIXES` / `FAIL` with exact counts if any of the 4 items genuinely remains open).
Include a compact 5-row verification table (Integrity, P1 Prose Binding, P2#2 Odd, P2#3 FS Guard, P2#4 Thm 8 Genericity) and the exact SHA-256 of `SHA256SUMS.txt`.
