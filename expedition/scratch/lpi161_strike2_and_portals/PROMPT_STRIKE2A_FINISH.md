Finish Strike 2A (`math_resurrections`) from the already-written artifacts in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi161_strike2_and_portals/math_resurrections/`:
- `REPORT_STRIKE2A_MATH.md` (already 10KB!)
- `verify_fb02_tropical_farkas_z5.py`
- `verify_fb13_erdos311_variational.py`
- `verify_fb15_alkashi_sturm_radix60.py`
- `Strike311.lean`, `StrikeLocal.lean`, `replay_lean.sh`

DO NOT rewrite the math from scratch unless a script has a bug or bare `assert`.
Steps (complete in <= 120s):
1. Check all 3 Python scripts for zero bare `assert`s.
2. Run all 3 Python scripts under full 3x R4 parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) and record exit codes (`0/0/0`) and SHA-256 hashes.
3. Check `replay_lean.sh` / Lean files (`Strike311.lean`, `StrikeLocal.lean`) — verify whether they compile with 0 `sorry`/`axiom` (if Lean takes >45s, check `worker.log` tail for Astra's already-run Lean verification receipt and note exact status).
4. Read `REPORT_STRIKE2A_MATH.md` completely and check if any section was truncated at the end; if truncated, cleanly complete the closing verdict table using the exact outputs from Steps 2–3.
5. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi161_strike2_and_portals/math_resurrections/SUMMARY_STRIKE2A_MATH.md` (**STRICTLY <= 30 lines**):
   - Verdicts for `FB-02` (Tropical Farkas in `Z_5` + exact `v_5(280182 ± i)` split), `FB-13` (Erdos #311 variational stationarity), and `FB-15` (al-Kashi `sin 1°` exact cyclotomic + Sturm isolation to 40 sexagesimal places, including the 10th digit `18` vs `17` historical note).
   - Verbatim exact equations/numbers, 3x R4 parity results, Lean status, SHA-256s, and PR readiness for `Foundation-0/{math0,bayt-al-hikma}`.
6. Write a 5-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi161_strike2_and_portals/math_resurrections/receipt.txt`.
