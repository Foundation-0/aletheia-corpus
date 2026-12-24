You are resuming `LPI-274C` (Frankl's Union-Closed Sets Conjecture) inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi274_open_frontier/frankl` (do NOT inspect parent directories or use web search).

## Critical Context Already on Disk (DO NOT REDO!)
1. Your own C++ engines and exact outputs are already saved in `work/`:
   - `work/fc.hpp`, `work/t1`, `work/t2`, `work/noempty`, `work/noempty8`
   - `work/n.txt`, `work/o634.txt`, `work/o6345.txt`, `work/o73.txt`, `work/o74.txt`, `work/n74.txt`, `work/n734.txt`
   - `work/ti61.txt`, `work/ti71.txt`, `work/ti72.txt` (empty-allowed `1/2`-tight families!)
   - `work/ne_3_1.txt` .. `work/ne_8_3.txt` (exact branch-and-bound optimal min-max-frequency for nonempty-only families with `min|S| >= 3`: `n=5: 11/16`, `n=6: 13/21`, `n=7: 19/33`, `n=8: <= 40/73`!)
2. **Fresh Dec-2026 Law-4 Prior-Art Audit** is saved in `PRIOR_ART_FRANKL_274C.md` (read it briefly!).
   - FC thresholds `FC(3,m) = floor(m/2)+1` and `FC(4,6..8) = 7, 10, 12` are `N0` (Morris 2006, Marić-Živković-Vučković 2012/2019, Pulaj 2021, Pulaj-Wood 2023/2025).
   - **GENUINE `N2` CANDIDATES:**
     (a) Complete exact classification of **empty-allowed `1/2`-tight union-closed families on `n = 7` and `n = 8` points** (especially with `min|S| >= 3` or general `min|S| >= 2`) via your `work/t2` engine!
     (b) Exact optimal min-max-frequency `f_min(n, k=3)` for nonempty-only union-closed families with `min|S| >= 3` on `n = 5, 6, 7, 8` (`11/16`, `13/21`, `19/33`, `40/73`? — check if `work/noempty8` proves exact optimality of `40/73` or beats it, AND identify the exact structural pattern behind the sequence `11/16, 13/21, 19/33, 40/73` — wait: notice `|F| = 16, 42, 99, 219`! Check if there is an exact general all-`n` closed-form construction!).

## Strict Time Budget (`600s` total — MUST WRITE ALL 3 DELIVERABLES!)
1. **Minutes 0-3 (Targeted C++ Finish):**
   - Inspect `PRIOR_ART_FRANKL_274C.md` and your existing `work/` results.
   - Finish any quick exact runs (`t2` for `n=7, 8` empty-allowed `1/2`-tight classification; check `ne_8_3` exact optimality if fast, <= 90s; identify the general all-`n` formula for the `11/16, 13/21, 19/33, 40/73` nonempty `min|S|>=3` minimizer family!).
2. **Minutes 3-7 (Standalone Zero-Import, Zero-`Classical.choice` Lean 4):**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi274_open_frontier/frankl/FranklUnionClosed.lean`:
     - ZERO `import` statements, ZERO `sorry`, ZERO `axiom` declarations, **ZERO `Classical.choice`** (`#print axioms` must be `[]` or `[propext]` only — target `100% []` literally zero-axiom!).
     - Compile cleanly with `~/.elan/bin/lean FranklUnionClosed.lean` (`rc=0`).
     - Prove:
       (a) General all-`n` size-1 theorem, size-2 theorem, and **general Poonen weighted-averaging sufficiency theorem**!
       (b) Exact zero-axiom Lean certification of minimal 3-set FC-families on `m = 5, 6, 7` (including the 7 minimal 3-set families in `work/n.txt` via explicit integer dual weights!) AND exact verification of your extremal `min|S|>=3` / `1/2`-tight structural witnesses & any general all-`n` upper-bound family for `f_min(n, k=3)`!
       (c) Add `#print axioms` guards on EVERY main theorem and confirm `[]` (or zero `Classical.choice`).
3. **Minutes 7-9 (3-Mode R4 Exact Python Verifier + Final Report — MUST EXIST BEFORE EXIT!):**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi274_open_frontier/frankl/probe_frankl_open.py` (exact `int`/`Fraction` only, ZERO floats, ZERO bare `assert`s, ZERO em/en dashes; verify 3-mode R4 parity under `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` with byte-identical stdout!).
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi274_open_frontier/frankl/REPORT_LPI274C_FRANKL.md` (`<= 90` lines, zero em/en dashes, brutally honest `Law 4` tag `N0`/`N1`/`N2` against `PRIOR_ART_FRANKL_274C.md`, exact Lean `#print axioms` receipt, and exact R4 parity receipt).
