# Fast Finisher: `ASTRA_GUILLOTINE_COFACTOR_W3.md`
Your previous run ALREADY completed the independent `d=3..6` gap census (`0, 4, 20, 65` gaps; unique non-cone $k\ge 3$ gap $K_{7,6,2}$ through 15 vertices)!
Time budget is ~2.5 minutes — DO NOT re-run heavy exhaustive scans!
1. Ensure `verify_cofactor_guillotine.py` (or existing script in cwd) has `0` floats and `0` bare asserts, runs cleanly in `<10s`, and passes R4 3-mode parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) with byte-identical stdout and `RC=0`.
2. Also briefly check the algebraic proof in `../closure/NEON_COFACTOR_ALL_D_CLOSURE.md` (MacMahon box + unimodular Laplace slices closing the middle strip for ALL $(a,b,d)$) if quick (<30s).
3. Write `ASTRA_GUILLOTINE_COFACTOR_W3.md` (`<=70L`) with per-claim verdicts (`SURVIVED_SHIP_MATH0` / `SURVIVED_REFINED` / `FALSIFIED_COUNTEREXAMPLE`), novelty (`N0`/`N1`/`N2`), exact counts (`0, 4, 20, 65`; $K_{7,6,2}$; $K_{13,8,8,2}$), R4 3-mode parity receipt, and `sha256sum`.
