# Fast Finisher: `ASTRA_GUILLOTINE_JACOBI_SNF.md`
Your previous run ALREADY verified the Jacobi-SNF duality, $p=3$ weighing tower, and order-13 $\mathbb{F}_{27}$ trace-orbit construction + Pfaffian comparison!
Time budget is ~2 minutes — DO NOT start fresh heavy searches!
1. Ensure `verify_jacobi_snf_guillotine.py` (or existing script in cwd) has `0` floats and `0` bare asserts, runs cleanly in `<10s`, and passes R4 3-mode parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) with byte-identical stdout and `RC=0`.
2. Write `ASTRA_GUILLOTINE_JACOBI_SNF.md` (`<=65L`) with per-claim verdicts (`SURVIVED_SHIP_MATH0` / `SURVIVED_REFINED` / `FALSIFIED_COUNTEREXAMPLE`) for Theorems 1–3, novelty (`N0`/`N1`/`N2`), R4 3-mode parity receipt, and `sha256sum`.
