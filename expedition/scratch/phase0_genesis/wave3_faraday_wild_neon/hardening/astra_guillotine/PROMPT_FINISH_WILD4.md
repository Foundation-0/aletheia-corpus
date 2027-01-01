# Fast Finisher: `ASTRA_GUILLOTINE_WILD4.md`
Your previous run ALREADY verified all 45,927 ternary flow tests, 2,000 fully irrational trials, $T=K+1$ through $K=1024$, and the signed complete-complex torsion theorems!
Time budget is ~2.5 minutes — DO NOT re-run heavy exhaustive scans!
1. Ensure `verify_wild4_guillotine.py` (or existing script in cwd) has `0` floats and `0` bare asserts, runs cleanly in `<15s`, and passes R4 3-mode parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) with byte-identical stdout and `RC=0`.
2. Write `ASTRA_GUILLOTINE_WILD4.md` (`<=70L`) with per-claim verdicts (`SURVIVED_SHIP_MATH0` / `SURVIVED_REFINED` / `FALSIFIED_COUNTEREXAMPLE`) for Theorems 1–4 ($H_1^\sigma(K_n,\sigma)$ torsion-freeness, exact $n_{\min}=8$ twisted $T^2$ on $K_{2,2,2,2}$, $H_2^\sigma(K_{17},\sigma_H)=\mathbb{Z}/2\mathbb{Z}$ + Star-0 reduction, all-real $d=2$ signed tropical flows + $T=K+1$), novelty (`N0`/`N1`/`N2`), R4 3-mode parity receipt, and `sha256sum`.
