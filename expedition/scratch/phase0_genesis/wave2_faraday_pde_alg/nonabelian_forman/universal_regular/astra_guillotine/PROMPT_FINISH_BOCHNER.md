# Fast Finisher: `ASTRA_GUILLOTINE_UNIVERSAL_BOCHNER_FORMAN.md`

You already built `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/phase0_genesis/wave2_faraday_pde_alg/nonabelian_forman/universal_regular/astra_guillotine/verify_bochner_forman_guillotine.py` (22,174 B) and tested higher-dim $\Delta_k$ + degree-7 + period-3 examples!

**Time budget is ~3.5 minutes — DO NOT start fresh exhaustive searches!**
1. Add a clean `__main__` entrypoint to `verify_bochner_forman_guillotine.py` (if not already present) with `0` floats and `0` bare `assert`s, and run R4 3-mode parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) confirming byte-identical stdout, empty stderr, and `RC=0`.
2. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/phase0_genesis/wave2_faraday_pde_alg/nonabelian_forman/universal_regular/astra_guillotine/ASTRA_GUILLOTINE_UNIVERSAL_BOCHNER_FORMAN.md` (`<=75L`) with:
   - Explicit verdict (`SURVIVED_SHIP_MATH0` / `SURVIVED_REFINED` / `FALSIFIED_COUNTEREXAMPLE`) and novelty (`N0`/`N1`/`N2`) for each claim in `../NEON_UNIVERSAL_FORMAN_BOCHNER.md`:
     1. Theorem 1 ($F_1 \ge 0$ universal finite connected $d$-regular classification: $\beta_1(\mathbb{Q}) > 0 \iff C_\ell[K_t]$),
     2. Mod-3 universal regular law ($F_1 \ge -1, d \not\equiv 1 \pmod 3$),
     3. Non-VT $d=3t+1$ counterexample $C_{3k}[(K_t, K_{t+1}, K_{t+1})^k]$ & vertex-transitive 3-family classification,
     4. Higher-dim $\Delta_k$ margin $F_k(\sigma) = 2(k+1) - \sum t(\tau_i) + (k+2)q(\sigma)$ + 21-vertex flag $\mathbb{RP}^2$ ($F_2 \equiv 0, \beta_2(\mathbb{Q})=0, \beta_2(\mathbb{F}_2)=1$).
   - Exact verified counts, any counterexamples or refinements found, R4 3-mode parity receipt, and `sha256sum` of `verify_bochner_forman_guillotine.py`.
3. Exit immediately once written.
