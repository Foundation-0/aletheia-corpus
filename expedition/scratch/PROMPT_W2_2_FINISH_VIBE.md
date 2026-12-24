# Continuation W2-2 (Fast Harvest & Verification): OPH Physics Audit (`wave2_oph_physics_fable`)

Work inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_oph_physics_fable/`.
The prior frontier run already researched OPH + `Foundation-0/{gravity,continuum,fractals,physics0}` (`_gh/FourDesignIsotropy.lean`, `_gh/kahler_schur.lean`, `_gh/gravity_claims.md`, Mathlib Lie algebra files `ml_*.lean`) and wrote a 59 KB exact verification script at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_oph_physics_fable/verify_oph_physics.py` just before hitting its timeout!

## Focused Tasks (~5-8 min target)
1. Inspect & run `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_oph_physics_fable/verify_oph_physics.py` under `python3 -I -B`.
   - Fix any minor runtime error or bare `assert` if present (preserve all mathematical physics tests intact!).
   - Run full 3x R4 parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`, identical SHA-256 outputs, RC=0, zero `__pycache__`) and save output log to `verify_oph_physics.out`.
2. Harvest any unsaved analytical notes/text from the assistant text entries in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/w2_oph_fable.log` (parse via tiny `python3 -I -B` JSONL reader — do NOT dump the 1.7 MB log raw!) so every physics insight, file:line citation, Why-Peel layer, and Foundation-0 braid observation from the prior run is preserved.
3. Verify and write complete, rigorous verdicts on all four parts of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/PROMPT_W2_OPH_FABLE.md`:
   - **(1) Finite-screen Jacobson entropy+area stationarity (`#1078`) & 600-cell/$H_4$ vs icosahedral $B_6$ dispersion isotropy** (including cross-link with `_gh/FourDesignIsotropy.lean`!).
   - **(2) Seam-net nonabelian Čech 1-cocycle holonomy & $\mathbb{Z}_6$ global-form uniqueness (`S(U(3)×U(2))` vs competing global forms `{1, Z_2, Z_3, Z_6}`).**
   - **(3) Exact-operator braid with `Foundation-0/{gravity,continuum,fractals,physics0}` (`FourDesignIsotropy.lean`, `kahler_schur.lean`, `gravity_claims.md`) & feasibility of formalizing `"compact simple dim <= 12 = su(2), su(3), so(5)"` in Lean 4 (using `ml_*.lean` findings) for an upstream OPH PR.**
   - **(4) Crisp 3-layer `SOP-27` Why-Peel on the sharpest surprise/obstruction.**
4. Write:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_oph_physics_fable/REPORT.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave2_oph_physics_fable/FINDINGS.md` (**strictly <=35 lines**: verified verdicts on (1)-(4), verbatim equations/numbers, 3x R4 parity receipt, and concrete PR candidates for `Foundation-0` and upstream OPH).

Do NOT push to GitHub or open PRs. Keep Python clean (`python3 -I -B`, zero `__pycache__`).
