# Brief: `p391-weakval-exact` — High-Precision & Exact Algebraic Verification of `EXP-P391-WEAKVAL-APP-A` (`arXiv:2602.12266v3`)

Load `$HOME/.gemini/config/plugins/aletheia-research/profiles/engineer.md` first (NEVER load from `publish/aletheia-corpus/`). Keep context `<250K`. Strict `H4`: ZERO Claude models/tools. CPU-only (`CUDA_VISIBLE_DEVICES=""`, `<=150 MiB` RAM).

## Mission
Independently verify (Law 2 steelman BEFORE falsifying!) the `~3.6%` Appendix A numerical offset spotted during excavation of **Portal 391** (`arXiv:2602.12266v3`, PRA 114 weak-value repulsion `-100x` + BMV no-go; read `$HOME/Projects/expedition/scratch/PORTAL_390_392_REPORT.md` `P391` slice + fetch/verify exact equations from `https://arxiv.org/html/2602.12266v3` if needed) inside **`$HOME/Projects/expedition/studies/p391_weakval_app_a/`**.

## Scientific Rigor (Zero Smuggling, Zero Overclaiming, `Law 4: N0`)
1. **Steelman First:** Reconstruct the exact analytical Hamiltonian, post-selected weak value, effective force/acceleration ratio (`~ -100x`), and Appendix A parameter set verbatim from `2602.12266v3` (checking EVERY possible rounding/convention/physical-constant source: `hbar`, `G`, `m`, `d`, `c`, small-angle approximation vs exact integral, 2-sig-fig intermediate rounding!).
2. **Dual Independent Oracles (`verify_p391_weakval.py`):**
   - **Oracle A (Exact Symbolic / Rational):** Exact `fractions.Fraction` / `decimal.Decimal` (50-digit precision) algebraic evaluation of the closed-form weak-value & Appendix A expressions (`0` SciPy/floating drift!).
   - **Oracle B (Independent Numerical Integration / Direct Density-Matrix Evolution):** Direct `numpy` / `scipy` (via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` if needed, or pure Python/numpy) numerical verification of the exact quantum state evolution, confirming whether the `-100.26` vs `-104` (`1.544e-5` vs `1.6e-5`) offset is (a) a genuine arithmetic error in Appendix A, (b) benign 2-sig-fig textbook rounding (`1.54e-5 -> 1.6e-5`? Wait: `1.544` rounds to `1.5`, NOT `1.6`!), or (c) an omitted higher-order term / parameter convention!
   - Also check the v3 **BMV no-go** bound with exact algebraic inequalities & `R5` negative controls (perturbed phase/post-selection angle breaking the weak-value amplification!).
3. **Gates:**
   - Pass `env -u` `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`, `stdout` strictly bit-identical, `r4=1/1`, zero live timing on `stdout`!).
   - Programmatic `REPORT.md <-> results.json` exact numeric parity check (`--check-report`).
   - Pass `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/studies/p391_weakval_app_a --scripts --safety-scan --include-host-hygiene` (`0` findings, `r4=1/1`).
4. **Receipt & Handoff:** Write `REPORT.md`, `results.json`, and receipt `$HOME/Projects/expedition/scratch/P391_WEAKVAL_RECEIPT.md`. Close your final turn with `post_message` (`<=8L`, `<=1500 B`, `[done]`, exact verdict + numbers + `SOP-23` erratum status + receipt SHA-256) AND `swarm_wait(since=5914)` in the same turn.
