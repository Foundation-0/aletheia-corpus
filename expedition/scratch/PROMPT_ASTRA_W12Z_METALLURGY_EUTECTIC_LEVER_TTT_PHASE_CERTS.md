# Exact Certificate & AVX-512F Verification Engine: `aska-physical/metallurgy-eutectic-lever-ttt-phase-certs`

Build, verify, and publish a brand-new, self-contained **public Apache-2.0** repository for practical metallurgy and alloy manufacturing engineering:
- GitHub repo: **`aska-physical/metallurgy-eutectic-lever-ttt-phase-certs`** (create publicly under `aska-physical` with `gh repo create aska-physical/metallurgy-eutectic-lever-ttt-phase-certs --public --description "Exact rational certificates and AVX-512F verification kernels for binary eutectic phase diagrams, Lever Rule mass conservation, Scheil microsegregation, and Hall-Petch grain strengthening"`).
- Local workspace: `[REDACTED_SECRET:unix_home_path]/Projects/metallurgy-eutectic-lever-ttt-phase-certs`

## Core Practical Materials & Metallurgy Certificate Domains (Exact `int`/`fractions.Fraction` Oracle — ZERO Floats in Proofs!)
1. **Exact Gibbs Phase Rule, Binary Eutectic Phase Diagrams & Lever Rule Mass Conservation:**
   - Exact constant-pressure Gibbs phase rule $F = C - P + 1$ proving invariant eutectic triple-phase equilibrium ($C = 2, P = 3 \implies F = 0$ degrees of freedom: exact temperature $T_E$ and exact eutectic composition $C_E$!).
   - Exact Lever Rule tie-line mass conservation $f_\alpha = (C_\beta - C_0)/(C_\beta - C_\alpha)$, $f_\beta = (C_0 - C_\alpha)/(C_\beta - C_\alpha)$, proving $f_\alpha + f_\beta = 1$ and $f_\alpha C_\alpha + f_\beta C_\beta = C_0$ identically over exact rational alloy phase boundaries (Pb–Sn, Fe–C austenitic/pearlitic/ledeburitic microconstituents, Al–Si casting alloys!), PLUS exact primary proeutectic + eutectic microconstituent partition conservation!
   - Exact **Outside-Tie-Line / Negative-Fraction Obstruction**: querying $C_0 < C_\alpha$ or $C_0 > C_\beta$ produces $f < 0$ or $f > 1$, certifying single-phase regime where two-phase Lever Rule is invalid!
2. **Exact Scheil–Gulliver Nonequilibrium Solidification vs Equilibrium Lever Obstruction & Hall–Petch Yield Wall:**
   - Exact rational discrete-step Scheil solidification recurrence (partition coefficient $k = C_S / C_L \in (0, 1) \cap \mathbb{Q}$) proving strict solute enrichment in the remaining liquid and strictly MORE nonequilibrium eutectic liquid remaining at $T_E$ than equilibrium Lever Rule predicts — the exact mathematical origin of industrial casting coring & microsegregation!
   - Exact Hall–Petch yield-strength relation $\sigma_y = \sigma_0 + k_y d^{-1/2}$ evaluated at exact rational square-root grain sizes $d = (p/q)^2$ (e.g., $d \in \{1, 4, 9, 16, 25, 100\}\;\mu\text{m}$), proving monotonic strengthening down to the critical crossover grain size $d_c$ vs **exact inverse-Hall–Petch nanocrystalline softening / grain-boundary sliding obstruction** (unbounded extrapolation to $d \to 0$ violates theoretical shear strength $G / (2\pi)$!).
3. **Exact `binary32` Near-Eutectic Mass-Balance Drift Witness & Strict C11 + ASan/UBSan + Scalar / AVX2 / AVX-512F Engine:**
   - Demonstrate exact `binary32` tie-line subtraction cancellation near narrow two-phase corridors ($C_\beta - C_\alpha \ll 1$) vs exact rational Lever Rule conservation.
   - Implement exact scaled-integer Lever Rule, proeutectic/eutectic partition, discrete Scheil enrichment, and Hall–Petch yield certification kernels in strict C11 with Scalar (`-fno-tree-vectorize`), AVX2, and AVX-512F paths.
   - Prove **0 differing bits** across Scalar, AVX2, and AVX-512F over thousands of alloy heat-treatment states, kill `100%` of injected Python and native mutations, and benchmark 7-trial CPU-time medians (`OMP_NUM_THREADS=1`).

## Mandatory Build, Audit & Publishing Hygiene
- `Makefile` with `make check` running: exact Python certificate generator + verifier in all 3 strict modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`), `SHA256SUMS` byte-exact regeneration check, strict C11 + ASan + UBSan build & bit-exact SIMD + mutation suite, and 7-trial benchmark.
- Clean `README.md` (natural British technical prose, **0 internal IDs**, **0 host paths**, **0 model/vendor/CLI names**, `WEIGHTS=0`, Apache-2.0 `LICENSE`).
- Push clean `main` to `aska-physical/metallurgy-eutectic-lever-ttt-phase-certs`, verify in a fresh anonymous `/tmp` clone (`make check` with `OMP_NUM_THREADS=1`), remove `/tmp` clone, and pass `aletheia audit-check` cleanly (`0` bare assertions, `0` warnings, `0` `__pycache__`, `0` leaks).
- Write a `<=20`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W12Z_METALLURGY_EUTECTIC_LEVER_TTT_PHASE_CERTS_DEC11.md` with repo URL, remote SHA, exact theorem/counterexample counts, mutation kill counts, SIMD speedups, and `audit-check` verdict.
