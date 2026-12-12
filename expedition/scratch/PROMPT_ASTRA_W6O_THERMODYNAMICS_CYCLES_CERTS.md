# Brand-New Public Repository Task: `aska-physical/thermodynamics-cycles-certs`

You are creating a brand-new, self-contained, production-grade public repository at:
`[REDACTED_SECRET:unix_home_path]/Projects/astra-w6o-thermodynamics-cycles-certs`
(target GitHub repo: `aska-physical/thermodynamics-cycles-certs`, license: **MIT**).

## Scientific & Engineering Objective
Build an exact-rational (`int`, `fractions.Fraction`) + native C11/SIMD certified verification and kernel suite for **exact thermodynamic cycle bounds, Clausius entropy production, Gibbs/Legendre thermodynamic stability Hessians, Onsager reciprocal transport tensors, and coupled heat-thermoelectric stencils**:
1. **Exact-$\mathbb{Q}$ Heat-Engine / Refrigeration Cycle Efficiency & Exergy Destruction Certificates:**
   - Certify exact rational first-law energy conservation ($\oint dU = 0 \implies W = Q_H - Q_C$) and second-law Clausius inequality ($\sum Q_i / T_i \le 0$) across Carnot ($\eta_C = 1 - T_C / T_H$), Otto ($\eta = 1 - r^{1-\gamma}$ for rational $\gamma \in \{5/3, 7/5, 4/3\}$ and rational-power compression ratios!), Brayton, Stirling, Ericsson, and regenerative cycles, certifying exact **Carnot optimality** ($\eta \le 1 - T_C/T_H$ with equality iff total entropy generation $S_{\mathrm{gen}} = 0$!).
   - Certify exact **Gouy–Stodola lost-work / exergy destruction theorem** ($W_{\mathrm{lost}} = T_0 S_{\mathrm{gen}} \ge 0$) across finite-temperature-difference heat exchangers, throttling valves, and mixing chambers (plus exact **perpetual-motion 2nd-kind obstruction witnesses** claiming $\eta > 1 - T_C/T_H$ or $S_{\mathrm{gen}} < 0$!).
2. **Exact-$\mathbb{Q}$ Thermodynamic Stability (Hessian Convexity / Le Chatelier–Braun) & Maxwell-Relation Certificates:**
   - For rational equations of state (ideal gas, van der Waals in rational reduced coordinates $(v_r, T_r, p_r)$, binary regular solution!), certify exact thermodynamic stability via exact rational Hessian minors ($\partial^2 U / \partial (S, V)^2 \succeq 0 \iff C_V > 0$ and $\kappa_T > 0$!), exact **spinodal instability witnesses** inside the van der Waals dome ($\partial p / \partial v > 0$ strictly violating mechanical stability!), exact critical point $(p_c, v_c, T_c) = (1, 1, 1)$ inflection ($\partial p/\partial v = \partial^2 p/\partial v^2 = 0$), exact **Mayer relation** $C_p - C_v = R$, and exact **Le Chatelier–Braun inequality** ($C_p > C_v > 0$, $\kappa_T > \kappa_S > 0$, certified via exact Schur complement!).
3. **Exact-$\mathbb{Q}$ Onsager Reciprocal Relations & Non-Equilibrium Entropy-Production Certificates:**
   - Certify exact symmetry ($L_{ij} = L_{ji}$, Casimir antisymmetry under magnetic field $L_{ij}(B) = L_{ji}(-B)$) and strict positive-definiteness of the Onsager linear-transport matrix $L \succeq 0$ via exact rational $L D L^\top$ minors ($L_{11} > 0, L_{22} > 0, L_{11} L_{22} - L_{12}^2 \ge 0$), proving exact non-negative bilinear entropy production $\sigma = J^\top X = X^\top L X \ge 0$ and exact **thermoelectric figure-of-merit $ZT$ bound** ($L_{12}^2 < L_{11} L_{22}$!).
   - **Floating-Point Failure Contrasts:** Construct near-critical van der Waals spinodal points ($v_r = 1 + 10^{-7}$) and near-singular Onsager conductance matrices ($L_{11} L_{22} - L_{12}^2 = \pm 10^{-16}$) where `binary64` misclassifies thermodynamic stability or violates $S_{\mathrm{gen}} \ge 0$, contrasted against exact-$\mathbb{Q}$ certificates.
4. **Bit-Exact C11/SIMD 2D Coupled Onsager Heat-Transport & Entropy-Balance Stencil Kernel (`Scalar` == `AVX2` == `AVX-512F`):**
   - Implement an exact fixed-point (`int32`/`int64`) 2D coupled linear diffusive/Onsager 2-field flux-divergence update and global discrete energy-conservation / entropy-monotonicity verifier in C11 (`-O3 -std=c11 -Wall -Wextra -Werror`) with runtime/compile-time ISA paths (`Scalar`, `AVX2`, `AVX-512F`).
   - Verify **0-bit exact agreement** across every supported ISA path and the independent Python `int`/`Fraction` oracle across multi-step rollouts and varied grid sizes (including non-SIMD-multiple sizes), and benchmark speedup vs Python & scalar C11 plus peak RSS.

## Strict Quality, Verification & Hygiene Requirements
- **Zero-shared-code exact verification:** Independent Python oracle (`int`, `fractions.Fraction`, `math.isqrt` — zero NumPy/SciPy required) + independent C11 verifier/kernel.
- **R4 Strict Parity:** Every Python script/test must pass cleanly under:
  1. `python3 -I -B`
  2. `python3 -I -O -B`
  3. `python3 -I -B -W error`
  with **zero bare `assert` statements** anywhere in library or test code.
- **Adversarial Verification:**
  - Dedicated mutation suite (`>=100` targeted mutations — 100% kill rate) + corrupt-record suite (`>=500` adversarial corruptions — 100% rejection rate).
  - Include honest negative/obstruction witnesses (super-Carnot engine forgery, negative entropy-production Onsager matrix with $L_{12}^2 > L_{11} L_{22}$, asymmetric Onsager reciprocity violation at $B=0$, van der Waals spinodal unstable state).
- **Zero External Leaks / Hygiene:**
  - `WEIGHTS=0`, no `__pycache__`, **ZERO internal IDs** (`Track S*`, `Wave *`, `EXP-Q*`, `SOP-*`, `CS-*`, `LPI-*`, `AUDIT-*`, `#75xx`), **ZERO host paths** (`[REDACTED_SECRET:unix_home_path]`), **ZERO secrets**, **ZERO model/vendor names** in README, comments, docs, or commits.
  - Natural, crisp, direct technical prose in `README.md` with clear scope, honest limitations, exact result tables, and reproducible commands.
- **Self-Contained Tooling:**
  - Full `LICENSE` (MIT 2026), `Makefile`, `README.md`, `src/`, `csrc/`, `tests/`, `data/`, `SHA256SUMS` covering all tracked files, passing `$HOME/.local/bin/aletheia audit-check <repo> --json` if available, clean git repo initialized on branch `main`.
- **Resource Discipline:** Single-threaded (`OMP_NUM_THREADS=1`), peak RSS well under `2 GiB`.

## Final Deliverable Receipt
Write a concise receipt (`<=30` lines: commit SHA, exact record/test/mutation counts, Carnot/vdW-spinodal/Onsager/drift highlights, C11 speedup, RSS, `audit-check` status) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W6O_THERMODYNAMICS_CYCLES_CERTS_DEC11.md`
