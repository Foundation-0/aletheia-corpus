# BRIEF: `EXP-V6-W3-MASSGAP-TUNNELING-1` — Certified Rational Mass Gap ($E_1 - E_0 > 0$) for 2D Coupled Yang–Mills & Instanton Tunneling Wilkinson-Tube Guard (`Foundation-0/continuum`)

- **Target Repo:** `Foundation-0/continuum` (strictly add-only subdirectory, e.g., `studies/yangmills_massgap_tunneling_bootstrap/`, ZERO conflicts with open PR `#64` or `#61`/`#63`).
- **Budget & Guards:** `$0.00` cloud (local CPU Python/C11 + Pure-`Init` Lean `4.36.0` + `qwen4-max` via native `qwen` CLI for math peer co-design + blinded European `vibe` `mistral-large-4-0` RO audit). Strictly **`H4` (`0` Claude)**, `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`, use `/var/tmp/exp_v6_w3_massgap/` (NEVER `/tmp`), serialize Lean via `flock /tmp/lean_build.lock` + `lake build -j 1` (confirm `MemAvailable >= 1500 MiB`), run `leanchecker --fresh RC=0`, `apros` (`SOP-24`) prose with zero internal IDs/host paths/AI names.

## Scientific Objective (Vector #6 Wave 3 × Vector #4 Instanton Wilkinson Tube × `SOP-28` Orthogonal Aperture)
In `Foundation-0/continuum#64`, we proved an unconditional certified rational bracket for the **ground state** $E_0 \in [1.1081483, 1.1082245]$ of 2D pure coupled Yang–Mills quantum mechanics ($H_{\mathrm{YM}} = p_x^2 + p_y^2 + x^2 y^2$) using 2D `herm_dyadic` + 2-step Borwein–Wolkowicz facial reduction + Graded Diagonal Congruence.
Now push Vector #6 to the next frontier — **Certified Spectral Mass Gaps ($\Delta E = E_1 - E_0 > 0$)**:

### Pillar 1 — Unconditional Certified Rational Mass Gap of 2D Pure Coupled Yang–Mills ($H_{\mathrm{YM}} = p_x^2 + p_y^2 + x^2 y^2$)
- Exploit the exact $D_4$ symmetry decomposition of $L^2(\mathbb{R}^2)$ into irreducible sectors ($A_1$: even in $x$, even in $y$, symmetric under $x \leftrightarrow y$; $E$: odd in $x$, even in $y$ — doubly degenerate first excited sector!; $B_2$: odd in $x$, odd in $y$; $B_1$: even-even antisymmetric under $x \leftrightarrow y$).
- Because $H_{\mathrm{YM}}$ commutes with parity $(x,y)\mapsto(-x,y)$ and exchange $x\leftrightarrow y$, **the lowest eigenvalue in the $E$ sector (odd-$x$, even-$y$) is rigorously $\ge E_1$ (and empirically equals $E_1$, the first excited state)** — and every sector is strictly decoupled!
- Compute:
  1. **Exact Rational Certified Lower Bound $E_1^{\mathrm{LB}}$** in the odd-$x$, even-$y$ ($E$) sector (and check $B_1, B_2$ too so we know $\min(E(E), E(B_1), E(B_2))$ vs $E_0(A_1)$!) via **2D `herm_dyadic` facial-reduced KMS-SDP / exact rational SOS/Cholesky dual verification** (zero floating-point trust: verify the dual PSD certificate over exact $\mathbb{Q}$ via zero-float C11/Bareiss!).
  2. **Exact Rational Certified Upper Bound $E_1^{\mathrm{UB}}$** via exact rational Rayleigh–Ritz on a finite `herm_dyadic` $E$-sector ansatz (and compare against Temple–Kato variance lower bounds on $A_1$!).
  3. Combine with our certified $A_1$ ground-state bracket $[E_0^{\mathrm{LB}}, E_0^{\mathrm{UB}}]$ to produce an **UNCONDITIONAL CERTIFIED RATIONAL MASS-GAP BRACKET $\Delta E = E_1 - E_0 \in [\Delta_{\min}, \Delta_{\max}]$ with $\Delta_{\min} > 0$**! (Check if $E_1$ is strictly in the $E$ sector or if $A_1$ has a second state below $E$ — verify via exact $A_1$ second Rayleigh–Ritz eigenvalue + Temple–Kato/orthogonal-deflation lower bound so there is ZERO unverified sector assumption — `Law 4` honesty!)

### Pillar 2 — Instanton Tunneling Splitting Wilkinson-Tube Cliff ($H_{\mathrm{DW}} = p^2 + (x^2 - a^2)^2$)
- For the 1D symmetric double well $H_{\mathrm{DW}} = p^2 + (x^2 - a^2)^2$ as barrier height $a$ increases ($a \in \{1.0, 1.5, 2.0, 2.5, 3.0\}$), the tunneling mass gap $\Delta E_{\mathrm{tun}}(a) = E_1^{(-)} - E_0^{(+)} \sim C e^{-S_0(a)}$ shrinks exponentially into the `binary64` Wilkinson tube!
- Demonstrate head-to-head across `1,000+` adversarial barrier/basis instances (monomial vs `herm_dyadic` vs Graded Diagonal Congruence + zero-float C11 Bareiss/Sylvester):
  - Naive `binary64` monomial Hankel/Cholesky suffers catastrophic sign flips, negative tunneling gaps ($\hat{E}_1 < \hat{E}_0$!), and false SDP feasibility collapses right in the instanton regime,
  - Whereas **`herm_dyadic` + Graded Diagonal Congruence + Zero-Float C11 Bareiss exact rational verifier** achieves **`0` sign flips**, tightens condition numbers by orders of magnitude, and certifies strictly positive rational tunneling brackets $\Delta E_{\mathrm{tun}}(a) \in [\Delta_{\min}, \Delta_{\max}]$, $\Delta_{\min} > 0$!

### Pillar 3 — Global Multi-Family Peer Co-Design (`qwen4-max` via `qwen` CLI — `SOP-11`)
- Run ONE focused, bounded consultation with **`qwen4-max` via native `qwen` CLI** (`<= 500L` slice, `--max-session-turns 24 --max-wall-time 420s`, strictly `0` `opencode`!) asking it to adversarially check our $D_4$-sector ordering proof (confirming whether $E_1$ in $H_{\mathrm{YM}} = p_x^2 + p_y^2 + x^2 y^2$ is guaranteed to sit in the $E$ sector vs second $A_1$ state via nodal-domain / Courant-nodal theorem!) and suggest the tightest rational Temple–Kato / Lehmann–Maehly formulation. Log the exact `qwen4-max` finding in `verification/AUDIT_LOG.md` (NEVER put model/CLI names in public repo files!).

### Pillar 4 — Independent Oracles, Mutations & Pure-`Init` Lean `4.36.0` Certificates
- **Preregistered Kill Gates (`Law 3` & `Law 4`):**
  - **`KG-1` (Certified 2D YM Mass Gap):** Unconditional exact-$\mathbb{Q}$ certified bracket for $E_0(A_1)$, $E_1^{\mathrm{odd}}(E)$, AND $E_1^{\mathrm{even}}$ (second $A_1$ state via Temple–Kato/Rayleigh–Ritz + exact orthogonal deflation) proving $\Delta E = E_1 - E_0 \ge \Delta_{\min} > 0$ with exact rational certificate verified independently in both C11 `BigInt` Bareiss and Python `fractions.Fraction` (`100%` parity, zero floating-point trust!).
  - **`KG-2` (Instanton Tunneling Wilkinson Cliff):** Across `>= 1,000` adversarial double-well / coupled-oscillator Hankel/PSD matrices, Adaptive `herm_dyadic` + Graded Congruence + Exact Bareiss achieves **`0` errors** vs massive naive `binary64` monomial failures ($p_{\mathrm{Holm}} < 10^{-20}$), with `>= 3×` C11 Bareiss speedup / bit-width reduction from Graded Diagonal Congruence.
  - **`KG-3` (Pure-`Init` Lean `4.36.0` Certificates + Mutations):** `>= 20` Pure-`Init` Lean `4.36.0` theorems (`0` Mathlib/`sorry`/`axiom`/`omega`/`native_decide`, axioms $\subseteq \{\texttt{propext}\}$, `leanchecker --fresh RC=0`) proving:
    1. Exact algebraic **Temple–Kato Lower Bound** (for any symmetric operator / finite matrix or exact rational quadratic form $(H - \lambda)(H - \mu) \ge 0$ witness: if $\eta = \langle \psi, H \psi \rangle < \beta$ and $\sigma^2 = \|(H - \eta)\psi\|^2$, then $\eta - \frac{\sigma^2}{\beta - \eta} \le \lambda_{\min}$!),
    2. Exact **Parity-Sector Orthogonality & Min-Max Mass-Gap Inequality** ($E_1^{\mathrm{LB}} - E_0^{\mathrm{UB}} \le E_1 - E_0$),
    3. Exact **Graded Diagonal Congruence Sylvester Inertia Preservation** ($\det(D M D) = (\det D)^2 \det M$ and quadratic-form sign invariance),
    4. Exact **Double-Well Even/Odd Nodal-Sector Decoupling** ($V(-x) = V(x) \implies \langle \psi_+, H \psi_- \rangle = 0$).
  - 3-mode Python R4 parity (`-I -B`, `-I -O -B`, `-I -B -W error`), C11 `-O2` + `ASan+UBSan`, `0` bare `assert`s, `>= 18` mutations (`100%` killed).

## Shipping, Audit & Reporting
1. Open clean add-only PR to `Foundation-0/continuum` (`apros` prose, `0` internal IDs/host paths/AI vendor names, `SHA256SUMS`, CI workflow).
2. Wait for GitHub Actions CI GREEN, run blinded European `vibe` (`mistral-large-4-0`) RO audit (`PASS`), fix any minors & re-verify CI GREEN, purge snapshot & `/var/tmp`.
3. Append receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/verification/AUDIT_LOG.md` & write compact `<= 30L` digest `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_V6_W3_MASSGAP_TUNNELING_DEC14.md`.
4. Return a compact `<= 12L` `[done]` receipt with PR URL, head SHA, CI count, exact certified rational brackets for $E_0, E_1, \Delta E$, Lean theorem count, and blinded EU audit verdict.
