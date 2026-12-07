# External Bioimpedance/EM/Numerical PR Review Report: `aska-physical/impedence-analyzers` (`HEAD 7cae9fe1`)

- **Report ID:** `REVIEW-ASKA-IMPEDENCE-GROK47`
- **Date (UTC):** `2026-11-25T09:41Z`
- **Reviewer Provenance:** xAI **Grok 4.7** (`grok-4.7`, `--reasoning-effort medium`, via `grok 1.0.92`, `--no-subagents`, strictly read-only, zero model/harness identity in prompt)
- **Target Repo & Commit:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aska-impedence-analyzers-physical-fix` (`HEAD 7cae9fe1e84cb5d833b4f84d1054c4d32e643389` vs `origin/main`, `5 files, +464/-26`)
- **Cross-Family Companion Review:** `REVIEW-ASKA-IMPEDENCE-GLMFLASH.md` (`APPROVE`) -> **DUAL CROSS-FAMILY `APPROVE`**
- **Verdict:** **`APPROVE`**
- **Repo Hygiene Post-Run:** `git status --porcelain` empty (`0` edits, `0` untracked files)

---

**APPROVE.** The Cole Jacobian, the series-contact nullspace, the explicit 45 pF fit, and the insulated-slab kernel all match independent circuit and method-of-images calculations. `results/certificate.json` is byte-identical to a fresh `run_verification()` render. Fifteen unit tests passed. `git status --porcelain` is empty.

## Receipts

| Claim | Live value |
|---|---|
| 50 kHz Jacobian | shape `(2, 4)`, SVD `0.7727`, `0.4839`, rank `2` |
| FD vs analytic ∂Z/∂θ | max relative error `2.5e-10` (`R∞`), `4.2e-11` (`R0`), `2.4e-10` (`fc`), `7.6e-11` (`α`) |
| Cole + `C_stray` | rank `5/5`, condition `26.786` |
| Cole + `C_stray` + `R_contact` | singular values / σ_max end at `5.3e-2`, then `1.48e-10`; rank `5/6` |
| Null vector `(R∞, R0, fc, α, C_stray, R_contact)` | `(1, 1, ~0, ~0, ~0, -1)`; `‖∂R∞+∂R0−∂Rc‖/‖∂Rc‖ = 3.2e-10` |
| Explicit 6-parameter fit | `C_stray = 45.0 pF`, `R∞ = 410.0 Ω`, `Td = 2.0 ns`, RMS `0.0%` |
| Two-wire `R_contact = 300 Ω` + CPE | fitted `R0 = 10647.7395 Ω`, error `1617.377%`, RMS `3.06898%` |
| Half-space `a = 25 mm` | `K = 0.268151706133 m` → certificate `0.268152` |
| Slab `t = 2 mm` | `K = 0.018129440566 m` vs `2πt/ln 2 = 0.018129440567` (relative `7.8e-11`) |
| Half-space / slab | `14.79095` → certificate `14.791` |
| Certificate | `3044` bytes equal; 7/7 controls rejected; no builtin `min`/`max`, no `assert` in `verify.py` |

## Circuit model

`cole_spectrum` (`verify.py:195`) builds

\[
Z_{\text{cole}}=R_\infty+\frac{R_0-R_\infty}{1+(j\omega\tau)^\alpha},\quad \tau=\frac{1}{2\pi f_c},
\]

adds \(Z_{\text{contact}}=R_{\text{contact}}+1/\bigl(Q(j\omega)^{\alpha_c}\bigr)\), applies \(e^{-j\omega(T_d-T_{\text{hook}})}\) to that sum, then shunts the result with \(C_{\text{stray}}\). That is the right two-wire order: both electrode interfaces sit inside the cable capacitance. At \(f=f_c\), \(\partial Z/\partial R_\infty+\partial Z/\partial R_0=1\).

`cole_jacobian` (`verify.py:412`) is a central difference on \((R_\infty,R_0,f_c,\alpha)\), stacks \(\operatorname{Re}\) then \(\operatorname{Im}\), and scales each column by the parameter after dividing by \(|Z|\). At 50 kHz every column is nonzero. The \(f_c\) column is pure real and the \(\alpha\) column is pure imaginary; that is the Cole identity on the dispersion center, and it matches the analytic derivative. Rank 2 is the one-complex-datum bound, and the two singular values are both \(O(1)\), so the rows are independent. `fisher_condition_number` (`verify.py:478`) correctly refuses this matrix.

`fisher_extended_identifiability` (`verify.py:485`) keeps \(T_d\) fixed. The five-parameter map \((R_\infty,R_0,f_c,\alpha,C_{\text{stray}})\) is full rank. The sixth column, series \(R_{\text{contact}}=300\,\Omega\), lies in \(\operatorname{span}\{\partial_{R_\infty},\partial_{R_0}\}\) because a common shift of \(R_\infty\) and \(R_0\) is exactly a series resistance inside the delay and the shunt. The deficiency is that one direction, with an eight-decade SVD gap. It is not an \(R_{\text{contact}}\leftrightarrow R_\infty\) trade at fixed \(R_0\).

`fit_cole_with_stray_capacitance` (`verify.py:324`) recovers the 45 pF spectrum from a coarse grid (capacitance seeds 0, 25, 50 pF), not from a planted truth vector. On the two-wire CPE spectrum (`verify.py:626`, \(2\times 150\,\Omega\), \(Q=5\times 10^{-7}\), \(\alpha_c=0.80\)) the same solver misses the Cole model: \(f_c\) sits on the `finite_max(50 Hz)` clamp (`verify.py:382`), \(T_d\) goes to \(-12.94\,\text{ns}\), and \(R_0\) is \(10647.74\,\Omega\). The `1617.377%` figure is that reproducible constrained endpoint; the RMS stays `3.07%`, and the control only needs the error above 40%.

## Slab kernel

`square_tetrapolar_cell_constant` (`verify.py:521`) is the adjacent-drive square: current electrodes separated by \(a\), voltage electrodes on the opposite side. Surface potential \(I\rho/(2\pi r)\) gives

\[
\frac{R}{\rho}=\frac{1}{\pi}\left(\frac{1}{a}-\frac{1}{a\sqrt{2}}\right),\qquad K=\frac{2\pi a}{2-\sqrt{2}}.
\]

The numeric and closed forms agree to \(<10^{-14}\).

`square_tetrapolar_slab_cell_constant` (`verify.py:535`) uses same-sign images at \(z=\pm 2nt\), which is the Neumann condition on both faces:

\[
\frac{\phi(r)}{I\rho}=\frac{1}{2\pi}\sum_{n=-\infty}^{\infty}\frac{1}{\sqrt{r^2+(2nt)^2}}.
\]

The \(n=0\) term has weight \(1/(2\pi)\) and each \(n\ge 1\) pair has weight \(1/\pi\) (`verify.py:558`). \(K=1/(2\,\Delta\phi)\) because the two voltage electrodes contribute equally. An alternating (Dirichlet) series at the same \((a,t)\) gives \(K\sim 2.2\times 10^6\,\text{m}\) and does not meet the sheet limit. The Euler–Maclaurin tail \((r_2^2-r_1^2)/(8\pi t z_0^2)\) matches the exact integral tail to about \(10^{-5}\) relative, and both tails give the same \(K\) through 12 digits. At \(a/t=12.5\) the approach to \(2\pi t/\ln 2\) is exponentially close (\(K_0(2\pi a/(2t))\) with argument \(\approx 39\)). The thick check \(t=1\,\text{m}\) returns \(0.26814956\,\text{m}\), \(8.0\times 10^{-6}\) relative to the half-space value. Using the half-space \(K\) on this laminate multiplies inferred resistivity by `14.791`.

## Certificate and README

`render_certificate_bytes` matches `results/certificate.json` exactly, including rank 2, Fisher `5/5` and `5/6`, the 45 pF recovery, `1617.377%`, \(K=0.268152\,\text{m}\), and the slab block `0.018129` / `14.791`. README rounding to `14.79×` and `0.018129 m` agrees with those values. The new must-fail controls are all rejected. No bare `assert` and no raw `min`/`max` remain in `verify.py`.
