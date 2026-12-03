# Verification Receipt: `EXP-P391-WEAKVAL-APP-A` (`arXiv:2602.12266v3`)

- **Worker:** `@p391-weakval-exact` (`profiles/engineer.md`, strictly CPU-only `CUDA_VISIBLE_DEVICES=""`, zero PyTorch/GPU, `<= 150 MiB` RSS)
- **Target Paper:** P. L. Saldanha, C. Marletto, & V. Vedral, *Phys. Rev. A* **114**, 062201 (2026), `arXiv:2602.12266v3` (verified verbatim against arXiv e-print source `Quantum-force-gravity-ressub.tex`)
- **Novelty Tier (`Law 4`):** `N0`
- **Study Directory:** `$HOME/Projects/expedition/studies/p391_weakval_app_a/`
- **SOP-23 Erratum Status:** `STAGED_POLITE_NOTE_ONLY_NO_UNSOLICITED_POST` (staged in `REPORT.md` §8; zero external emails/posts)

## Adjudicated Verdict (Steelman-First)

1. **Qualitative Physics & §IV BMV No-Go:** **`CONFIRMED_PASS`.** Weak-value gravitational repulsion persists robustly at $x_A = 3W$ ($\delta'_{ef}/\delta_a = -100.2614$ literal Eq. 12 / $-100.2633$ phase-aligned / $-100.2619$ full Split-Step Schrödinger with kinetic dispersion $T/\tau = 0.0844$). Finite-width averaging raises the single-path kick $+9.80\%$ above the point limit (`1.406427e-05 -> 1.544272e-05`). Classical incoherent mixtures ($V = 0$) remain strictly attractive (`+0.495038 * delta_a > 0`), and two-port ensemble conservation holds to `< 1e-15` (`2e-70` exact). Exact dephasing threshold: $V_{\text{crit}} = \alpha/\beta = 0.990125$ (`0.9875%` dephasing destroys repulsion).
2. **Appendix A Reported Numerics (`1.6e-5` & `-104`):** **`GENUINE_NUMERIC_DISCREPANCY` (Not Standard Rounding or Higher-Order Physics).**
   - $\delta_a/\Delta p$: Exact CODATA 2018/2022 Hadamard finite part (`4c(2b D(b)-1)`, $b=3\sqrt{2}$) and converged GL/DM quadratures yield **`1.544272e-05`** (2sf **`1.5e-5`**, NOT `1.6e-5`; paper offset **`+3.61%`**). Only asymmetric coarse constant rounding (`G=6.7e-11, hbar=1.05e-34` $\to 1.557\times 10^{-5}$, or `hbar=1e-34` $\to 1.627\times 10^{-5}$) rounds to `1.6e-5`.
   - $\delta'_{ef}/\delta_a$: Paper reports `-104` (`+3.73%` larger magnitude than `-100.2614`; implied $|\delta'_{ef}/\Delta p| = 1.664\times 10^{-3}$ vs exact `1.5483e-3`, **`+7.47%`**). Our **Exact Algebraic Upper Bound Theorem** proves $-\delta'_{ef}/\delta_a \le \alpha/(\beta - \alpha) = \mathbf{100.263391 < 104}$ for **all** real $\phi(x)$, **all** $(G,\hbar,M,m,T,W,x_A)$, **all** attractive potentials, **all** domains, and **all** positive quadrature rules. Thus `-104` is mathematically unattainable under Eq. (12)–(13) with $\beta = 1/\sqrt{2}+0.0035$; only non-exact artifacts (e.g., `0.036%` normalization mismatch on $L \approx 1.69W \to -104.084$, or 3-dp $\beta = 0.7105 \to -103.44$) approach `-104`.
3. **Additional Catches:** Main-text LaTeX typos on L106 (sign before $\langle\hat{\Pi}_A\rangle_W$), L115 ($\hat{P}/(2M)$ missing `^2`), L110 ($\beta = 1/\sqrt{2}+0.007, \delta_A=10\delta_B$ gives `-44.6785` vs `-50`), plus self-audit correction of `PORTAL_390_392_REPORT.md` L78 distinguishing unnormalized $\|\phi_{p.s.}\|^2 = 4.924405\times 10^{-5}$ from physical $P_{ps}^- = 2.462203\times 10^{-5}$.

## Gate Evidence & Artifact Digests

- **Canonical Payload SHA-256 (`results.json` & `REPORT.md`):** `08b7cbb4c428c0ebf7fa3ce0f9f1dbecf9fae178f32d31741c7bf2c6b46297f3`
- **Dual-Oracle & Optional SciPy Parity:** Oracle A (exact `Fraction` + 70-digit `Decimal` Dawson H.f.p.) vs Oracle B (16-pt GL, `384 x 384` dense bipartite density matrix, 512-grid 40-step Strang Split-Step FFT): `rel_err_gl_vs_hfp = 4.461e-07`, `rel_err_dm_vs_gl_2p8 = 1.884e-07`, `ratio_diff_dm_vs_gl = 0.0`; `--scipy-crosscheck`: `hfp_err = 3.510e-15`, `quad_err = 4.557e-11`, `fft_err = 5.547e-13`.
- **R5 Negative Controls:** `6/6 PASS` (`R5_CLASSICAL_MIXTURE_BMV`, `R5_DEPHASING_BELOW_VCRIT`, `R5_PHASE_PERTURBATION_COLLAPSE`, `R5_POSTSELECTION_ANGLE_FLIP`, `R5_EQUAL_PATH_DEGENERACY`, `R5_UPPER_BOUND_FORBIDS_NEG104`).
- **3x `-I` Parity + Cross-Interpreter Parity:** `env -u` `-I -B`, `-I -O -B`, `-I -B -W error` on `/usr/bin/python3` (3.14.8) AND `$HOME/.venvs/aletheia-gpu/bin/python3` (3.12.16) strictly bit-identical (`stdout` SHA-256 `237acf4c109be4627970464c5a7c24697f4970640e15361f92abe7447f27dc08`, peak RSS `56.76 MiB <= 150.0 MiB`, wall `0.39 s`).
- **Report Parity (`--check-report`):** `REPORT_PARITY_OK tokens=19 r5=6 sha_hits=2`.
- **`aletheia audit-check`:** `status=PASS`, `r4_scripts_checked=1`, `r4_scripts_passed=1` (`r4=1/1`), `safety_findings_count=0`, `ancestor_permission_findings_count=0`, `crlf_count=0`, `pycache_count=0`, `leak_count=0`, `bare_assert_count=0`.

| File | SHA-256 |
|---|---|
| `$HOME/Projects/expedition/studies/p391_weakval_app_a/verify_p391_weakval.py` | `2d50daeffe606bef82326c791baae717cdcfe79861d482010f566dea8992e19c` |
| `$HOME/Projects/expedition/studies/p391_weakval_app_a/results.json` | `a17b02979bc2002b334c976d431bc97ee94aae448c444316a75fd4f6b81a09a8` |
| `$HOME/Projects/expedition/studies/p391_weakval_app_a/REPORT.md` | `65a42044893181e52935a3830539c6d940bd44832ea81fbad332e9aa719e6d1f` |
