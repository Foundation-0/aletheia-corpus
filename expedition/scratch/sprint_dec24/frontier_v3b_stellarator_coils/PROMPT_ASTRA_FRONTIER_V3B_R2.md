# FRONTIER V3b ROUND 2 — Adversarial Verification, Reactor-Scale Transport & Force Audit, and Public Prior-Art Benchmark of the 8-Coil / 2-Shape Quasi-Axisymmetric Stellarator

You are the independent Round 2 adversarial verifier and physics/mathematics refiner (`gpt-6.3-astra`). A Round 1 researcher produced an 8-coil (2 coil shapes) quasi-axisymmetric vacuum stellarator and an exact symbolic Garren-Boozer axis invariant in `deliverable/`. Your job is to **try to break every claim, independently re-verify every physical and mathematical result with zero shared code, resolve the key Round 1 gaps, and seal the deliverable for publication**.

## Working Directory
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v3b_stellarator_coils`

## Mandatory Adversarial & Upgrading Objectives

1. **Zero-Shared-Code Independent Verification (`deliverable/r2_independent_audit.py`)**:
   - Write a completely independent Python script (zero imports from Round 1 code; use only `numpy`, `scipy`, `sympy`, standard library) that reads the exported coil geometry files in `deliverable/` directly.
   - Independently compute from scratch:
     - 3D Biot-Savart magnetic field $\mathbf{B}(\mathbf{x})$ with quadrature convergence check (e.g. $N_q$ vs $2N_q$).
     - Magnetic axis finding, 3D field-line tracing (`DOP853`, `rtol=1e-10`), rotational transform $\iota(r)$, magnetic well $V'' < 0$ (specific volume $V' = \oint dl/B$), and Poincaré puncture closure / nested flux surfaces.
     - Independent Boozer-coordinate quasisymmetry error $f_{\text{QS}}$ (explicitly checking whether Round 1's $f_{\text{QS}}$ definition matches standard Boozer non-axisymmetric harmonic ratio $\sqrt{\sum_{n\ne 0} B_{mn}^2 / B_{00}^2}$ vs. alternative definitions!).
     - Minimum coil-to-plasma clearance $d_{\text{plasma}}/R_0$, coil-to-coil clearance $d_{\text{coil}}/R_0$, max curvature $\kappa_{\max} R_0$, total conductor length $L/R_0$, and peak filament + **finite-build winding-pack** Lorentz force per unit length (regularized self-field formula $\frac{\mu_0 I^2}{4\pi}\kappa[\ln(8/\kappa a_{\text{wp}}) - 3/4]$ + mutual coil-coil Biot-Savart force, scaled both to $R_0=1\text{ m}, B_0=1\text{ T}$ and to reactor scale $R_0=5\text{ m}, B_0=5.3\text{ T}$ with realistic HTS REBCO winding pack cross-section!).
   - Compare every single number against Round 1's table and report exact relative discrepancies.

2. **Steelman the 16-Coil Baseline & Attack the Lorentz-Force Tradeoff**:
   - Round 1 noted optimizations stopped at ~1 minute and the 8-coil set has `2.3x` peak force per length (`1.22` vs `0.54 MN/m` at 1m/1T).
   - Run a **fair equal-budget (and longer-budget) steelman test** of the 16-coil baseline (`cap 3` and `cap 5`) AND test whether adding a **coil-force / winding-pack stress penalty** (or testing a **10-coil / 12-coil** intermediate family) improves the conductor-length vs. force vs. $f_{\text{QS}}$ Pareto frontier without cherry-picking.
   - Check if the **flat-$B_{20}$ finite-amplitude axis** shipped in Round 1 actually yields a better coil set or hits a geometric obstruction when converted to coils.

3. **Reactor-Scale Physics Upgrade (Neoclassical $\epsilon_{\text{eff}}^{3/2}$ & Collisionless Alpha-Particle Confinement)**:
   - Implement a clean, self-contained vacuum **neoclassical effective ripple $\epsilon_{\text{eff}}^{3/2}$** estimator (Nemov et al. 1999 field-line integration along trapped-particle wells) AND a **collisionless 3.5 MeV alpha-particle guiding-center orbit tracker** (scaled to reactor $R_0=5\text{ m}, B_0=5.3\text{ T}$, launching $\ge 200$ isotropic particles on mid-radius $s=0.25$ for $\ge 10\text{ ms}$ or $\ge 500$ bounce times, verifying energy $\mathcal{E}$ and magnetic moment $\mu$ conservation!).
   - Compare 8-coil new vs. 16-coil cap-3 vs. 16-coil cap-5 head-to-head on $\epsilon_{\text{eff}}^{3/2}$ and alpha loss fraction! Does the 8-coil modular ripple kill alpha confinement even when $f_{\text{QS}} = 0.235\%$? Report the honest answer!

4. **Exact Symbolic Theory Verification + Prior-Art Audit (`N0`/`N1`/`N2`)**:
   - Independently prove/check both symbolic claims in SymPy (and write a clean standalone verification script `deliverable/r2_symbolic_verify.py` with zero bare `assert`s):
     - Torsion bound $|\iota| \le \frac{L}{2\pi}\operatorname{rms}(\tau)$ (check every sign, self-linking / Frenet-frame integer $n_{\text{frame}}$ caveat — DOES the Frenet frame winding number $n_{\text{frame}}$ invalidate or tighten the inequality for non-zero writhe / inflection-point axes?! Attack this ruthlessly!).
     - Weakly-shaped single-harmonic Garren-Boozer limit $\iota / (B_{20,\text{var}} \max|\tau|) \to \frac{2N^2-1}{2(N^2-1)}$.
   - Check local/known prior art parameters for **Landreman & Paul (PRL 2022) precise QA** ($N_{\text{fp}}=2$, $A=6$, $\iota=0.42$, $f_{\text{QS}} \sim 10^{-4}$ for boundary, $\sim 0.1$–$0.5\%$ with 16 modular coils) and **Giuliani et al. (2024) QUASR** few-coil single-stage QA devices. Keep novelty tags strictly honest (`N0` where no full-database QUASR comparison is possible offline, `N1` only if strictly proven new).

5. **Hygiene, Reproducibility, & `apros 0/0` Sealing**:
   - Zero bare `assert`s in any shipped `.py` file; verify under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`.
   - Update `deliverable/run_all.py` so it runs both R1 checks and R2 independent audit/transport/symbolic verification cleanly in bounded time.
   - Refresh `deliverable/SHA256SUMS` (`sha256sum -c SHA256SUMS` 100% OK).
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and write a crisp, honest, Raz-voiced `deliverable/R2_AUDIT_FINDINGS.md` (`<= 45` lines, zero internal IDs, zero em-dashes, zero `/home/` paths) passing:
     `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py deliverable/R2_AUDIT_FINDINGS.md --dupes --strict` (`0/0` PASS).
   - Finish with `VERDICT: PASS` or `VERDICT: PARTIAL` or `VERDICT: FALSIFIED` clearly on the top line of `deliverable/R2_AUDIT_FINDINGS.md`.
