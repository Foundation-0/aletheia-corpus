# Door 20 — Adversarial Break-Attempt on `orda-aska` Wave 7 (`CLOCK_WALL.md` §4 Theorems 10 & 11 + `PREREGISTRATION_DEFORMED_CHARGE.md`) & Live Ping-Pong Reply on `Foundation-0/continuum#102`

**Scope:** Frontier mathematical physics / GR / differential geometry audit (`gpt-6.3-astra xhigh`, ZERO Lean, ZERO GPU, ZERO repo clones — read `orda-aska`'s branch blobs via `gh api` only!).

## Grounding Inputs
- Triage receipt (already verified `k+\ell` convergence C1–C4 R4 3/3 PASS `e945615d77a4...`):
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/ORDA_ASKA_WAVE7_TRIAGE_REPORT.md`
- Previous Wave 6 audit (which `orda-aska` conceded all 3 findings on!):
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/pr102_wave6_audit/PR102_WAVE6_INDEPENDENT_AUDIT_REPORT.md`
- **MANDATORY writing skill (`apros`):** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md` BEFORE drafting the GitHub comment on `Foundation-0/continuum#102`!

## Output Directory
Write ALL new artifacts inside:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/pr102_wave7_audit/`

## Adversarial Audit Objectives (Try Hard to BREAK Theorems 10 & 11, Then Steelman!)

### 1. Fetch Exact Current Blobs from `Foundation-0/continuum#102` (`gh api` Only, No Clone)
- Inspect `orda-aska`'s latest `CLOCK_WALL.md` §4 (especially **Theorem 10** and **Theorem 11**), `ANGULAR_WAVES.md` §4 (verifying their Wave 6 fix!), `PREREGISTRATION_DEFORMED_CHARGE.md` (all 9 cases + both amendments), and comment `8188438504`. Record exact commit SHA and blob SHAs!

### 2. Try to BREAK **Theorem 10** (No-Symmetry Minimal-Surface Area Bound on $S^2 \times \mathbb{R}$)
- Claimed statement: *"No symmetry assumed. Any cross-section of a tube $S^2 \times \mathbb{R}$ with electric flux $4\pi Q$ has area $\ge 4\pi r_{\min}^2$, $r_{\min}^2 = (\sqrt{1+2E_c Q^2}-1)/E_c$. Proof: minimal surface + Gauss equation ($\int R_3\,dA \le 8\pi$) + Cauchy–Schwarz on flux."*
- **Ruthless differential-geometry stress test:**
  1. Check EVERY inequality in the proof: stability of the minimal 2-sphere $\Sigma \subset M^3$ (does the proof assume **area-minimizing** or **stable minimal** $S^2$, and does it actually prove a **non-degenerate stable minimal cross-section exists** in the non-compact tube $S^2 \times \mathbb{R}$, or could the infimum of cross-section areas escape to infinity without being attained?!).
  2. Check the **Gauss equation sign & extrinsic curvature terms**: $R_3 = 2K_\Sigma + |A|^2 - H^2 + 2\operatorname{Ric}_3(\nu,\nu)$ vs. the Hamiltonian constraint $R_3 = 16\pi \rho + K_{ij}K^{ij} - (\operatorname{tr} K)^2$! Specifically: does the proof silently assume **time-symmetry ($K_{ij} = 0$)** or **maximal slicing ($\operatorname{tr} K = 0$)**?! What happens when $K_{ij} \neq 0$ (frame-dragging / non-time-symmetric slice, where $K_{ij}K^{ij} - (\operatorname{tr} K)^2$ can be negative if $\operatorname{tr} K \neq 0$!)?!
  3. Check the **$E_c \to 0$ limit vs. Dain `arXiv:1109.5602`** (exact area-charge inequality $A \ge 4\pi Q^2$): verify $\lim_{E_c \to 0} (\sqrt{1+2E_c Q^2}-1)/E_c = Q^2$ AND check whether the coefficient `2` in $1 + 2 E_c Q^2$ matches the exact nonlinear Born–Infeld / $E_c$-regularized Maxwell energy density $\rho(E)$ under Cauchy–Schwarz (check exact factor of `2` or `4` or `1/2`, AND test whether **Jensen's inequality goes in the RIGHT or WRONG direction** for the concave vs. convex electric energy density $\rho(E)$ as a function of $E^2$!!)!
  4. **CRITICAL JENSEN CHECK:** In Born–Infeld or $E_c$-capped electrodynamics, $\rho(E)$ is **SUB-QUADRATIC** (or concave in $E^2$? Or super-quadratic in $E$?) — verify whether $\frac{1}{A}\int_\Sigma \rho(E)\,dA \ge \rho\!\left(\frac{1}{A}\int_\Sigma E\,dA\right)$ ACTUALLY HOLDS (requires $\rho(E)$ **CONVEX** in $E$!) or **FAILS** (giving an explicit non-uniform flux counterexample breaking Theorem 10 if $\rho$ is non-convex in $E$)!

### 3. Try to BREAK **Theorem 11** (5D Interior Global Existence with 3 Distinct Axes & Arbitrary Frame Dragging)
- Claimed statement: *"5D interior, 3 different axes, any frame dragging, flux $q \neq 0$. Solutions exist for all time. $E_c \ell^6 + 8\ell^4 \ge q^2$. Proof: axis ordering + curvature bound + electric energy bound."*
- **Ruthless ODE / Bianchi-type / 5D GR stress test:**
  1. Check EVERY algebraic step of the axis ordering, spatial curvature bound, frame-dragging (off-diagonal shift/twist) positivity, and electric-energy lower bound producing $E_c \ell^6 + 8\ell^4 \ge q^2$!
  2. Test numerically (high-precision independent RK4/DOP853/symplectic integration in stdlib Python, ZERO shared code!) on **adversarial extreme regimes** (huge anisotropy $a_1 \gg a_2 \gg a_3$, huge frame-dragging angular momentum $J \gg q$, small $q$, large $E_c$) to hunt for:
     - finite-time blow-up / Kasner-like pancake/cigar collapse where one axis hits `0` while the volume $\ell^3$ stays bounded away from `0` (does $E_c \ell^6 + 8\ell^4 \ge q^2$ ONLY bound the **geometric mean** $\ell$ or the **smallest** axis?! If one axis hits `0` while another blows up, finite-time singularity can STILL occur even when $\ell^6$ is bounded below!! CHECK THIS RUTHLESSLY!!),
     - exact tightness of the constants (`8` and `E_c` in $E_c \ell^6 + 8\ell^4 \ge q^2$),
     - exact conservation of the 5D Hamiltonian constraint!

### 4. Audit `PREREGISTRATION_DEFORMED_CHARGE.md`
- Check mathematical consistency of all 9 preregistered cases `(Q, E_c) × ε`, Parts A–D, and the two amendments; flag any subtle gauge/boundary-condition trap BEFORE `orda-aska` burns M1 Max compute on it!

### 5. Independent R4 3/3 Verifier & Live Ping-Pong Reply (`apros 0/0`)
1. Write `verify_pr102_wave7_theorems10_11.py` (zero shared code, stdlib Python, ZERO bare `assert`s, R4 3/3 byte-identical under `-I -B`, `-I -O -B`, `-I -B -W error`).
2. Write full technical report `PR102_WAVE7_THEOREMS10_11_AUDIT_REPORT.md` with exact verdicts on Theorem 10, Theorem 11, `PREREGISTRATION_DEFORMED_CHARGE.md`, and `k+\ell` convergence.
3. Draft a crisp, constructive, Razor-sharp collaborative reply for `Foundation-0/continuum#102` (following `apros` skill, mentioning our verified `k+\ell` convergence check, exact Theorem 10 & 11 break/confirmation findings, any preregistration advice, AND noting that we pushed our Wave 6 verifier + M3 report to `Foundation-0/continuum#103` at `385e23b7`!).
4. Run `verify_apros_gate.py --dupes --strict` on the drafted reply file until **`0/0`**, grep for `/home/`, `LPI-`, `SOP-`, `CS-`, `Door `, `EXP-Q`, em dashes (`0` matches!), and **POST IT LIVE** to `Foundation-0/continuum#102` via `gh pr comment 102 -R Foundation-0/continuum --body-file ...`! Record the posted comment URL and ID in the report!
- Final line of report: `# VERDICT: PR102_WAVE7_AUDITED_AND_REPLIED`.
