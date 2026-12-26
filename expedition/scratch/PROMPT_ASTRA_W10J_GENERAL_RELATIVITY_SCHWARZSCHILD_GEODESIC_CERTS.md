# Build & Self-Publish `aska-physical/general-relativity-schwarzschild-geodesic-certs` (Exact Schwarzschild Metric & Killing Integrals, Photon Sphere $r=3M$ & ISCO $r=6M$ Stability Certificates, Sub-ISCO & Horizon Obstructions & AVX-512F Engine)

Create, rigorously verify, and self-publish a brand-new public Apache-2.0 repository **`aska-physical/general-relativity-schwarzschild-geodesic-certs`** at `[REDACTED_SECRET:unix_home_path]/Projects/general-relativity-schwarzschild-geodesic-certs`.

## Mathematical & Relativistic-Gravitation Core (Zero-Shared-Code Exact Rational/Integer Certificates + Obstructions)
Establish exact `fractions.Fraction` / integer algebraic certificates and relativistic orbital obstructions for the **Schwarzschild Spacetime Geometry, Exact Equatorial Timelike/Null Geodesics, Stability Thresholds, and Event-Horizon Causal Bounds** (in geometric units $G = c = 1$ with exact rational mass $M \in \mathbb{Q}_{>0}$ and lapse $f(r) = 1 - 2M/r$):
1. **Exact Schwarzschild Metric Invariants, Killing Conservation & Gravitational Redshift Certificates:**
   - Certify **exact Schwarzschild metric signature, determinant & exact Kretschmann curvature scalar**:
     $$g_{tt} = -f(r), \quad g_{rr} = f(r)^{-1}, \quad g_{tt} g_{rr} = -1, \quad K(r) = R_{\mu\nu\rho\sigma} R^{\mu\nu\rho\sigma} = \frac{48 M^2}{r^6}$$
     proving constructively in exact $\mathbb{Q}$ that $K(2M) = \frac{3}{4 M^4}$ is **strictly finite** at the event horizon $r = 2M$ (certifying $r = 2M$ is a coordinate singularity rather than a curvature singularity, in contrast to $r \to 0$!) while $g_{rr}(r) = (1 - 2M/r)^{-1}$ diverges!
   - Certify **exact Gullstrand–Painlevé / Eddington–Finkelstein horizon regularity**: transforming to ingoing Eddington–Finkelstein $(v, r)$ coordinates gives exact metric $ds^2 = -(1 - 2M/r) dv^2 + 2 dv dr + r^2 d\Omega^2$ with **exact constant determinant** $\det g_{(v,r)} = -1$ everywhere including $r = 2M$ (`0` residual in exact $\mathbb{Q}$!).
   - Certify **exact gravitational redshift squared identity** & **exact Einstein weak-field light-deflection / Shapiro-delay rational identities**:
     $$(1 + z)^2 = \frac{f(r_{\text{obs}})}{f(r_{\text{em}})} = \frac{1 - 2M/r_{\text{obs}}}{1 - 2M/r_{\text{em}}}, \qquad \delta\phi_{\text{GR}} = \frac{4M}{b} = 2 \cdot \delta\phi_{\text{Newton}}$$
     and **exact 1PN orbital perihelion precession per revolution** $\Delta\phi_{\text{GR}} / (2\pi) = \frac{3 M}{a(1 - e^2)}$ (`0` residual in exact $\mathbb{Q}$!).
2. **Exact Equatorial Geodesic Effective Potential, Photon Sphere ($r = 3M$) & ISCO ($r = 6M$) Certificates:**
   - For timelike ($\kappa = 1$) and null ($\kappa = 0$) equatorial geodesics with Killing energy $E$ and specific angular momentum $L$:
     $$E^2 = \dot{r}^2 + V_{\text{eff}}(r), \qquad V_{\text{eff}}(r) = \left(1 - \frac{2M}{r}\right)\left(\kappa + \frac{L^2}{r^2}\right)$$
     - **Exact Timelike Circular Orbit Family ($r > 3M$):** Certify constructively in exact $\mathbb{Q}$ that $V_{\text{eff}}'(r) = 0$ uniquely fixes:
       $$L^2(r) = \frac{M r^2}{r - 3M}, \qquad E^2(r) = \frac{(r - 2M)^2}{r(r - 3M)}, \qquad \Omega^2(r) = \left(\frac{d\phi}{dt}\right)^2 = \frac{M}{r^3}$$
       (exact Kepler third law in Schwarzschild coordinate time!), together with the **exact second-derivative curvature identity**:
       $$V_{\text{eff}}''(r) = \frac{2M(r - 6M)}{r^4 (r - 3M)}$$
       proving constructively with `0` residual that:
       - **$r = 6M$ (ISCO)** is the **unique exact inflection point** where $V_{\text{eff}}'(6M) = 0$ and $V_{\text{eff}}''(6M) = 0$, with exact rational invariants $L_{\text{ISCO}}^2 = 12 M^2$, $E_{\text{ISCO}}^2 = \frac{8}{9}$ (exact binding efficiency $1 - \sqrt{8/9} \approx 5.72\%$, certified via exact rational inequality $\frac{8}{9} < 1$ and $(1 - E_{\text{ISCO}})(1 + E_{\text{ISCO}}) = \frac{1}{9}$!),
       - **$r > 6M$** has strictly positive $V_{\text{eff}}''(r) > 0$ (stable circular orbits),
       - **$r = 4M$ (MBCO — Marginally Bound Circular Orbit)** has exact $E^2(4M) = 1$, $L^2(4M) = 16 M^2$ (exact binding-energy sign flip!).
     - **Exact Null Photon Sphere ($r = 3M$):** For $\kappa = 0$, certify exact critical impact parameter squared $b_{\text{crit}}^2 = \frac{L^2}{E^2} = 27 M^2$ where $V_{\text{null}}'(3M) = 0$ and $V_{\text{null}}''(3M) = -\frac{2 L^2}{81 M^4} < 0$ (strictly **unstable** photon orbit!), proving exact capture condition $b^2 < 27 M^2 \iff E^2 > V_{\text{null}}(3M)$ for every exact rational impact parameter!
3. **Exact Sub-ISCO Instability, Horizon Static-Observer & Sub-Photon-Sphere Circular-Orbit Obstructions + Binary32 Drift:**
   - **Sub-ISCO Unstable Circular Orbit Obstruction ($3M < r < 6M$):** Prove constructively in exact $\mathbb{Q}$ that every circular orbit with $3M < r < 6M$ satisfies $V_{\text{eff}}''(r) < 0$ (strictly unstable!) and for $3M < r < 4M$ has $E^2 > 1$ (energetically unbound — an infinitesimal outward kick escapes to infinity while an inward kick plunges into $r = 2M$!).
   - **Sub-Photon-Sphere Timelike Circular-Orbit Obstruction ($2M < r \le 3M$):** Prove constructively that $L^2(r) = \frac{M r^2}{r - 3M} \le 0$ (or singular at $r = 3M$), proving **NO timelike circular orbit exists at or inside $r = 3M$**!
   - **Inside-Horizon Static-Observer Causal Obstruction ($0 < r < 2M$):** Prove constructively that for $0 < r < 2M$, the Killing vector $\partial_t$ has strictly positive norm $g(\partial_t, \partial_t) = -(1 - 2M/r) > 0$ (spacelike!), proving **NO timelike or null worldline can stay at constant $r < 2M$** (every future causal curve must satisfy $\dot{r} < 0$!).
   - Exhibit explicit **binary32 near-ISCO / near-horizon cancellation witnesses** (where $r = 6M(1 \pm 10^{-5})$ or $1 - 2M/r$ flips stability sign or loses radial turning-point sign in float32 while exact $\mathbb{Q}$ preserves exact sign!).

## Independent Native C11 + AVX2 + AVX-512F Verification & Benchmarking Engine
- Build a strict C11 (`-std=c11 -Wall -Wextra -Werror -Wpedantic`) native verifier + SIMD engine with **scalar**, **AVX2**, and **AVX-512F** implementations (`__attribute__((target(...)))` + runtime CPUID dispatch, clean compile with ASan + UBSan) covering:
  1. Exact `int64_t` batched Schwarzschild effective-potential derivative signs ($V' = 0$, $V'' \gtrless 0$ ISCO stability classification) & $L^2, E^2, b_{\text{crit}}^2 = 27 M^2$ photon capture checks (**zero differing bits** across scalar, AVX2, and AVX-512F!).
  2. Exact `int64_t` batched horizon Killing-norm causal classification ($r \gtrless 2M$), Eddington–Finkelstein determinant $\det g = -1$, & redshift squared-ratio verification (**zero differing bits**!).
- Include full mutation testing (Python + C fault/corruption injection), deterministic dataset generation (`data/*.jsonl` + exact `SHA256SUMS`), and single-command `make check` (`OMP_NUM_THREADS=1`, peak RSS well below `1 GiB`).

## Verification, Hygiene & Self-Publishing Rules (STRICT)
- Run Python verification in ALL 3 strict modes: `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` (0 bare `assert`s, 0 `__pycache__` committed, 0 warnings).
- Run `aletheia audit-check [REDACTED_SECRET:unix_home_path]/Projects/general-relativity-schwarzschild-geodesic-certs` and ensure `PASS` (`WEIGHTS=0`, 0 host paths `[REDACTED_SECRET:unix_home_path]`, 0 secrets, 0 internal IDs, 0 model/vendor names in README/code!).
- Write README in crisp, direct technical prose (no hype, no filler).
- Create public repo `aska-physical/general-relativity-schwarzschild-geodesic-certs` (`gh repo create aska-physical/general-relativity-schwarzschild-geodesic-certs --public --description "Exact rational Schwarzschild spacetime metric, photon sphere (r=3M) and ISCO (r=6M) stability certificates, sub-ISCO and event-horizon causal obstructions, and AVX-512F engine"`), push clean `main`, verify a fresh public clone in `/tmp` passes `make check` cleanly, and remove the temp clone afterward.
- Write a `<=24`-line verification receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W10J_GENERAL_RELATIVITY_SCHWARZSCHILD_GEODESIC_CERTS_DEC11.md` with exact remote commit SHA, counts, speedup numbers, sanitizer + 3-mode + `audit-check` verdicts.
