# Exact Certificate & AVX-512F Verification Engine: `aska-physical/welding-rosenthal-heat-affected-zone-certs`

Build, verify, and publish a brand-new, self-contained **public Apache-2.0** repository for practical welding metallurgy and laser powder-bed fusion (LPBF) additive manufacturing:
- GitHub repo: **`aska-physical/welding-rosenthal-heat-affected-zone-certs`** (create publicly under `aska-physical` with `gh repo create aska-physical/welding-rosenthal-heat-affected-zone-certs --public --description "Exact rational certificates and AVX-512F verification kernels for Rosenthal moving heat-source isotherms, LPBF energy density windows, cooling-rate martensite bounds, and keyhole stability"`).
- Local workspace: `[REDACTED_SECRET:unix_home_path]/Projects/welding-rosenthal-heat-affected-zone-certs`

## Core Practical Welding & Additive Manufacturing Certificate Domains (Exact `int`/`fractions.Fraction` Oracle — ZERO Floats in Proofs!)
1. **Exact 3D Thick-Plate Rosenthal Moving Heat-Source Centerline & Cooling-Rate Laws:**
   - Exact rationalized centerline Rosenthal temperature rise behind a moving point source of net power $Q = \eta P$ at speed $v$ along trailing distance $r = -\xi > 0$ (where the exponential factor $\exp\left(-\frac{v(r+\xi)}{2\alpha}\right) = \exp(0) = 1$ cancels IDENTICALLY!!):
     $T(r) - T_0 = \frac{\eta P}{2\pi k r}$ — EXACT rational hyperbolic decay along the weld centerline!
   - Exact **Adams / Rosenthal Centerline Cooling Rate Theorem**: differentiating $T(t) - T_0 = \frac{\eta P}{2\pi k v t}$ eliminates $t$ to yield the exact rational cooling rate at any critical transformation temperature $T_c$ (e.g. $800^\circ\text{C} \to 500^\circ\text{C}$ steel $t_{8/5}$):
     $R_c = -\left.\frac{dT}{dt}\right|_{T_c} = \frac{2\pi k v}{\eta P} (T_c - T_0)^2$!
   - Prove exact **Preheating Quadratic Reduction Law**: raising preheat $T_0$ cuts cooling rate quadratically $(T_c - T_0)^2$, proving exact **Cold-Cracking / Martensite-Embrittlement Obstruction** when cooling rate exceeds critical steel $R_{\mathrm{mart}}$ (low heat input $\eta P / v$ or cold plate $T_0$ drives $R_c > R_{\mathrm{mart}}$, forcing brittle untempered martensite!).
   - Exact **Thick-Plate vs Thin-Plate (2D vs 3D) Crossover Thickness Certificate**: dimensionless thickness $\tau = h \sqrt{\frac{\rho c (T_c - T_0)}{H_{\mathrm{net}}}}$ proves exact error obstruction when applying 3D Rosenthal to thin sheet metal ($h \ll h_{\mathrm{crit}}$ overestimates cooling rate!).
2. **Exact LPBF Additive Manufacturing Volumetric Energy Density (`VED`) Process Window & Defect Boundaries:**
   - Exact volumetric energy density $E_v = \frac{P}{v \cdot h \cdot t}$ (power $P$, scan speed $v$, hatch spacing $h$, layer thickness $t$) and exact **Process-Window Defect Partition**:
     - Lack-of-Fusion (LoF) porosity obstruction ($E_v < E_{\mathrm{LoF}}$ or melt-pool overlap $W < h$ / depth $D < t$ leaves unmelted powder voids!),
     - Keyhole vapor-depression porosity obstruction (normalized enthalpy $\Delta H / h_s > \Delta H_{\mathrm{key}}$ traps vapor bubbles!),
     - Exact **Iso-VED Failure Counterexample Obstruction**: two parameter sets with IDENTICAL volumetric energy density $E_v$ (e.g., doubling both $P$ and $v$ while holding $h, t$ fixed) produce DIFFERENT melt-pool aspect ratios & cooling rates (`P/v` fixed, `P/sqrt(v)` increases by $\sqrt{2}$!), proving $E_v$ alone CANNOT certify defect-free builds!
3. **Exact `binary32` Thin-Wall Pre-Heat Margin Witness & Strict C11 + ASan/UBSan + Scalar / AVX2 / AVX-512F Engine:**
   - Demonstrate exact `binary32` misclassification at the martensite cooling-rate / lack-of-fusion boundary vs exact cleared-denominator rational inequalities.
   - Implement exact scaled-integer Rosenthal centerline cooling rate, $t_{8/5}$ window check, LPBF VED + melt-pool overlap & normalized-enthalpy regime classifiers in strict C11 with Scalar (`-fno-tree-vectorize`), AVX2, and AVX-512F paths.
   - Prove **0 differing bits** across Scalar, AVX2, and AVX-512F over thousands of weld/LPBF parameter schedules, kill `100%` of injected Python and native mutations, and benchmark 7-trial CPU-time medians (`OMP_NUM_THREADS=1`).

## Mandatory Build, Audit & Publishing Hygiene
- `Makefile` with `make check` running: exact Python certificate generator + verifier in all 3 strict modes (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`), `SHA256SUMS` byte-exact regeneration check, strict C11 + ASan + UBSan build & bit-exact SIMD + mutation suite, and 7-trial benchmark.
- Clean `README.md` (natural British technical prose, **0 internal IDs**, **0 host paths**, **0 model/vendor/CLI names**, `WEIGHTS=0`, Apache-2.0 `LICENSE`).
- Push clean `main` to `aska-physical/welding-rosenthal-heat-affected-zone-certs`, verify in a fresh anonymous `/tmp` clone (`make check` with `OMP_NUM_THREADS=1`), remove `/tmp` clone, and pass `aletheia audit-check` cleanly (`0` bare assertions, `0` warnings, `0` `__pycache__`, `0` leaks).
- Write a `<=20`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W13L_WELDING_ROSENTHAL_HEAT_AFFECTED_ZONE_CERTS_DEC11.md` with repo URL, remote SHA, exact theorem/counterexample counts, mutation kill counts, SIMD speedups, and `audit-check` verdict.
