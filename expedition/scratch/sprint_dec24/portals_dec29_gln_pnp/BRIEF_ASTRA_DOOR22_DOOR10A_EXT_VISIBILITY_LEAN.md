# Door 22 — Pure-`Init` Lean Formalization of Four-Tier `Ext` Visibility, Bruhat-Tits Half-Ray/Horoball Dichotomy & Kempf-Ness Inversion (Door 10A -> Zero-Sorry Lean 4.37.1)

**Role:** Frontier Lean formalization (`gpt-6.3-astra xhigh`, Lean Pool 2/2; GPU is IDLE — ZERO GPU commands!).
**Target Toolchain:** `leanprover/lean4:v4.37.1` (matching `Foundation-0/math0` PR `#452`, pure `Init` ONLY — ZERO Mathlib, ZERO external deps, ZERO `sorry`, ZERO custom `axiom`, ZERO `native_decide`, ZERO `unsafe`, `-DwarningAsError=true`, `leanchecker --fresh RC=0`).
**Scope:** Pure mathematics only.

## Verified Mathematical Source (Read Bounded Slices)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door10a_ext_blindness_cure/DOOR10A_EXT_BLINDNESS_CURE_OR_NOGO_REPORT.md` (412/412 exact-`Q` checks PASS, R4 3/3)
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door10a_ext_blindness_cure/Door10aExtBlindness.lean` (uncompiled blueprint — use ONLY as structural inspiration; rewrite completely cleanly in standalone pure-`Init` Lean!)
3. Optionally check `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door15_biextension_derived_shtuka/DOOR15_BIEXTENSION_HEIGHTS_AND_DERIVED_SHTUKA_REPORT.md` (specifically §1 3-step PGL_3 cut-off Weyl sector `x >= -alpha, y >= -beta, x + y >= -min(nu, alpha+beta)` and §3 `DS1-DS5` independence!).

## Core Theorems to Formalize in Pure-`Init` Lean 4.37.1 (Zero-Sorry, Zero-Custom-Axiom!)

Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door22_ext_visibility_lean/`

Create standalone Lake project (`lean-toolchain` = `leanprover/lean4:v4.37.1`, `lakefile.toml` with `warningAsError = true`, namespace `ShtukaExtVisibility`, ZERO internal IDs like `Door *`/`LPI-*`/`SOP-*` in code comments so it is 100% ready for `Foundation-0/math0`!) proving ALL FIVE pillars cleanly:

1. **Tier 0 & Tier 1 — Exact Trace Blindness & The One-Bit Parabolic Theorem (`ShtukaExtVisibility/ParabolicOneBit.lean`):**
   - For upper-triangular `2x2` extensions `[[a, c], [0, d]]` over any commutative ring / `Q` (`Int`/`Rat` exact arithmetic):
     - Characteristic polynomial & trace are completely blind to `c` (Tier 0 = `0` bits).
     - The generated image algebra `A` (with non-scalar diagonal `a != d`) distinguishes `c = 0` (diagonal subalgebra, dimension `2`) from `c != 0` (full upper-triangular Borel `P_{1,1}`, dimension `3`), and ANY two nonzero extensions `c_1, c_2 != 0` generate the EXACT SAME image algebra up to diagonal conjugation `diag(c_1/c_2, 1)` (the **One-Bit Theorem**: Tier 1 recovers exactly 1 bit, `c = 0` vs `c != 0`, and ZERO continuous/height modulus!).
     - Block-parabolic generalization `P_{r,s}`: the strict upper-right block is the exact trace radical (`tr(XY) = 0` for all `Y`), proving `Ext^1` blindness of trace-dual Frobenius lattices.
2. **Tier 2 — Exact Bruhat-Tits Apartment Half-Ray vs. Horoball Dichotomy (`ShtukaExtVisibility/BruhatTitsApex.lean`):**
   - Formalize the discrete valuation apartment model (`Z`-indexed homothety classes of rank-2 lattices `L_k = Z_l e_1 + l^k Z_l e_2` on the `PGL_2` apartment line):
     - **With non-trivial torus action (`chi != 1`):** `Fix(H)` for extension class `c` with valuation `v_l(c) = -k_0` is the exact half-ray `{k in Z : k >= k_0}` with a **UNIQUE canonical apex** `k_0 = -v_l(c)`.
     - **Pure unipotent (`chi = 1`):** `Fix(H)` is a horoball / symmetric interval with **`l^{floor(R/2)}` apices** (explicit multiplicity collapse / non-uniqueness without torus rigidity!).
     - **Global scale-ratio theorem (`NG-3`):** Across all finite primes `l`, changing global generator scaling `c -> lambda * c` shifts every apex `k_0(l) -> k_0(l) - v_l(lambda)`; for `P = n * P_0`, the ratio of squared apex scales recovers `n^2 = h_hat(P)/h_hat(P_0)` while the Artin-Whaples sum of finite valuations plus archimedean `log|c|_infty` cancels identically to `0` (connecting directly to Door 15's certified product-formula obstruction!).
3. **3-Step `PGL_3` Cut-Off Weyl Sector & Corner Multiplicity (`ShtukaExtVisibility/BiextensionSector.lean`):**
   - Formalize the exact `Z^2` apartment lattice inequality system from Door 15 §1:
     `S(alpha, beta, nu) = {(x, y) in Z^2 : x >= -alpha, y >= -beta, x + y >= -min(nu, alpha + beta)}`
   - Prove the 4 exact geometric regimes:
     - No genuine corner (`nu >= alpha + beta`): **unique minimal vertex** `(-alpha, -beta)`.
     - Genuine corner (`nu < alpha + beta`, `tau = alpha + beta - nu > 0`): minimal boundary edge `{(-alpha + t, -nu + alpha - t) : 0 <= t <= tau}` has **exact cardinality `tau + 1`**, and uniqueness fails whenever `tau >= 1` (plus exact parity theorem for midpoint integrality: midpoint is integral iff `tau` is even, missing when `tau` is odd!).
4. **Archimedean vs. Non-Archimedean Kempf-Ness Inversion (`ShtukaExtVisibility/KempfNessInversion.lean`):**
   - Formalize the exact rational/algebraic Kempf-Ness norm squared `N(t) = a^2 + d^2 + t^2 c^2` (under conjugation by `diag(t, 1)`, `t > 0` in `Q_{>0}`):
     - If `c = 0` (split): infimum `a^2 + d^2` is **ATTAINED** at every `t > 0`.
     - If `c != 0` (non-split): `N(t) > a^2 + d^2` strictly for EVERY `t > 0`, yet `inf_{t > 0} N(t) = a^2 + d^2` (proved via explicit `t = eps / (|c| + 1)` over `Q_{>0}`!) — **unattained infimum** whose escape limit (`t -> 0+`) completely erases `c`!
     - Contrast directly with the non-Archimedean discrete valuation apex `k_0 = -v_l(c)` which IS attained uniquely iff `c != 0` and unattained (`k -> -infty`) iff `c = 0` — **EXACT ARCHIMEDEAN <-> L-ADIC INVERSION THEOREM**!
5. **Independent 5-Axiom `DerivedShtukaOf` Finite Model Certification (`ShtukaExtVisibility/DerivedShtukaModels.lean`):**
   - Formalize finite-model realizations of the 5 axioms `DS1-DS5` and prove **pairwise independence** in pure-`Init` Lean (constructing explicit finite witnesses where 4 axioms hold and the 5th fails, plus a Kummer witness satisfying `DS1-DS5` where trace-rigidity `ShtukaOf` fails!).

## Verification & Deliverables (in `door22_ext_visibility_lean/`)
1. Run `lake build` on `leanprover/lean4:v4.37.1` with `warningAsError = true` (`RC=0`, ZERO warnings, ZERO `sorry`).
2. Run `lake env $HOME/.local/bin/leanchecker --fresh` on EVERY module (`RC=0`).
3. Run an `AxiomAudit.lean` check verifying ONLY standard axioms (`propext`, `Quot.sound`, `Classical.choice` max; ZERO custom axioms, ZERO `sorryAx`, ZERO `native_decide`, ZERO `unsafe`).
4. Verify zero internal IDs (`Door *`, `LPI-*`, `SOP-*`, `CS-*`) and zero host paths in all `.lean` files.
5. Generate `SHA256SUMS` and write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door22_ext_visibility_lean/DOOR22_EXT_VISIBILITY_LEAN_REPORT.md` with exact theorem counts, `leanchecker --fresh` exit codes, and axiom audit receipts.
