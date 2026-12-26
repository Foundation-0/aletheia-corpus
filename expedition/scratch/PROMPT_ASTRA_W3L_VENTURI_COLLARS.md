# Wave 3L · `aska-physical/venturi-collars` Exact Cascaded-Choke & Venturi Energy-Harvesting Operating-Envelope Certifier

You are working in `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3l-venturi-collars` (clone `https://github.com/aska-physical/venturi-collars.git` locally; create clean local branch `feat/venturi-envelope-cert`; NO pushes, NO PRs, NO Lean/Lake builds, NO GPU, NO paid APIs). Keep peak RSS < 250 MiB and run strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`).

## Step 0 — Full-Branch & Open-Issue Excavation (`SOP-9`, Anti-Duplication)
1. Clone `https://github.com/aska-physical/venturi-collars.git` (fetching all remote branches).
2. Inspect `main`, ALL non-`main` branches (`feat/venturi-physical-operators`, `studies/cascaded-choke-and-cycle-ventilation-audit`), open PR `#7`, and open issues `#1`, `#2`, `#4` (read-only via `gh issue view` / `gh pr view` or `git log`).
3. Ensure your commit builds cleanly on `main` **without duplicating PR `#7` or any existing branch**, targeting the deepest remaining uncertified mathematical/engineering gap in issues `#1`, `#2`, `#4` (or an orthogonal exact-rational + C11 operating-envelope certification engine that complements `main` cleanly!).

## Scientific & Engineering Mission
Build a publication-grade, exact-rational (`fractions.Fraction` / `int`) + standalone GCC C11 (`-O3 -Wall -Wextra -Werror` + ASan/UBSan clean) **Exact Venturi-Collar & Cascaded-Choke Thermodynamic/Hydraulic Operating-Envelope Certifier**:

1. **Exact Conservation & Choke-Boundary Core ($\mathbb{Q}$-exact, zero floating-point drift):**
   - Formalize exact rational invariants for Venturi contraction / expansion / diffuser recovery & cascaded duct networks: mass continuity ($\rho_1 A_1 v_1 = \rho_2 A_2 v_2$), Bernoulli + exact head-loss / Borda–Carnot diffuser dissipation bounds ($\Delta p_{\mathrm{loss}} = \frac{1}{2} \rho (v_2 - v_3)^2 + K_{\mathrm{fric}} \frac{1}{2}\rho v^2$), exact Betz / ducted-turbine pressure-drop extraction limits ($P_{\mathrm{ext}} = Q \Delta p_{\mathrm{turb}}$ subject to strict duct static-pressure headroom / fan-stall safety budget!), and exact **cascaded-choke / back-pressure collapse** obstructions (proving exact algebraic thresholds where adding a second collar or raising extraction coefficient $\alpha$ stalls upstream ventilation flow below code-minimum ACH!).
   - Provide exact rational interval certification (outward-rounded enclosures for any nonlinear power / square-root / compressibility term using exact integer bounds, zero unverified floats!).
2. **Exact Minimal Counterexamples & Sharp Boundary Witnesses:**
   - Construct and verify exact rational counterexample families where naive single-collar superposition violates duct static-pressure headroom, triggers cascaded choke, or overestimates harvestable power by ignoring diffuser-recovery coupling — plus sharp optimal operating points $(A_2/A_1, \alpha_{\mathrm{turb}})$ maximizing safe extracted power under strict fan-headroom and noise/velocity constraints!
3. **Zero-Shared-Code Independent C11 Exact-Integer Verifier (`c/venturi_cert_verify.c`):**
   - Independent C11 verifier using checked `__int128` exact rational arithmetic (rejecting overflow!) that replays exported JSON/text operating-envelope certificates (continuity, pressure-budget headroom, diffuser dissipation inequality, safe extraction power enclosure, and choke-margin witnesses), compiled clean with `-O3 -Wall -Wextra -Werror` and `-fsanitize=address,undefined`!
4. **Clean Public Hygiene:**
   - Zero internal IDs (`Wave 3L`, `Astra`, `SOP-*`, `CS-*`, `[REDACTED_SECRET:unix_home_path]`) anywhere in tracked repository files so the branch is immediately ready for an `apros`-vetted public PR to `aska-physical/venturi-collars`!

## Verification Rigor (Mandatory)
- Zero bare `assert`s in all added Python files (`if not ...: raise ...`).
- All existing `main` tests must continue to pass!
- `3x` isolated Python parity (`-I -B`, `-I -O -B`, `-I -B -W error`) byte-identical stdout!
- R5 mutation suite: `>= 25` distinct mutants (mass-balance violation, inverted Borda–Carnot loss sign, dropped fan-headroom guard, cascaded-choke sign flip, overflow/zero-area edge case, boundary rounding flip) — `100%` killed by BOTH Python and independent C11 verifier!
- Commit cleanly on local branch `feat/venturi-envelope-cert` in `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3l-venturi-collars`, generate `SHA256SUMS` (`sha256sum -c SHA256SUMS`), and write a crisp `<=35`-line executive receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W3L_VENTURI_DEC11.md`.
