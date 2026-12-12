# Wave 3Q · `aska-physical/cfrp-masts` Exact Kink-Band, SP-8007 Shell-Buckling & Deployable Clearance Envelope Certifier

You are working in `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3q-cfrp-masts` (clone `https://github.com/aska-physical/cfrp-masts.git` locally; create clean local branch `feat/mast-buckling-envelope-cert`; NO pushes, NO PRs, NO Lean/Lake builds, NO GPU, NO paid APIs). Keep peak RSS < 200 MiB and run strictly CPU-only (`CUDA_VISIBLE_DEVICES=""`).

## Step 0 — Full-Branch & Open-Issue Excavation (`SOP-9`, Anti-Duplication)
1. Clone `https://github.com/aska-physical/cfrp-masts.git` (fetching ALL remote branches).
2. Inspect `main`, ALL non-`main` branches (`fix/kink-band-and-sp8007-shell-buckling-limits`, `studies/fcc-end-tube-clearance`), any PRs, and open issues `#1`, `#2` (read-only via `gh issue view` / `gh pr list` / `git log`).
3. Ensure your commit sits cleanly on `main` **without duplicating already-merged branches**, directly closing or advancing the deepest remaining uncertified mathematical/engineering gap in issues `#1`/`#2` (e.g. exact multi-mode buckling-interaction envelope: global Euler column buckling × local NASA SP-8007 knockdown shell buckling × Budiansky–Fleck compressive kink-band failure × deployable end-tube/joint clearance & imperfection-sensitivity transitions!).

## Scientific & Engineering Mission
Build a publication-grade, exact-rational (`fractions.Fraction` / `int`) + standalone GCC C11 (`-O3 -Wall -Wextra -Werror` + ASan/UBSan clean) **Exact CFRP Deployable Mast Multi-Mode Buckling & Clearance Envelope Certifier**:

1. **Exact Multi-Mode Structural Envelope Core ($\mathbb{Q}$-exact, zero floating-point drift):**
   - Formalize exact rational bounds and sharp mode-crossover laws across the governing failure modes of thin-walled deployable CFRP tubular masts:
     - Global Euler / Timoshenko column buckling ($P_{\mathrm{Euler}}$, shear-flexibility knockdown),
     - Local cylindrical shell buckling with outward-certified rational enclosures for NASA SP-8007 knockdown factor $\gamma(R/t)$,
     - Fiber-microbuckling / Budiansky–Fleck kink-band compressive stress limit ($\sigma_c \approx G_m / (\phi_0 + \gamma_Y)$ with exact imperfection sensitivity),
     - Deployable joint / end-tube geometric clearance & bending-ovalization Brazier collapse threshold!
   - Certify exact **mode-crossover boundaries** (e.g. critical $R/t$, slenderness $L/R$, and misalignment $\phi_0$ where failure transitions abruptly from Euler → SP-8007 shell buckling → kink-band or Brazier ovalization, with exact minimal counterexamples showing where single-mode checking falsely certifies an unsafe mast!).
2. **Zero-Shared-Code Independent C11 Exact-Integer Verifier (`c/mast_cert_verify.c`):**
   - Independent C11 verifier using checked `__int128` exact rational arithmetic (explicitly rejecting overflow!) that replays exported multi-mode mast envelope certificates (verifying every conservative outward enclosure, failure-mode dominance inequality, clearance margin, and mode-crossover witness), compiled clean with `-O3 -Wall -Wextra -Werror` and `-fsanitize=address,undefined`!
3. **`SOP-27` Recursive "Why?" Peel (Compact Section in Study Doc):**
   - Include a tight, zero-metaphysics Layer 1 → Bedrock note explaining *why* the dimensionless mode-crossover curve $(R/t, L/R, \phi_0)$ exhibits its exact algebraic scaling exponents (bending vs membrane vs shear-kink energy balance!).
4. **Clean Public Hygiene:**
   - Zero internal IDs (`Wave 3Q`, `Astra`, `SOP-*`, `CS-*`, `LPI-*`, `[REDACTED_SECRET:unix_home_path]`) anywhere in tracked repository files so the branch is immediately ready for an `apros`-vetted public PR to `aska-physical/cfrp-masts`!

## Verification Rigor (Mandatory)
- Zero bare `assert`s in all added Python files (`if not ...: raise ...`).
- All existing `main` tests must continue to pass!
- `3x` isolated Python parity (`-I -B`, `-I -O -B`, `-I -B -W error`) byte-identical stdout!
- R5 mutation suite: `>= 30` distinct mutants (Euler/shell/kink-band sign flip, knocked-down vs classical shell swap, inward rounding flip, clearance violation, zero-thickness/overflow edge case) — `100%` killed by BOTH Python and independent C11 verifier!
- Commit cleanly on local branch `feat/mast-buckling-envelope-cert` in `[REDACTED_SECRET:unix_home_path]/Projects/astra-w3q-cfrp-masts`, generate `SHA256SUMS` (`sha256sum -c SHA256SUMS`), and write a crisp `<=35`-line executive receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_W3Q_CFRP_MASTS_DEC11.md`.
