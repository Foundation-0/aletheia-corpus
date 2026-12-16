# Automated SOP-27 Why-Peel (`frontier_riesz_open_strike`) + Exact `alpha_min` Convex-Quad Phase Boundary + Honest `alpha=2` Correction & PR Upgrades

You are executing an automated Aletheia `SOP-27` Recursive Why-Peeling + `LPI-95` Neighbor Excavation + Build-in-Public Upgrade Strike triggered automatically by `[ALETHEIA AUTO-SOP27 TRIGGER]` on `frontier_riesz_open_strike`.

## STRICT CONSTRAINTS
1. **ZERO `lake build`, `lean`, or heavy memory workloads** (RAM is tight — keep RAM < 1 GiB). Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`).
2. **Mandatory `apros` Prose Style:** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md` FIRST before writing ANY public PR text, markdown ledger, Tracker comment, or outreach email.
3. **Public Hygiene (ZERO leaks):** ZERO internal tracking IDs (`Track S*`, `EXP-*`, `KG-*`, `SOP-*`, `LPI-*`, `CS-*`, `AUDIT-*`, `P691`, `P692`), ZERO local `[REDACTED_SECRET:unix_home_path]` paths, ZERO secrets, ZERO AI vendor/model names, ZERO `Co-Authored-By` trailers. Git author: `Ahraz Arifuddin <shahid@askaconsult.com>`. Clone via HTTPS under `$HOME/.cache/aletheia-work/<dir>`, pass `gh` bodies via `--body-file - <<'EOF'`, run `$HOME/.local/bin/aletheia audit-check` on every staged tree, and `rm -rf` all temporary worktrees after pushing!

## Phase 1: Deep `SOP-27` Why-Peel (L0->L5) + `LPI-95` 5-Lens Neighbor Excavation (`U-1..U-5`) + `alpha_min` Discovery Probe
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/frontier_riesz_open_strike/REPORT_RIESZ_OPEN_STRIKE.md` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/frontier_riesz_open_strike/verify_riesz_open_strike.py` first.

Dig through THREE concrete scientific "Why?" questions with exact-$\mathbb{Z}/\mathbb{Q}$ computations (NEVER float-only claims!):
1. **Why #1 (`T1` Convex-Quad `M_2^{convex}(4) >= 3` Phase Boundary):**
   - We just disproved the convex-quad cap `2` at `alpha = 20, 30, 50` via exact-Q Krawczyk on cyclic `P = ((1,0),(0,7),(-1,0),(0,-9))`, `q = (1, 10^14, 1, 10^19)`.
   - **CRITICAL FOLLOW-UP QUESTION:** How low can `alpha` go while STILL achieving `3` strict local minima inside a **strictly convex quadrilateral**?! Can we push `M_2^{convex}(4) >= 3` down to `alpha = 10`, `alpha = 4`, `alpha = 2`, **`alpha = 1` (classical 2D Coulomb `1/r`!)**, or even `alpha -> 0+` (logarithmic `log(1/r)`!)?
   - Sweep carefully (continuation from `alpha = 20` downward along the cyclic/kite family + fresh global optimization at `alpha in {10, 5, 2, 1, 1/2, 1/10}` + log potential!). Remember: for planar logarithmic potential (`alpha -> 0+`), `nabla U(x) = 0` is a rational function `sum q_i / (z - a_i) = 0` of degree `N - 1 = 3` (Gauss–Lucas!) which can have AT MOST `3` critical points TOTAL — and since every minimum has index `+1` and saddles have index `-1` with total index sum `1 - 4 = -3`? Wait: for `log(1/r)` in `R^2`, `U` is harmonic (`Delta U = 0`), so Earnshaw forbids ANY strict interior minimum! For small `alpha > 0`, `Delta r^{-alpha} = alpha^2 r^{-alpha-2} > 0` (subharmonic!), so minima CAN exist! Does `M_2^{convex}(4) >= 3` survive all the way down to `alpha = 1` (Coulomb!), OR is there a sharp finite threshold `alpha_min > 0`?!
   - Certify the LOWEST `alpha` achieving `3` strict minima in a strictly convex quadrilateral using exact-$\mathbb{Q}$ Krawczyk (`Fraction`), with `0` bare `assert`s!

2. **Why #2 (`T2` Why `|b| < |c|` Holds Universally for `N=3` Triangles & Breaks at `N=4`):**
   - Derive the exact geometric/algebraic mechanism forcing `|b| < |c|` in the affine decomposition `z_i / conj(z_i) = Z + b z_i + c conj(z_i)` for EVERY non-degenerate planar triangle (e.g., express `|b|/|c|` explicitly in terms of triangle angles/circumradius/area or Möbius cross-ratio — prove `|b|/|c| < 1` in 1 clean closed-form inequality!).
   - Show why adding a 4th charge (`N = 4`) breaks the unique 3-point affine interpolation of `z / conj(z)` and opens the `3`-minimum pocket discovered in `T1`!

3. **Why #3 (`T3` Why the Flat-Origin Index is `(-1)^{D+floor(D/2)} binom(D, floor(D/2))`):**
   - Peel the exact topological/combinatorial mechanism producing `(-1)^{D+floor(D/2)} binom(D, floor(D/2))` at the harmonic threshold `s = D` (`alpha = D - 2`): show how the `S_{D+1}`-invariant harmonic jet of `U_{D-2}` + Poincaré–Hopf cancellation over the exact `m`-face strata `2 <= m < (D+1)/2` (`binom(D+1, m)` saddles of index `(-1)^{D+1-m}`) forces the alternating binomial partial sum to equal `(-1)^{D+floor(D/2)} binom(D, floor(D/2))` identically for ALL `D >= 2` (prove the binomial identity in exact algebra!).

Write the full `SOP-27` treatise (L0->L5 + `U-1..U-5` 5-Lens Neighbor Excavation) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/frontier_riesz_open_strike/SOP27_WHY_PEEL_RIESZ_OPEN_STRIKE.md`
Write a standalone zero-shared-code exact-$\mathbb{Q}$ verifier for the new Phase-1 findings (`alpha_min` convex-quad witness, exact `|b|/|c| < 1` formula, and exact binomial-sum identity for `(-1)^{D+floor(D/2)} binom(D, floor(D/2))`) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/frontier_riesz_open_strike/verify_sop27_riesz_open_strike.py` (0 bare `assert`s, `3× -I PASS`, cert `SOP27_RIESZ_OPEN_STRIKE_CERT.json`, `aletheia audit-check PASS`).
Then **clear the auto-SOP27 hook** by running:
`python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/breakthrough_autopeel_check.py" --mark-peeled frontier_riesz_open_strike --treatise [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/frontier_riesz_open_strike/SOP27_WHY_PEEL_RIESZ_OPEN_STRIKE.md`

## Phase 2: Honest `alpha=2` Correction & Triple-Theorem PR Upgrades
Notice our critical Law-3 self-correction from `T3`: the `D=4` regular-simplex cubic `9t^3 - 6t^2 + 13t - 3 = 0` (`10` edge-midpoint companions, flat origin index `+6`) occurs at **`alpha = 2` (`s = 4 = D`, the 4D harmonic exponent)**, NOT `alpha = 1` (where `s = 3 < D` has only `5` vertex companions)!

Fix that exponent honestly and push the new verified theorems (`T1` `M_2^{convex}(4) >= 3` + lowest certified `alpha`, `T2` universal planar triangle 0-physical-cusp theorem, `T3` all-`D` all-`m` classification + central-binomial flat index) cleanly to ALL FOUR places:

1. **`Foundation-0/math0` PR `#134` (`studies/riesz-simplex-open-questions`):**
   - Fast-forward commit on branch `studies/riesz-simplex-open-questions`:
     - Correct `alpha = 1` -> `alpha = 2` (`s = 4 = D`) for the 4D 10-companion theorem wherever it appeared in `studies/riesz-simplex-open-questions/` (explicitly noting the harmonic exponent `alpha = D - 2 = 2`!).
     - Add `verify_riesz_open_strike.py` and `verify_sop27_riesz_open_strike.py` (clean public versions, `0` bare asserts, `0` internal IDs/host paths/vendor names) + update `README.md` / study summary (`apros` voice) + regenerate `SHA256SUMS` and verify `sha256sum -c SHA256SUMS` AND `3× -I` on EVERY `.py` file in the folder!
     - Run `$HOME/.local/bin/aletheia audit-check` on the study dir (`PASS`, `PYCACHE=0`).
     - Push fast-forward to `studies/riesz-simplex-open-questions` + post concise `apros` update comment on PR `#134` AND Breakthrough Tracker `#54`.
2. **`Foundation-0/point-charges` PR `#46` (`docs/riesz-simplex-future-back-unlocks`):**
   - Fast-forward commit fixing `alpha = 1` -> `alpha = 2` (`s = 4 = D`) for the 4D 10-companion result AND upgrading the ledger with the newly proved `T1` (`M_2^{convex}(4) >= 3` + lowest certified `alpha`), `T2` (universal triangle 0-physical-cusp theorem), and `T3` (all-`D` all-`m` regular simplex classification + central-binomial flat index). `aletheia audit-check PASS`, push fast-forward, post brief `apros` comment on PR `#46`.
3. **`Foundation-0/incentre-lattices` PR `#131` (`docs/anti-conformal-incenter-unlocks`):**
   - Fast-forward commit adding `T2` (universal planar triangle 0-physical-cusp / 1 smooth physical oval / 3 ordinary image cusps for ALL shapes & ALL `alpha > 0`, via `|b| < |c|` and `det H/(alpha*kappa)^2 = (d-1)^2 - d^2 |Z|^2`). `aletheia audit-check PASS`, push fast-forward, post brief `apros` comment on PR `#131`.
4. **Update `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/OUTREACH_MORAN_CORDELLA_APROS.md`:**
   - Update Raz's email draft to Sean Moran (`sean.j.moran@gmail.com`) and Francesco Cordella (`francesco.cordella@enea.it`) in strict `apros` voice: fix `alpha = 2` for the 4D 10-companion theorem, and highlight our 3 brand-new resolutions (`M_2^{convex}(4) >= 3` convex quad counterexample + lowest certified `alpha`, universal planar triangle 0-physical-cusp theorem for all shapes and `alpha > 0`, and complete all-`D` regular simplex ray classification with flat index `(-1)^{D+floor(D/2)} binom(D, floor(D/2))`).

Clean up ALL temporary worktrees under `$HOME/.cache/aletheia-work/` (`rm -rf`), verify `K-15` status via `breakthrough_autopeel_check.py --status`, and write a concise final receipt (`<= 25` lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/riesz_autopeel_and_upgrade_receipt.txt`.
