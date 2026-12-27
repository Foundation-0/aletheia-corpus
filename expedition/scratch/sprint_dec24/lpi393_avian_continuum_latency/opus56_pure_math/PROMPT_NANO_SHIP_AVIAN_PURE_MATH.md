Ship the audited 160-theorem collective synchronisation pure-mathematics operator map as a clean pull request to `Foundation-0/continuum`.

## Source Deliverable (DO NOT MODIFY SOURCE FILES)
- Source directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi393_avian_continuum_latency/opus56_pure_math/deliverable`
- Target repository: `Foundation-0/continuum`
- Target branch: `study/collective-synchronisation-operator-map`
- Target path inside repo: `studies/collective-synchronisation-operator-map/`
- Expected receipt file (write when done): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi393_avian_continuum_latency/opus56_pure_math/NANO_SHIP_AVIAN_PURE_MATH_RECEIPT.md`

## Mandatory Steps (Execute Carefully)
1. **Read the external prose skill first:** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` so the PR title and body strictly match the required voice, British spelling, concision, and formatting rules.
2. **Pre-flight source checksum check:** Run `(cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi393_avian_continuum_latency/opus56_pure_math/deliverable && sha256sum -c SHA256SUMS)` and confirm `11/11 OK`. Do NOT modify any file inside `deliverable/`.
3. **Fresh isolated clone on SSD (NOT `/tmp`):**
   - `rm -rf [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_avian_pure_math && mkdir -p [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_avian_pure_math`
   - `gh repo clone Foundation-0/continuum [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_avian_pure_math/repo -- --depth 1`
   - Check `git branch -r` and `gh pr list --repo Foundation-0/continuum --state open` to confirm no PR already exists for `studies/collective-synchronisation-operator-map/`. Inspect `studies/` and `.github/workflows/` briefly so your layout fits repo conventions cleanly.
4. **Stage files cleanly on branch `study/collective-synchronisation-operator-map`:**
   - `git checkout -b study/collective-synchronisation-operator-map`
   - `mkdir -p studies/collective-synchronisation-operator-map`
   - Copy all 11 files listed in `SHA256SUMS` PLUS `SHA256SUMS` itself (12 files total) into `studies/collective-synchronisation-operator-map/` preserving `lean/` subdirectory. Confirm ZERO `.lake/`, `__pycache__/`, `.pyc`, or temporary files are staged!
   - Verify `(cd studies/collective-synchronisation-operator-map && sha256sum -c SHA256SUMS)` gives `11/11 OK`.
   - Verify prose gate on copied docs: `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py studies/collective-synchronisation-operator-map/README.md studies/collective-synchronisation-operator-map/FINDINGS.md studies/collective-synchronisation-operator-map/PURE_MATH_OPERATOR_MAP.md --dupes --strict` (confirm `0` failures).
5. **Draft & gate the PR body:**
   - Write to `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_avian_pure_math/PR_BODY.md`.
   - Ground strictly in `deliverable/FINDINGS.md`, `deliverable/README.md`, and `deliverable/PURE_MATH_OPERATOR_MAP.md`:
     - Formalises 160 named Lean 4 theorems (`AvianSync` namespace, Mathlib) mapping exact operators, safe parameter regions, and sharp obstructions for inertial-spin collective synchronisation:
       - Invariants and Lie-Poisson split on `se(3)` plus positive-semidefinite friction (symmetric-Hessian friction cannot generate rotation: `v x b = -M H v` for all `v` forces `b = 0`).
       - Damping and step-size limits: modes oscillate iff `lambda > eta^2 / (4 J chi)` (free-segment critical length `L < 2 pi sqrt(J chi) / eta`); optimal worst-case relaxation at `eta = 2 sqrt(chi J lambda_1)`; centred friction decays iff `0 < dt^2 (J/chi) lambda < 4` for all `eta > 0`, whereas one-sided friction shrinks the ceiling to `4 - 2 eta dt / chi`.
       - Delay and directed graphs: feedback delay stable iff `tau < arctan(eta / (chi omega_c)) / omega_c` (`tau < eta / K` sufficient; zero friction fails for any `tau > 0`); directed complex Laplacian eigenvalue `mu` stable iff `J chi (Im mu)^2 < eta^2 Re mu`; 5-point directed nearest-neighbour graph already produces a non-real eigenvalue and diverges at zero friction; total spin is conserved iff weights are symmetric (`0, 2, 3` breaks conservation; union graph restores it yet `0, 1, 10, 11` can disconnect).
       - Kernels, far field, and schedules: normalised 1D kernel is a loxodromic one-parameter subgroup `(-kappa, k)`; spherical kernel has full rank on every pair of `N`-point sets; `1/r` far-field order-`p` multipole remainder is at most `rho^(p+1)/(1-rho)` (sharp on aligned points); wavefront never trails a barrier, and under an odd-`M` rotating slow stage a barrier loses at least `(b-a)((M-1)q - M)` over `M q` waves.
     - Verification & honesty: 160/160 named theorems use at most `propext`, `Classical.choice`, and `Quot.sound` (3 axiom-free, zero `sorry`, zero custom axioms); full transitive closure of 46,366 declarations replayed into an empty kernel (`leanchecker --from-export`) with second-checker agreement; 49/49 Python oracle checks pass and 35/35 negative controls rejected across 3-mode parity (`-I -B`, `-I -O -B`, `-I -B -W error`); `11/11` `SHA256SUMS` OK. Explicitly notes classical N0 novelty and Section 9 unproven limits (well-posedness, screened kernels, expansion-construction cost).
   - Strict hygiene: ZERO internal IDs (`LPI-`, `SOP-`, `Track S`, `CS-`, `EXP-Q`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`, `Stage 1`, `Stage 2`), ZERO `/home/` paths or usernames, ZERO em-dashes (U+2014), ZERO model/vendor/CLI names.
   - End the PR body with `> Automated posting by agentic team with human oversight.` as its final line.
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_avian_pure_math/PR_BODY.md --dupes --strict` until `0` failures and `0` warnings!
6. **Commit, push, open PR, and verify live read-back + CI:**
   - Commit with a clean conventional message, push `origin study/collective-synchronisation-operator-map`, and create PR against `main` via `gh pr create --repo Foundation-0/continuum --base main --head study/collective-synchronisation-operator-map --title "<clean title>" --body-file [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_avian_pure_math/PR_BODY.md`.
   - Read back the live PR body and verify with `verify_apros_gate.py --dupes --strict` (`0` failures).
   - Check `gh pr checks <num> --repo Foundation-0/continuum` (wait up to ~120s for fast checks; do not hang).
   - Remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_avian_pure_math`.
   - Re-confirm source deliverable `11/11 OK`.
7. **Write Receipt:** Write a crisp (`<=35` lines) receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi393_avian_continuum_latency/opus56_pure_math/NANO_SHIP_AVIAN_PURE_MATH_RECEIPT.md` with PR URL, PR number, commit SHA, branch, `SHA256SUMS` status, local + live `apros` gate result, and CI status.

## Strict Safety Rules
- NEVER run `pkill` or `killall`.
- NEVER run `leanchecker --help`.
- NEVER modify anything inside `deliverable/`.
