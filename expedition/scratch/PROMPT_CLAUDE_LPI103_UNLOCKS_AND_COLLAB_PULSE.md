ALETHEIA-SCOPE: systems

# Task: Target-Repo Future-Back Unlock Persistence PRs (3 Foundation-0 Pure-Math Repos) + Collaborator Repo Status Pulse

You are an autonomous documentation, software-engineering, and repository-hygiene specialist. This task is 100% pure mathematics documentation and GitHub systems maintenance.

## STRICT RULES
1. **ZERO `lake build` or heavy compilation** (host RAM is tight — do NOT invoke `lake`, `lean`, or `cargo`).
2. **Mandatory Prose Style (`apros`):** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md` FIRST and follow Raz's voice strictly for every README, `FUTURE_BACK_UNLOCKS.md`, PR body, and GitHub Breakthrough Tracker comment (direct, conceptually dense, British spelling where natural, no hype or boilerplate intros, honest scope/status).
3. **Public Hygiene (ZERO leaks):**
   - ZERO internal tracking codes or labels (`Track S*`, `EXP-*`, `KG-*`, `SOP-*`, `LPI-*`, `CS-*`, `AUDIT-*`, `P691`, `P692`, `#45xx`).
   - ZERO local `[REDACTED_SECRET:unix_home_path]` paths, secrets, AI vendor/model names, or `Co-Authored-By` trailers.
   - Author attribution if needed: `Ahraz Arifuddin <shahid@askaconsult.com>`.
   - Clone ONLY via HTTPS into `$HOME/.cache/aletheia-work/<dir>`, and `rm -rf` every temporary worktree after pushing!
   - Always pass PR/issue bodies via `--body-file - <<'EOF'`.
   - Always check `aletheia audit-check` (`$HOME/.local/bin/aletheia audit-check <path>`) on every file before committing.

## Part A: Persist Future-Back Unlocks (`FUTURE_BACK_UNLOCKS.md`) to 3 Canonical `Foundation-0` Repos
Read these primary source treatises on disk first:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_2612_22234/SOP27_WHY_PEEL_RIESZ_SIMPLEX.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_2612_22234/openq3_q5_probe/OPENQ3_Q5_REPORT.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_2612_21477/SOP27_WHY_PEEL_ISP_Q_I_AND_FEJER_RIESZ.md`

Check each target repo's default branch, open PRs, existing `FUTURE_BACK_UNLOCKS.md` (if any — append cleanly rather than overwriting!), and open Breakthrough Tracker issue:

1. **`Foundation-0/point-charges`** (branch `docs/riesz-simplex-future-back-unlocks`):
   - Create or update `FUTURE_BACK_UNLOCKS.md` capturing ALL verified exact-Q discoveries, exact algebraic identities, falsifications, open conjectures, and Lean 4 formalization targets from the Moran–Cordella (`arXiv:2612.22234`, `doi:10.5281/zenodo.25067638`) investigation (`Foundation-0/math0#134`):
     - Universal `(-1/3)`-convexity SOS via `(1+r)^2/(1+r) + (2-r)^2/(2-r) = 3` for all `r in (-1, 3/2)` and sharpened Lemma 6.1 `(1+r) E[y^2]`.
     - Tuned square/rhombus `2`-minima falsification of Open Q3 for every `alpha > 0, h > 0`, smooth Hölder `sup` vs Carathéodory `inf` Fiber-Deficit (`32.045 > 3.170`), and exact-Q Krawczyk proof that `N=5` planar Coulomb admits `5` strict minima (`M_2(5) >= 5 > N-1`; `Tri+center -> 3`, `Tet+center -> 4`, `N=7 -> 9`).
     - Contact-Normal Anti-Conformal Incenter Theorem (`d_p S_aniso(I)=0`, `d_pbar S_aniso(I)=-Omega/r_in`, `det DS_I = -1/r_in^2`), equilateral 0-physical-cusp cubic remainder `P d(3d-1)[3+d(1-z)]/H > 0`, and 3D distinct isotropic centre `lambda_0 = (sqrt(13)-3)/2 != sqrt(3)/(3+sqrt(3))` + Super-Harmonic No-Minimum Gap `alpha_crit > (D-2)/2`.
     - Flat tetrahedra `D_2d` cubic-jet wall (`120/120` non-regular flat tetrahedra have 3 companions) and 4D 10-companion theorem (`D=4, N=5, alpha=1`, `9t^3-6t^2+13t-3=0`, index `-1`, origin index `+6`).
     - Explicit next-strike roadmap: convex quadrilateral `M_2^{convex}(4)` bound, arbitrary-triangle universal 0-physical-cusp test, general-`D` regular simplex `k`-face companion law, and pure-`Init` Lean 4 formalization targets.
   - Open PR on `Foundation-0/point-charges` + post compact `apros` note on its Breakthrough Tracker issue (if one exists).

2. **`Foundation-0/incentre-lattices`** (branch `docs/anti-conformal-incenter-unlocks`):
   - Create or update `FUTURE_BACK_UNLOCKS.md` capturing the geometric/incenter half of the Moran–Cordella unlocks:
     - Universal incenter clearance `alpha^2 / [4(alpha+1)^2] > 0`.
     - Contact-Normal Anti-Conformal Incenter Theorem (`d_p S_aniso(I)=0`, `d_pbar S_aniso(I)=-Omega/r_in`, `det DS_I = -1/r_in^2`) proving the 3-cusped deltoid for every non-degenerate triangle as `alpha -> 0+`.
     - Higher-dimensional isotropy codimension `(D-2)(D+1)/2` breaking the 2D coincidence between the incenter and the isotropic centre in `D >= 3` (`lambda_0 = (sqrt(13)-3)/2` vs `sqrt(3)/(3+sqrt(3))`).
     - Exact next-strike targets (simplex incenter vs isotropic centre in `D >= 3`, Lean 4 algebraic formalization).
   - Open PR on `Foundation-0/incentre-lattices` + post compact `apros` note on its Breakthrough Tracker issue (if one exists).

3. **`Foundation-0/quotient-lp-bounds`** (branch `docs/tao-isp-kms-companion-unlocks`):
   - Create or update `FUTURE_BACK_UNLOCKS.md` capturing the pure-math matrix/polynomial/LP/Toeplitz unlocks from Terence Tao's Inverse Spectral Problem companion study (`arXiv:2612.21477v1`, `Foundation-0/math0#135`):
     - Pure-Q Companion-Block Shielding (`D_R = D_C`, eliminating `Q[i]` and real-space doubling; `D = 38` root-disk opt, `D = 42` strict `||Y_mid||_op < 1`).
     - Non-normal companion beat strictly below the normal/Hermitian KMS bound `W*(M, eps) = 2(U_M(x) - 1)` for all `M >= 4` (`W_comp^strict = 2r^M + (M/(M-1))^2 r^{M-2} + O(r^{M-3}) < 2r^M + 2r^{M-2}` iff `M >= 4`; `M=4, q=4: 131,552 < 131,591.99`; `M=6, q=10: -56,002,656` blocks below `W*`).
     - All-`M` KMS quadrinomial / Blaschke extremal `P_{M,t}(z) = t z^{M+2} - z^{M+1} - z + t = 0` (`C_M = 2`, discrete optimum `20,006`) and All-`M` Schur–Cohn odd-dimension wall (`D*_int(2M+1, eps) >= 2M+4`).
     - Explicit next-strike roadmap: testing whether non-normal Hessenberg/tridiagonal/comrade realizations break `C_M = 2`, odd-dimension sharpness for `n=3,5,7`, and pure-`Init` Lean 4 formalization targets (`PureQCompanionShielding.lean`, `BauerVertexM1.lean`, `SchurCohnOddWall.lean`).
   - Open PR on `Foundation-0/quotient-lp-bounds` + post compact `apros` note on its Breakthrough Tracker issue (if one exists).

## Part B: Read-Only Collaborator Repository & PR Status Pulse
Using `gh` CLI (read-only queries only — DO NOT open or modify 3rd-party PRs!), check and report compactly:
1. Open PR status & any new maintainer reviews/comments on:
   - `dcherrera/Foundry` PR `#81` (and any recent commits on `main`)
   - `1337isnot1337/alpoge-lean-deobfuscated` PRs `#594`, `#595` (and any new issues/commits since Dec 15)
   - `mgpai22/math` PR `#2` (and any new repos/commits under `mgpai22`)
   - `1337isnot1337/solved-conjectures` latest 5 commits / new results since Dec 14
2. Write the compact pulse + all 3 PR URLs, commit SHAs, tracker comment URLs, `AUDIT_CHECK` statuses, and cleanup confirmation (`0` leftover worktrees under `$HOME/.cache/aletheia-work/` except `alpoge_base` and `mgpai22_math_portal`) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi103_unlocks_and_collab_pulse_receipt.txt` (`<= 30` lines).
