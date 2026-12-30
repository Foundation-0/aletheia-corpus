# Task: Immediate Bug Fixes & Collaboration Sync across `Foundation-0/physics0#25`, `Foundation-0/gravity#41`, and `Foundation-0/continuum#103` (Commit #4)

You are a CPU/git/network-only shipping worker (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`). Do NOT run GPU workloads, do NOT run `lake build` or Lean locally, and NEVER touch any files belonging to `continuum#101`, `#102`, or `#104`.

## Strict Constraints
1. Disk headroom is tight (`/home` ~26 GiB free): ALWAYS use `git clone --depth 1 --single-branch --branch <branch>` into task-local `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/ship_work_sync4/` (NEVER `/tmp`), and DELETE every cloned directory right after verifying its remote push!
2. Author identity: `git config user.name "shahid arifuddin"` and `git config user.email "shahid@askaconsult.com"`. ZERO `Co-Authored-By` trailers.
3. External writing gate (`apros` MANDATORY): read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and gate EVERY edited/new Markdown file, PR body, and any PR comment with:
   `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict <file>` -> MUST be `0 failure(s), 0 warning(s)` (0/0).
4. Forbidden-token sweep (0 hits across ALL staged files, PR bodies, and comments): ZERO `[REDACTED_SECRET:unix_home_path]`, ZERO `/tmp/`, ZERO `LPI-`, `SOP-`, `EXP-Q`, `CS-`, `AUDIT-`, `Track S`, `KG-`, ZERO model/vendor/CLI names (`Opus`, `Claude`, `Astra`, `Codex`, `Hermes`, `Gemini`, `hy4`), ZERO em dashes (`—`), ZERO secrets, ZERO `__pycache__`/`.pyc`.
5. Keep all three PRs `draft=true` (`OPEN`).

## Source of Exact Bugs & Sync Details (Read First!)
Read Section 4 (items C1, C2, C3, C4, C8, and Section 4.D) of:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/peer_pr_excavation/PR102_PR104_EXCAVATION_REPORT.md`

## Step 1: Fix Confirmed Bug C1 + Convention Note C8 in `Foundation-0/physics0#25` (Commit #3)
- Clone `https://github.com/Foundation-0/physics0.git` branch `wip/finite-resolution-equilibrium-decomposition` (`--depth 1 --single-branch`).
- In `studies/finite-resolution-equilibrium/REPORT.md`:
  1. Fix line 9 (C1): replace `H(Pi mu) - H(mu) = D(Phi mu || Pi mu) >= 0` (and equality `Phi mu = Pi mu`) with the exact identity `H(Pi mu) - H(mu) = D(mu || Pi mu) >= 0` (equality `mu = Pi mu`), and note alongside it the composed deterministic step form `H(Pi Phi mu) - H(mu) = D(Phi mu || Pi Phi mu)` when `Phi` is measure-preserving. Credit `Foundation-0/continuum#104` for catching the typo!
  2. Fix line 62 (C8): explicitly note that the driven 3-cycle steady-state current is `1/9` per directed edge (`2/9` forward minus `1/9` backward), giving `3 * (1/9) = 1/3` summed across the three edges, matching the total reported in `Foundation-0/continuum#103`.
  3. Add a brief note citing `Foundation-0/continuum#104` on the sharper join-partition Pinsker bound `R mu = pi Phi (Pi_vee mu - Pi mu)`, `||R mu||_1 <= sqrt(2 D(Pi_vee mu || Pi mu))` as a planned addition to the Lean formalization.
- Re-run `verify_finite_resolution_equilibrium.py` in R4 3/3 (`-I -B`, `-I -O -B`, `-I -B -W error`, `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3`) to confirm untouched/clean PASS, update `SHA256SUMS` and verify `sha256sum -c SHA256SUMS` == 100% OK, run `verify_apros_gate.py --dupes --strict` (`0/0`) on `REPORT.md` + PR body, commit & push Commit #3, update PR `#25` body, re-fetch live PR body and confirm `0/0` `apros`, and delete the clone!

## Step 2: Fix Confirmed Imprecision C2 + Normalization/Domain Notes C3/C4 in `Foundation-0/gravity#41` (Commit #3)
- Clone `https://github.com/Foundation-0/gravity.git` branch `wip/log-curvature-vacuum-stability-and-kerr` (`--depth 1 --single-branch`).
- In `studies/log-curvature-vacuum-stability/REPORT.md`:
  1. Fix line 15 (C2): correct the statement so it attributes "twice the Gaussian relative entropy" to the full on-shell printed value `Tr X - Tr ln(I + X) = Tr Y - 4 - ln det Y` (which is nonnegative and vanishes iff `X = 0`), NOT to `Tr X` alone (which can be negative). Credit `Foundation-0/continuum#104` for flagging the imprecise sentence!
  2. Fix line 57 (C3 & C4): explicitly state the two 2-form curvature operator normalizations side by side: pair-sum (`i < j` unordered pairs, giving Kerr eigenvalues `2z, -z, -z` and `m_2^2 = -5/(2 beta)`, `m_0^2 = 10/(17 beta)`) vs full double-sum (`V |-> R_{mn}^{rs} V_{rs}` used in the quadratic flat-space verification, giving Kerr eigenvalues `4z, -2z, -2z` and Pereira's `m_2^2 = -6/(5 beta)`, `m_0^2 = 3/(5 beta)`). Also clarify the domain distinction from `Foundation-0/continuum#104` section 3: the minimal real-analytic Lorentzian matrix-log domain only excludes eigenvalues on `(-infty, 0]` (which Kerr satisfies away from measure-zero surfaces such as the equatorial ring), whereas GfE's stricter Hermitian positivity requirement fails whenever complex conjugate eigenvalues appear off the equator.
- Re-run `verify_flat_space_instability.py` and `verify_gravity_obstructions.py` in R4 3/3 (`-I -B`, `-I -O -B`, `-I -B -W error`), update `SHA256SUMS` and verify `sha256sum -c SHA256SUMS` == 100% OK, run `verify_apros_gate.py --dupes --strict` (`0/0`) on `REPORT.md` + PR body, commit & push Commit #3, update PR `#41` body, re-fetch live PR body and confirm `0/0` `apros`, and delete the clone!

## Step 3: Collaboration Sync Commit #4 on `Foundation-0/continuum#103`
- Clone `https://github.com/Foundation-0/continuum.git` branch `wip/entropic-madelung-obstructions-and-peel` (`--depth 1 --single-branch`).
- Stay strictly inside `studies/entropic-madelung-equilibrium/analysis/` (ZERO edits outside `analysis/`!).
- Update `studies/entropic-madelung-equilibrium/analysis/REPORT.md`:
  1. Line 122 (C3 & C4): add the explicit pair-sum `(2z, -z, -z)` vs double-sum `(4z, -2z, -2z)` Kerr 2-form normalization note and the minimal Lorentzian log-domain nuance (`(-infty, 0]` vs GfE positivity, cross-referencing `#104` section 3).
  2. Line 237 (C8): clarify driven-ring current `1/9` per directed edge (`1/3` summed over all 3 edges).
- Update `studies/entropic-madelung-equilibrium/analysis/README.md` with a concise **Peer Sync (`#102` and `#104`)** section noting:
  - Updated `#102` (`23d10fd`) and new Draft PR `#104` (`91db554`) have been reviewed with zero path collisions across `#101`, `#102`, `#103`, `#104`.
  - Confirmed fixes landed in `physics0#25` (C1 typo `D(mu || Pi mu)`) and `gravity#41` (C2 `Tr X - Tr ln(I+X)`), plus normalization/convention clarifications across `#103` and `gravity#41`.
  - Independent algebraic confirmation of `#104`'s saturation-exponent scaling `d ln T / d ln r = 1 - sigma (3 - Q^2 / (2 m r - Q^2))`, `R_VV ~ v^{P + (2 - 3 sigma) / sigma}`, and the sharper join-partition coarse-graining identity `R mu = pi Phi (Pi_vee mu - Pi mu)` / `||R mu||_1 <= sqrt(2 D(Pi_vee mu || Pi mu))`.
  - Active next work queued on `#103` (zero overlap with `#102`/`#104` paths and avoiding duplication of `#102`'s planned Dirac-fluid work): (a) independent Lean 4.36.0 audit of `analysis/lean4/` (315 theorems) + extending `FiniteResolutionEquilibrium.lean` with `#104`'s sharper `Pi_vee` bound and algebraic `d ln T / d ln r = 1 - 3 sigma` / Rotation Thm 3.1 & 3.3 lemmas, (b) independent sign audit of `#102` Rotation Thm 3.4 and 6-step wall proof, (c) multi-resolution / multi-ray numerical verification of `#104`'s `regularity_ladder.py` and `#102`'s `inner_horizon.py`, and (d) the residual-stream Mori-Zwanzig ML test bridge.
- Re-run `verify_entropic_madelung.py` and `verify_flat_space_instability.py` in R4 3/3 (do NOT touch `lean4/` files!), update `studies/entropic-madelung-equilibrium/analysis/SHA256SUMS` and verify `sha256sum -c SHA256SUMS` == 100% OK!
- Gate `README.md`, `REPORT.md`, and updated PR `#103` body via `verify_apros_gate.py --dupes --strict` (`0/0` required!) + forbidden-token grep (`0` hits!).
- Commit & push Commit #4 to `wip/entropic-madelung-obstructions-and-peel`, update PR `#103` body via `gh pr edit 103 --repo Foundation-0/continuum --body-file ...`, re-fetch live PR body and confirm `0/0` `apros`, and post ONE brief, collegial, `apros 0/0` sync comment on `#103` summarizing Commit #3 (Lean 4.36.0 315 theorems) + Commit #4 (sync with `#102`/`#104`, bug fixes in `physics0#25`/`gravity#41`, normalization notes, and next-step coordination).
- Delete `ship_work_sync4/` completely once all 3 pushes and live PR checks pass!

## Required Output Receipt
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/SYNC4_BUGFIX_RECEIPT.md` starting with:
`# VERDICT: SYNC4_ALL_3_PRS_UPDATED` (or `# VERDICT: BLOCKED` with exact cause)
Include:
1. Exact commit SHAs and live URLs for `physics0#25` (Commit #3), `gravity#41` (Commit #3), `continuum#103` (Commit #4 + comment URL), all confirmed `draft=true`.
2. Exact R4 3/3 stdout hashes and `sha256sum -c` checks.
3. Exact `verify_apros_gate.py --dupes --strict` (`0/0`) and forbidden-token grep (`0`) counts across all files, live PR bodies, and the `#103` comment.
4. Confirmation `ship_work_sync4/` deleted and `df -h /home`.
