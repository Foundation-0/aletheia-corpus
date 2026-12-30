# PR Shipping Task — 2D Half-Filled Hubbard Mott Crossover Exact Rational Bounds ($U \in [0, 12]$) (`Foundation-0/physics0`)

## Objective
Package and open a clean, mathematically bulletproof, standalone, zero-host-dependency PR to **`Foundation-0/physics0`** under `studies/hubbard-2d-halffilled-mott-curve/` containing all **14 exact rational certificates** across the 2D square-lattice half-filled repulsive Hubbard Mott crossover ($U \in [0, 12]$) from:

- Primary certificates & verifiers: `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/hubbard_halffilled_mott_curve/`
- Independent blinded cross-audit report (MUST read lines 1–160 carefully and incorporate ALL scope & theorem-statement repairs!): `$HOME/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/blinded_audit_hubbard_mott/BLINDED_AUDIT_MOTT_REPORT.md`

**CRITICAL CONSTRAINTS:**
- Work purely on CPU (`CUDA_VISIBLE_DEVICES=""`). ZERO GPU, ZERO Lean (do NOT claim Lean formalization for this PR — this PR ships the 14 pure-Python exact rational certificates across $U \in [0, 12]$, extending the $U=8$ Lean-verified study in PR `#38`).
- Stage clone strictly inside `$HOME/.cache/pr_stage/mott_curve_physics0_ship/` (NEVER `/tmp`). Delete `$HOME/.cache/pr_stage/mott_curve_physics0_ship/` completely AFTER fresh-clone verification and live PR body re-fetch pass!
- **Mandatory `apros` Gate (`SOP-24`):** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` FIRST! Write `README.md`, `REPORT.md`, and the PR body in Raz's voice and verify ALL THREE with:
  `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict <file>` -> **0/0 findings**!
  Zero em dashes (`—`), zero `@`-mentions, zero internal IDs (`OPUS-21`, `ASTRA-19`, `LPI-*`, `SOP-*`, `EXP-Q*`, `Track S*`, `CS-*`, `KG-*`), zero `/home/<user>` paths, zero model/vendor/CLI names (`opus`, `claude`, `astra`, `codex`, `gpt`, `gemini`, `mistral`, `vibe`, `aletheia`), `WEIGHTS=0`. End the PR body with:
  `Posted via an automated research workflow on behalf of ahrazzle.`

## MANDATORY MATHEMATICAL SCOPE REPAIRS (FROM BLINDED AUDIT — DO NOT OMIT ANY!)
Every single one of the 14 exact rational certificates, 210 Gram blocks, 20,173 positive pivots, 31,888 Pauli rows, 1,167 commutator rows, Machin $U=0$ bound, AF Slater upper bounds, and 20 double-occupancy brackets passed independent zero-shared-code verification (`209/209` independent mutations killed + `1,196/1,196` primary mutations killed). HOWEVER, the independent audit caught three scope/wording precision issues that MUST be fixed cleanly in `README.md`, `REPORT.md`, and the PR body:

1. **Exact Infinite-Lattice vs Finite-Torus Scope:**
   - State the 5 positive-$U$ energy lower bounds ($U \in \{2, 4, 6, 8, 12\}$) for all half-filled translation-invariant CAR states on the infinite lattice $\mathbb{Z}^2$, and for the spatial average on any periodic $L \times L$ torus with $L \ge L_{\min}(U)$ (`21, 13, 11, 9, 9` respectively). Each positive-to-positive concavity chord uses both endpoint side cutoffs.
   - State the **full continuous piecewise-linear lower curve across $U \in [0, 12]$** (which anchors at the infinite-lattice free-fermion endpoint $e_{\text{std}}(0) = -16/\pi^2$) strictly on the **infinite lattice $\mathbb{Z}^2$** (NOT on arbitrary finite tori! Explicitly note the odd $21 \times 21$ periodic torus counterexample at $U=0$ and $U=1/100$ where $e_{21}(0) < -1.6228 < -16/\pi^2$!).
   - State explicitly that continuity holds for the **exact rational** piecewise-linear interpolant (printed downward-rounded decimals have tiny rounding steps at knots, e.g. `-1.204774285` vs `-1.204774283` at $U=2$, both strictly valid lower bounds).
2. **Exact Ground-State Minimizer Scope for Double-Occupancy Brackets:**
   - State both the unconditional and AFQMC-conditional double-occupancy brackets strictly for **translation-invariant half-filled ground-state energy minimizers** on $\mathbb{Z}^2$ (NOT arbitrary translation-invariant half-filled states such as the fully polarized $D = 0$ product state or empty/doubly-occupied checkerboard $D = 1/2$). State explicitly that AFQMC-conditional brackets assume $e_{\text{std}}(U) \le E_{\text{AFQMC}}(U) + 2\sigma$.
3. **Self-Contained CAR Stationarity Proof & Positive Remainder Charge:**
   - Replace the spin-system Bratteli–Kishimoto–Robinson citation with the clean direct CAR variation proof (periodic array of disjoint-support number-conserving $\exp(itX)$ automorphisms, averaged over one period, plus citation to Araki–Moriya `arXiv:math-ph/0211016` for CAR equilibrium), noting that zero stationarity rows enter the 5 energy certificates.
   - Explicitly document the verified positive-remainder norm charge $C = \sum_p 2^{|p|} |r_p|$ (which is converted into explicit rational squares via $I + \epsilon \operatorname{Re} W = \frac12 (I + \epsilon W)^\dagger (I + \epsilon W) + \frac12 (I - W^\dagger W)$) and use directed inequalities (`>=`, `<=`) or approximations rather than `=` for truncated decimals of $2^{80}$-denominator rational fractions.

## Step-by-Step Packaging & Verification
1. Inspect `Foundation-0/physics0` existing `studies/` layout (including PR `#38` conventions so there are zero file conflicts!).
2. Copy into `$HOME/.cache/pr_stage/mott_curve_physics0_ship/physics0/studies/hubbard-2d-halffilled-mott-curve/`:
   - All 14 certificate `.json.gz` files (`cert_u{2,4,6,8,12}.json.gz` and the 9 `cert_docc_*.json.gz` files) verbatim (DO NOT alter any certificate byte!).
   - `verify_mott_curve.py` and `ed_sanity.py` (verify ZERO `/home/` paths, ZERO forbidden IDs, ZERO vendor/model/CLI names, ZERO bare `assert`s — ensure `verify_mott_curve.py` runs standalone inside the study directory with relative paths!).
   - Clean, `apros 0/0`-verified `README.md` and `REPORT.md` incorporating ALL scope repairs above, exact rational numerator/denominator tables for all 14 certificates, exact comparison against Xizhi Han (`arXiv:2006.06002v2` Tables 2 & 3) and AFQMC (LeBlanc et al. 2015, Qin et al. 2016), and noting that an independent zero-shared-code verifier confirmed all 14 rational bounds, 210 PSD blocks, 20,173 positive pivots, and 209 adversarial mutations alongside the primary 1,196-mutation suite (ZERO mention of model/vendor/CLI names!).
3. Run `3x R4` parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) on BOTH `verify_mott_curve.py` and `ed_sanity.py` inside the study directory and confirm byte-identical stdout + SHA-256 across all 3 modes!
4. Generate `SHA256SUMS` covering every file in the study directory (excluding `SHA256SUMS` itself).
5. Run full hygiene & leak scan across the entire study directory (`0` `/home/`, `0` forbidden IDs, `0` vendor/model/CLI names, `0` bare `assert`s, `apros 0/0` on `README.md` and `REPORT.md`).
6. Push branch `feat/hubbard-2d-halffilled-mott-curve` to `Foundation-0/physics0` and open a Ready (non-draft) PR with an `apros 0/0`-verified PR body (ending with `Posted via an automated research workflow on behalf of ahrazzle.`).
7. **Fresh-Clone & Live-Body Verification:**
   - Clone the pushed branch into `$HOME/.cache/pr_stage/mott_curve_physics0_ship/fresh_verify/`, verify `sha256sum -c SHA256SUMS` (`100%` OK) and run `3x R4` parity on `verify_mott_curve.py` and `ed_sanity.py` inside the fresh clone.
   - Re-fetch the live PR body via `gh pr view <num> -R Foundation-0/physics0 --json body --jq .body` and run `verify_apros_gate.py --dupes --strict` -> confirm **0/0 findings**!
   - Delete `$HOME/.cache/pr_stage/mott_curve_physics0_ship/` completely (`rm -rf`) and confirm deletion.

## Deliverable
Write `$HOME/Projects/expedition/scratch/sprint_dec24/pure_math_physics/hubbard_halffilled_mott_curve/MOTT_CURVE_PHYSICS0_SHIP_RECEIPT.md` (`<= 40` lines) with PR URL, commit SHA, file count, `SHA256SUMS` pass count, `3x R4` SHA-256 digests, mutation kill counts, `apros 0/0` confirmation on all prose + live PR body, and stage-dir deletion confirmation.
