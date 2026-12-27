# Ship Verified Study PR to `[REDACTED_SECRET:private_org_ref]` (`studies/equilibrium-transport-dissipation/`)

You are shipping a blinded-audited, verified pure-mathematics & statistical-physics formalisation study to `[REDACTED_SECRET:private_org_ref]` via a clean pull request.

- **Source deliverable:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v17_equilibrium_transport_dissipation/deliverable`
- **Target repo:** `[REDACTED_SECRET:private_org_ref]`
- **Target subdirectory:** `studies/equilibrium-transport-dissipation`
- **Branch name:** `studies/equilibrium-transport-dissipation`
- **Receipt path:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v17_equilibrium_transport_dissipation/NANO_SHIP_V17_RECEIPT.md`

## Strict Rules
- Work in an isolated SSD clone: `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v17` (NEVER `/tmp`). Clean it up (`chmod -R u+w ... && rm -rf ...`) after writing the receipt.
- Use `PYTHONDONTWRITEBYTECODE=1` and `python3 -I -B`. Never use `pkill`, `killall`, or `leanchecker --help`.
- Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first before drafting the PR title and body!
- **ZERO internal tracking IDs** (`V1`..`V20`, `LPI-`, `SOP-`, `CS-`, `Track S`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`, `why_peel`), **ZERO `/home/` paths**, **ZERO em-dashes (U+2014)**, **ZERO `.html` files**, **ZERO `.lake/` or `__pycache__/` directories**.

## Exact Shipping Steps
1. **Clone & Branch:**
   - Clone `[REDACTED_SECRET:private_org_ref]` into `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v17/repo`, confirm `origin/main` is clean, and create branch `studies/equilibrium-transport-dissipation`.
2. **Stage Verified Deliverable:**
   - Copy ONLY the shipped deliverable files (all 35 files listed in `SHA256SUMS` plus `SHA256SUMS` itself; strictly exclude `.lake/` and `__pycache__/`) into `studies/equilibrium-transport-dissipation/`.
   - Run `(cd studies/equilibrium-transport-dissipation && sha256sum -c SHA256SUMS)` and confirm `35/35 OK` (`RC=0`).
   - Verify `git status` shows ONLY `studies/equilibrium-transport-dissipation/` files (36 files; no `.lake`, no `__pycache__`, no `.html`).
   - Confirm `0` `/home/` paths, `0` em-dashes, `0` internal IDs, and `verify_apros_gate.py --dupes --strict` `0/0` on `FINDINGS.md`, `EQUILIBRIUM_TRANSPORT_DISSIPATION_REPORT.md`, and `README.md`.
3. **Commit & Push:**
   - Commit with a clean factual message (e.g., `Add exact optimal transport, detailed balance, gradient-flow, and precision-dissipation study`).
   - Push branch: `git push -u origin studies/equilibrium-transport-dissipation`. Record exact commit SHA.
4. **Draft & Gate PR Body (`apros`), Open PR & Live Read-Back:**
   - Draft `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v17/PR_BODY.md` in crisp, dense, honest prose matching `FINDINGS.md`:
     - Summarize exact verified results & falsified shortcuts: 616 `Init`-only Lean 4.37.1 theorems across 23 modules (`372` theory + `244` certificates, `lake build --wfail` + `leanchecker --fresh` clean, 0 `sorryAx`/custom axioms, `2` axiom-free); independent exact-rational Python checker matching Lean fault tags across all 180 genuine/tampered certificates (`64` genuine, `116` tampered, `51` malformed) and `1,800` random alterations (`207,660` exact comparisons, 3 modes byte-identical); covers Kantorovich-Rubinstein duality (`weak_duality`, `strong_duality`, `optimal_iff_monotone`, `kantorovich_rubinstein`, `split_forced`), Kolmogorov cycle criterion & Schnakenberg dissipation (`kolmogorov`, `dissipation_zero_iff`, `entropy_gt_dissipation`, `cycle_decomposition`, `always_balanced_iff_acyclic`), implicit/explicit gradient steps & Hodge decomposition (`prox_descent`, `euler_threshold`, `hodge`, `no_periodic_orbit`), and precision-dissipation bound & Onsager reciprocity (`uncertainty_bound`, `precision_tight_iff`, `reciprocity`, `transport_power`); highlights key falsifications (2-swaps insufficient `exchanges_are_not_enough`, squared distance needs triangle `one_potential_needs_triangle`, implicit step raises non-convex `-x^2/2` `implicit_needs_convexity`, discrete-time walk beats bound `2` with `<= 9/5` `steps_beat_the_bound`, two-terminal driven network looks symmetric `-7/9` `driven_but_reciprocal`); honest N0/N1 tags and finite-state / Euclidean-prox / short-time-variance limits.
     - End with the exact once-per-thread footer on its own line:
       `> Automated posting by agentic team with human oversight.`
   - Run pre-post gate:
     ```bash
     PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v17/PR_BODY.md --dupes --strict
     ```
     Must be `0` failures and `0` warnings!
   - Open PR via:
     ```bash
     gh pr create --repo [REDACTED_SECRET:private_org_ref] --base main --head studies/equilibrium-transport-dissipation --title "Add exact optimal transport, detailed balance, gradient-flow, and precision-dissipation study" --body-file [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v17/PR_BODY.md
     ```
   - Live read-back check:
     ```bash
     gh pr view <PR_NUM> --repo [REDACTED_SECRET:private_org_ref] --json body -q .body > [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v17/LIVE_PR_BODY.md
     PYTHONDONTWRITEBYTECODE=1 python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v17/LIVE_PR_BODY.md --dupes --strict
     ```
5. **Wait for CI Checks & Write Receipt:**
   - Run `gh pr checks <PR_NUM> --repo [REDACTED_SECRET:private_org_ref] --watch` until CI completes green (`verify: pass`). Record exact check result.
   - Verify committed `SHA256SUMS` matches source byte-for-byte.
   - Clean up `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v17`.
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v17_equilibrium_transport_dissipation/NANO_SHIP_V17_RECEIPT.md` (`<= 35` lines) with status, PR URL/number, branch, commit SHA, SHA256SUMS match, `apros` pre-post & live read-back, CI check summary, and cleanup confirmation.
