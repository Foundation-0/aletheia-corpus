# Task: Ship Verified Study PR to `[REDACTED_SECRET:private_org_ref]`

Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first before drafting any public PR title or body.

## Source Deliverable (DO NOT MODIFY SOURCE!)
- Source directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v16_epidemic_error_threshold/deliverable/`
- Contents: 28 files verified by `SHA256SUMS` plus `SHA256SUMS` itself (29 files total; zero `.html` files, zero build caches).
- Prior blinded audit (`PASS`, 7/7 checks, 0 fixes): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v16_epidemic_error_threshold/AUDIT_FLASH_VERDICT.md`

## Target Repository & Placement
- Repo: `[REDACTED_SECRET:private_org_ref]`
- Base branch: `main`
- New branch: `study/epidemic-error-threshold`
- Target path inside repo: `studies/epidemic-error-threshold/`

## Exact Execution Steps
1. Create a fresh temporary clone directory at `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v16/` (remove any stale directory there first):
   ```bash
   rm -rf [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v16
   mkdir -p [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v16
   gh repo clone [REDACTED_SECRET:private_org_ref] [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v16/repo -- --depth 1
   ```
2. Check out a new branch `study/epidemic-error-threshold` from `main`.
3. Copy all 29 files (preserving `lean/` and all subdirectories under `lean/`) from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v16_epidemic_error_threshold/deliverable/` into `studies/epidemic-error-threshold/`. Ensure zero `.lake/`, `__pycache__/`, `.pyc`, or `.html` files exist under `studies/epidemic-error-threshold/`.
4. Inside `studies/epidemic-error-threshold/`, verify:
   - `sha256sum -c SHA256SUMS` -> **28/28 OK** (zero failures).
   - Zero `/home/` paths, zero internal shorthand (`LPI-`, `SOP-`, `EXP-Q`, `Track S`, `CS-`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`, `why_peel`, `V1`..`V20` word-boundary), zero em-dashes (`—`, U+2014) in any staged file.
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on `FINDINGS.md`, `README.md`, and `EPIDEMIC_ERROR_THRESHOLD_REPORT.md` -> 0 failures, 0 warnings.
5. Commit cleanly (`git add studies/epidemic-error-threshold && git commit -m "Add epidemic thresholds, error catastrophe, and autocatalytic rescue study"`) and push branch `study/epidemic-error-threshold` to `origin`.
6. Draft the PR body to `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v16/PR_BODY.md` following `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`:
   - Clear, direct prose in Raz's voice; British spelling or clean neutral register; zero hype, zero em-dashes (U+2014), zero internal IDs, zero model/vendor/CLI names, zero host paths.
   - State the verified pure-mathematics and mathematical-biology facts concisely:
     - 535 named `Init`-only Lean 4.37.1 theorems across 16 modules (324 theory theorems and 211 certificate-suite theorems), built without warnings, passing fresh-kernel replay and independent `#print axioms` audit (`propext`, `Classical.choice`, `Quot.sound` only).
     - Exact-rational Python certificate checker and 3-mode replay parity: 18 certificate kinds, 51 genuine accepted, 109 tampered rejected with predicted faults, 36 malformed inputs refused, 20,581 exhaustive checks across all 63 fault tags, zero bare asserts, byte-identical output across all three strict Python modes.
     - Headline proved theorems: spectral network extinction iff a positive weighting falls every generation; uniform immunisation threshold `> 1 - 1/R` (`R = 109/19` requiring `> 90/109`) against targeted immunisation (`91/100` doses vs `> 900/109` uniform on a hub-and-leaf graph, with exact dose floor `9/10`); nonlinear SIS threshold and SIR herd-immunity overshoot `> h I / (h + I)`, the temporary-policy wall (cannot avoid ending below `h` if infection remains when lifted), and isolation timing (peak at step 19 where step 18 beats the peak); Eigen error catastrophe (`Q A <= a`, with a `> 40,000x` back-mutation drop on 40 sites at `A/a = 10` from `19/20` to `47/50`) and exact integer genome-length ceilings (`229` sites at `99/100`, `44` at `19/20`); RAF unique maximal pruning fixed point; and hypercycle well-mixed parasite takeover against exact compartmentalised Price/Simpson variance rescue (`variance_threshold` `1/12`: variance `4/25` lifts cooperators `1/2 -> 91/159`, while `1/100` drops `1/2 -> 38/87`, plus exact random-founder threshold `(N - 1)(b - a)P < a`).
     - Honest scope and attribution: discrete time steps, fractional populations, rates at most 1 per step, and no empirical data fit; classical epidemic, quasispecies, RAF, and multilevel-selection thresholds are marked N0, the unified library-free Lean formalisation and certificate format are marked N1, and no N2 claim is made.
   - End the PR body with the exact footer on its own line:
     `> Automated posting by agentic team with human oversight.`
7. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v16/PR_BODY.md --dupes --strict` and fix until `0 failures, 0 warnings`.
8. Open the PR on `[REDACTED_SECRET:private_org_ref]`:
   ```bash
   gh pr create --repo [REDACTED_SECRET:private_org_ref] --base main --head study/epidemic-error-threshold --title "Add epidemic thresholds, error catastrophe, and autocatalytic rescue study" --body-file [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v16/PR_BODY.md
   ```
9. Perform live read-back verification (`gh pr view <PR_NUM> --repo [REDACTED_SECRET:private_org_ref] --json body --jq .body > [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v16/PR_BODY_LIVE.md`) and run `verify_apros_gate.py --dupes --strict` on the live body -> confirm `0 failures, 0 warnings`.
10. Poll `gh pr checks <PR_NUM> --repo [REDACTED_SECRET:private_org_ref] --watch` (or loop cleanly until all checks complete) and confirm ALL CI checks PASS.
11. Clean up `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v16/` completely and verify source deliverable checksums remain `28/28 OK`.
12. Write a compact receipt (`<= 40 lines`) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v16_epidemic_error_threshold/NANO_SHIP_V16_RECEIPT.md` containing: PR URL, PR number, commit SHA, branch name, file count, `SHA256SUMS` status, `apros` draft & live-body status, live CI table, and cleanup confirmation.
