Ship the audited universal certificate unification study as a clean pull request to `[REDACTED_SECRET:private_org_ref]`.

## Source Deliverable (DO NOT MODIFY SOURCE FILES)
- Source directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v6_universal_cert_grand_unification/deliverable`
- Target repository: `[REDACTED_SECRET:private_org_ref]`
- Target branch: `study/universal-cert-unification`
- Target path inside repo: `studies/universal-cert-unification/`
- Expected receipt file (write when done): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v6_universal_cert_grand_unification/NANO_SHIP_V6_UNIVERSAL_CERT_RECEIPT.md`

## Mandatory Steps (Execute Carefully)
1. **Read the external prose skill first:** Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` so the PR title and body strictly match the required register, British spelling, direct tone, and formatting rules.
2. **Pre-flight source checksum check:** Run `(cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v6_universal_cert_grand_unification/deliverable && sha256sum -c SHA256SUMS)` and confirm `12/12 OK`. Do NOT modify any file inside `deliverable/`.
3. **Fresh isolated clone on SSD (NOT `/tmp`):**
   - `rm -rf [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v6_universal_cert && mkdir -p [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v6_universal_cert`
   - `gh repo clone [REDACTED_SECRET:private_org_ref] [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v6_universal_cert/repo -- --depth 1`
   - Check `git branch -r` and `gh pr list --repo [REDACTED_SECRET:private_org_ref] --state open` to confirm no PR already exists for `studies/universal-cert-unification/`. Also inspect `studies/` and `.github/workflows/` briefly so your layout fits repo conventions cleanly.
4. **Stage files cleanly on branch `study/universal-cert-unification`:**
   - `git checkout -b study/universal-cert-unification`
   - `mkdir -p studies/universal-cert-unification`
   - Copy all 12 files listed in `SHA256SUMS` PLUS `SHA256SUMS` itself (13 files total) into `studies/universal-cert-unification/` preserving `lean/` subdirectory structure. Confirm zero `.lake/`, `__pycache__/`, `.pyc`, or temporary files are staged.
   - Verify `(cd studies/universal-cert-unification && sha256sum -c SHA256SUMS)` gives `12/12 OK`.
   - Verify prose gate on copied docs: `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py studies/universal-cert-unification/README.md studies/universal-cert-unification/FINDINGS.md studies/universal-cert-unification/UNIVERSAL_CERT_UNIFICATION_REPORT.md --dupes --strict` (must be 0 failures).
5. **Draft & gate the PR body:**
   - Write the PR body to `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v6_universal_cert/PR_BODY.md`.
   - Keep it grounded strictly in `deliverable/FINDINGS.md` and `deliverable/README.md`:
     - Unifies safety margins across seven physical domains (grid-forming inverters, lattice metamaterials, desalination, solid-state batteries, dynamic catalysis, fusion divertors, generic reachability) in one Lean 4 certificate structure (`scale * (margin - reserve) = sum of price * slack`), while explicitly noting `every_bound_fits` and where the unity ends.
     - Highlights the three proved results: (A) shared-budget optimal common margin `(sum r_i/L_i - B) / sum 1/L_i` with unique balanced split; (B) finite-state positive-circuit / strict-linear-barrier alternative blocking the battery pulse, divertor fold/blend, and rotation via one lemma; (C) sound interval and affine abstract interpreter over any ordered field, exact on single rational points, whose accepted programs imply the domain certificates.
     - Notes verification: 317 named `Init`-only Lean 4 theorems (`lake build` clean, `leanchecker --fresh` clean, standard axioms only, zero `sorry`/custom axioms), 25/25 genuine certificates accepted and 32/32 tampered rejected with predicted obstruction tags across 3-mode Python parity (`-I -B`, `-I -O -B`, `-I -B -W error`), and `12/12` `SHA256SUMS` match.
   - Strict hygiene: ZERO internal IDs (`V6`, `LPI-`, `SOP-`, `Track S`, `CS-`, `EXP-Q`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`), ZERO `/home/` paths or usernames, ZERO em-dashes (U+2014 — use normal commas, colons, parentheses, or spaced hyphens), ZERO model/vendor/CLI names.
   - End the PR body with the exact footer on its own final line:
     `> Automated posting by agentic team with human oversight.`
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v6_universal_cert/PR_BODY.md --dupes --strict` and iterate until `0` failures and `0` warnings!
6. **Commit, push, open PR, and verify live read-back + CI:**
   - Commit with a clean conventional commit message (no internal IDs, no model names), push `origin study/universal-cert-unification`, and create PR against `main` via `gh pr create --repo [REDACTED_SECRET:private_org_ref] --base main --head study/universal-cert-unification --title "<clean title>" --body-file [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v6_universal_cert/PR_BODY.md`.
   - Read back the live PR body (`gh pr view <num> --repo [REDACTED_SECRET:private_org_ref] --json body -q .body > [REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v6_universal_cert/LIVE_BODY.md`) and run `verify_apros_gate.py --dupes --strict` on `LIVE_BODY.md` (`0` failures).
   - Inspect `gh pr checks <num> --repo [REDACTED_SECRET:private_org_ref]` (wait up to ~90s if a quick workflow is running; do not hang).
   - Remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/ship_v6_universal_cert`.
   - Confirm source deliverable checksums still pass `12/12 OK`.
7. **Write Receipt:** Write a crisp (`<=35` lines) receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/v6_universal_cert_grand_unification/NANO_SHIP_V6_UNIVERSAL_CERT_RECEIPT.md` containing PR URL, PR number, commit SHA, branch, `SHA256SUMS` status, local + live `apros` gate result, and CI status.

## Strict Safety Rules
- NEVER run `pkill` or `killall`.
- NEVER run `leanchecker --help`.
- NEVER modify anything inside `deliverable/`.
