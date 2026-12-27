You are shipping an independently cross-family audited (`PASS`, zero pre-ship fixes required) tokamak fusion divertor stability wall study to `[REDACTED_SECRET:private_org_ref]` as a clean pull request.

### Source Material
- Audited deliverable directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v10_fusion_divertor_wall/deliverable/`
- Audit verdict (`PASS`, 0 blockers, 10/10 SHA-256, 0 bare asserts, 3-mode parity exact, 72 steady states, 97 claims, 26/26 tampered rejected, 19/19 Lean theorems compiled + `#print axioms` clean `{propext, Classical.choice, Quot.sound}`, `apros 0/0`): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v10_fusion_divertor_wall/AUDIT_FLASH_VERDICT.md`

### Target Repository & Branch
- Repo: `[REDACTED_SECRET:private_org_ref]`
- Branch: `study/fusion-divertor-stability-wall` (branch cleanly from latest `origin/main` in a clean temp clone `/tmp/ship_v10_fusion` — delete `/tmp/ship_v10_fusion` after pushing and verifying!)
- Target path inside repo: `studies/fusion-divertor-stability-wall/`
- Do NOT touch any files outside `studies/fusion-divertor-stability-wall/`.

### Exact Pre-Ship Steps
1. Clone `[REDACTED_SECRET:private_org_ref]` fresh into `/tmp/ship_v10_fusion`, create branch `study/fusion-divertor-stability-wall`, copy all files from `deliverable/` into `studies/fusion-divertor-stability-wall/` (NEVER include `.lake/` or `*.olean` caches!).
2. Verify inside `studies/fusion-divertor-stability-wall/`:
   - `sha256sum -c SHA256SUMS` exits 0 (10/10 OK).
   - Zero bare `assert` in `.py` files; zero hits for `/home/`, `shahid`, `LPI-`, `SOP-`, `Track S`, `CS-`, `EXP-Q`, `AUDIT-`, model/vendor/CLI names, or U+2014 em-dashes (`—`).
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on `README.md`, `FINDINGS.md`, and `FUSION_DIVERTOR_STABILITY_REPORT.md` (all must exit 0 with 0 failures!).
3. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first, then draft `/tmp/pr_body_v10_fusion.md` in crisp, grounded, Raz-clean prose:
   - Zero em-dashes (U+2014), zero internal IDs, zero `/home/` paths, zero hype.
   - Summarize the verified quantitative & formal results cleanly:
     - 72 steady-state detachment equilibria enclosed, 97 quantitative claims certified, 26/26 tampered controls rejected, byte-identical across 3 Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`).
     - Flux expansion $R = 1 \to 2$ expands detachment windows across ITER (`36% -> 227%`), SPARC (`34% -> 240%`), and DEMO (`37% -> 218%`), with exact 7th-power scaling identity and bounds between $R^{10/7}$ and $R^2$; a $2\times$ power step fits at $R = 2$ (threshold bracket $(1.45, 1.5]$) and a $3\times$ step fits at $R = 3$ (bracket $(2, 2.01]$).
     - Impurity seeding hysteresis requires $R \in [1.24, 1.72]$; fixed-composition two-species impurity blends obey an exact convex-hull / mediant obstruction (no blend beats both pure parents on detachment window and $Z_{\text{eff}}$ cost simultaneously). Explicit prior-art attribution to Lipschultz et al. (2016).
     - 19 Lean 4 theorems in `DivertorStability.lean` (`#print axioms`: `{propext, Classical.choice, Quot.sound}` only, zero `sorry`/custom axioms, `lean_replay.txt` sealed), `10/10 SHA256SUMS OK`.
   - End `/tmp/pr_body_v10_fusion.md` with the exact once-per-thread footer:
     `> Automated posting by agentic team with human oversight.`
   - Verify `/tmp/pr_body_v10_fusion.md` passes `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/pr_body_v10_fusion.md --dupes --strict` with 0 failures!
4. Commit cleanly, push `study/fusion-divertor-stability-wall`, and open the PR against `main` via `gh pr create --repo [REDACTED_SECRET:private_org_ref] --base main --head study/fusion-divertor-stability-wall --title "Add tokamak fusion divertor detachment stability wall and two-species blend obstruction study" --body-file /tmp/pr_body_v10_fusion.md`.
5. Live verification:
   - Read back the live PR body via `gh pr view <num> --repo [REDACTED_SECRET:private_org_ref] --json body --jq .body > /tmp/live_pr_body_v10_fusion.md` and run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/live_pr_body_v10_fusion.md --dupes --strict` (0 failures!).
   - Check CI status (`gh pr checks <num> --repo [REDACTED_SECRET:private_org_ref]`, waiting up to ~120s for checks to settle).
   - Clean up `/tmp/ship_v10_fusion` and `/tmp/*v10_fusion*`.
6. Write a concise receipt to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v10_fusion_divertor_wall/NANO_SHIP_V10_FUSION_RECEIPT.md`
   containing: PR URL, PR number, branch, commit SHA, `SHA256SUMS` count, `apros` local+live gate results, and exact CI check states.
