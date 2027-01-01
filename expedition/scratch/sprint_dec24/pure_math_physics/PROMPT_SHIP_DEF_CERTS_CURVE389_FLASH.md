# Fast-Ship PR Task: `[REDACTED_SECRET:private_org_ref]` — Non-Normal Stability Certificates & Curve 389 Adelic Bridges (69,120 Exact Checks)
Source directory (DO NOT modify source files in place): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/vibe_swarm_mistral_dec31_def_physics_blitz`
Target repo: `[REDACTED_SECRET:private_org_ref]` (public org repo — fast-ship directly!).
Target folder: `studies/non-normal-stability-certs-and-adelic-bridges/`
Branch: `studies/non-normal-stability-certs-and-adelic-bridges`

## Mandatory Steps
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (and `references/clean-writing.md`) before drafting `README.md` or the PR body!
2. Fresh-clone `https://github.com/[REDACTED_SECRET:private_org_ref].git` to `/tmp/ship_def_certs_curve389` (depth 1). Create branch `studies/non-normal-stability-certs-and-adelic-bridges` from `main`.
3. Copy these 4 sealed files into `studies/non-normal-stability-certs-and-adelic-bridges/`:
   - `DEF_CERT_STABILITY_STUDY.md`
   - `cert_non_normal_stability.py` (`67,988` exact checks)
   - `CURVE389_ADELIC_DEFINITION_STUDY.md`
   - `verify_curve389_adelic_bridges.py` (`1,132` exact checks)
4. Write a concise, clear `README.md` in Raz's voice (`apros`: British spelling, zero em/en dashes, zero hype, concrete exact check counts & honest scope flags including that two-pass norm sufficiency is grid-certified + corner-attained with analytic proof open, and profinite wall is limit-only).
5. Scrub EVERY staged file for:
   - ZERO `/home/`, usernames, `expedition/scratch`, local workspace paths
   - ZERO internal campaign IDs (`LPI-`, `SOP-`, `Track S`, `EXP-Q`, `Swarm #`, `KG-`, `CS-<digit>`, `AUDIT-`)
   - ZERO model/vendor/CLI names (retain `openai/math` ONLY as upstream provenance for commit `a2bbc6fd`)
   - ZERO em/en dashes (`—`, `–`) in prose/markdown
6. Run 3-mode verification on BOTH Python scripts inside the staged folder (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` — confirm RC=0, byte-identical stdout per script, `0 B` stderr, `PYCACHE=0`).
7. Generate `SHA256SUMS.txt` over all 5 staged files (excluding itself) and verify `sha256sum -c SHA256SUMS.txt` passes 100%.
8. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict` on every staged `.md` file AND on your drafted PR body (0 failures, 0 warnings).
9. Commit cleanly (standard repo identity, NO agent co-author trailers), push branch, open PR on `[REDACTED_SECRET:private_org_ref]` via `gh pr create`, re-fetch live PR body and re-verify `verify_apros_gate.py --dupes --strict` (0/0), delete `/tmp/ship_def_certs_curve389`, and write receipt `<= 20L` to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_DEF_CERTS_CURVE389_PR_RECEIPT.md` with PR URL, commit SHA, both stdout SHA-256 digests, and exact check counts!
