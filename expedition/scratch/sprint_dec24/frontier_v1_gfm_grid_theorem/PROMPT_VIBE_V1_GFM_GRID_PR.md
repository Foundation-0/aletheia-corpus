# Ship Frontier V1 (Current-Limited Grid Synchronisation Theorem) PR to `[REDACTED_SECRET:private_org_ref]`

You are a PR packager shipping an already-verified, Lean-checked, `apros 0/0` deliverable to `[REDACTED_SECRET:private_org_ref]`. Do NOT use the GPU (`CUDA_VISIBLE_DEVICES=""`) and do NOT mention any model/vendor/CLI names or internal IDs anywhere in committed files, workflow files, or PR text.

## Source Deliverable (already verified `VERDICT: PASS`, 18/18 SHA256SUMS, Lean 4 + leanchecker --fresh PASS)
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v1_gfm_grid_theorem/deliverable/`

## Mandatory Steps
1. Verify locally in the source directory (do NOT modify source files except if a hygiene/CI fix is strictly required):
   - `sha256sum -c SHA256SUMS` (must be 18/18 OK)
   - `python3 -I -B run_all.py` (must exit 0; ~42s)
   - `python3 -I -O -B run_all.py` and `python3 -I -B -W error -m py_compile *.py`
   - Zero bare `assert`s in shipped `.py` files, zero `__pycache__`, zero `/home/` paths, zero compiled `.so`/`.o`/ELF binaries (`gfm_kernel.c` source is kept; do NOT commit compiled binaries!).
   - Verify `README.md` and `FINDINGS.md` pass `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` (`0/0` PASS).
2. Clone `[REDACTED_SECRET:private_org_ref]` cleanly into `/tmp/definition_v1_gfm_pr` (`gh repo clone [REDACTED_SECRET:private_org_ref] /tmp/definition_v1_gfm_pr -- --depth 1`). Inspect recent study PRs (like `studies/carbon-cert-q/` and `.github/workflows/`) to match the exact repo layout and GitHub Actions CI matrix conventions.
3. Create branch `study/gfm-grid-sync-cert` from `main` and copy the deliverable files cleanly into `studies/gfm-grid-sync-cert/` (excluding any compiled `.so`/ELF binaries or `__pycache__`; refresh `SHA256SUMS` if any compiled binary was omitted and verify `sha256sum -c SHA256SUMS` 100% OK!).
4. Add a matching GitHub Actions workflow `.github/workflows/gfm-grid-sync-cert.yml` running on `push`/`pull_request` for `studies/gfm-grid-sync-cert/**` (`sha256sum -c SHA256SUMS`, `python3 -I -B run_all.py`, `python3 -I -O -B`, `python3 -I -B -W error`; ensure `gcc` is available for `gfm_kernel.c` or verify it compiles cleanly on `ubuntu-latest`). Do NOT add duplicate `codeql.yml`.
5. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first!
6. Draft PR body in `/tmp/definition_v1_gfm_pr_body.md` (crisp Raz voice, exact numbers from `FINDINGS.md`: 64/64 EMT survival vs Droop 52/64 & dVOC 61/64, 159/160 DAE, 46/46 exact certificates, 196/196 fault trajectories, 40/40 negative controls rejected, Lean 4.37.1 + `leanchecker --fresh` PASS, honest 75% CPL failure limit; include `> Automated posting by agentic team with human oversight.` at bottom; zero em-dashes, zero internal IDs, zero model names, zero `/home/` paths).
7. Gate `/tmp/definition_v1_gfm_pr_body.md` with `verify_apros_gate.py --dupes --strict` (`0/0` PASS) BEFORE pushing/opening PR!
8. Push branch `study/gfm-grid-sync-cert` and open PR on `[REDACTED_SECRET:private_org_ref]`. Immediately fetch the live PR body via `gh pr view` and re-gate with `verify_apros_gate.py --dupes --strict` (`0/0` PASS). Wait up to 180s for CI checks (`gh pr checks`) to turn green. Clean up `/tmp/definition_v1_gfm_pr`.

## Receipt (`<= 26` lines)
Write to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v1_gfm_grid_theorem/PR_SHIP_RECEIPT.md`:
PR URL, PR number, head SHA, branch, CI checks summary, `SHA256SUMS` count, local verification summary, and `apros 0/0` local + live results.
