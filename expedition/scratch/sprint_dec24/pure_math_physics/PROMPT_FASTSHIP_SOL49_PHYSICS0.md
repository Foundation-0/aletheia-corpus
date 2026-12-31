# Fast-Ship Verified Bundle to `Foundation-0/physics0` PR

Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first.
Work in `/tmp/ship_physics0_sol49` (fresh shallow clone of `Foundation-0/physics0` via `gh repo clone Foundation-0/physics0 /tmp/ship_physics0_sol49 -- --depth 1`).
Target source bundle (already 9 files, `8/8 OK`, `apros 0/0`, `LEAKS=0`):
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/exact_equilibrium_finite_reconstruction_observer_inversion`

## Exact Steps
1. Clone `Foundation-0/physics0` into `/tmp/ship_physics0_sol49` and inspect top-level directory layout + recent PR titles/paths to pick the exact canonical folder path (e.g. `studies/exact_equilibrium_finite_reconstruction_observer_inversion/` or matching convention already in `Foundation-0/physics0`).
2. Create branch `feat/exact-equilibrium-finite-reconstruction-observer-inversion`.
3. Copy all 9 files from the source bundle cleanly into the target directory (`PYCACHE=0`, verify `sha256sum -c SHA256SUMS.txt` -> `8/8 OK`, and run `python3 -I -B verify_bundle.py --root . --check` inside the cloned target dir -> rc=0, 0 B stderr).
4. Verify zero leaks (`rg -n '/home/|LPI-|SOP-|AUDIT_|LOCAL[0-9]|CLOUD[0-9]|QWEN|CODEX|VIBE|MISTRAL|OPUS|GEMINI|CLAUDE|ASTRA' .`) and `apros --dupes --strict README.md MANUSCRIPT.md` -> `0/0`.
5. Draft a crisp, publication-grade PR title and PR body in `apros` voice (British spelling, zero em/en dashes, zero internal IDs, zero model/CLI names, zero host paths; include exact certificate equations, oracle + mutation check counts, and SHA-256 verification summary). Save PR body to `/tmp/pr_body_sol49.md` and run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.agents/skills/apros/scripts/verify_apros_gate.py --dupes --strict /tmp/pr_body_sol49.md` -> `0/0`!
6. Commit cleanly, push branch, open PR via `gh pr create --repo Foundation-0/physics0 ...`, and verify the LIVE PR body passes `apros --dupes --strict` (`0/0`) via `gh pr view <num> --repo Foundation-0/physics0 --json body --jq .body`.
7. Write a <=10-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/SHIP_PHYSICS0_SOL49_PR_RECEIPT.md` with PR URL, commit SHA, target path, `8/8 OK`, `verify_bundle.py` stdout SHA-256, `apros 0/0` live, and `LEAKS=0`. Clean up `/tmp/ship_physics0_sol49` and `/tmp/pr_body_sol49.md`.
