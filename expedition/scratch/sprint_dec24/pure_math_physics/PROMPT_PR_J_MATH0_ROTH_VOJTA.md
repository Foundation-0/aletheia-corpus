# PR J Shipment — Wave 3D Stepanov-Wronskian Roth/Vojta & Elliptic-Motive Converse (`Foundation-0/math0`)

Follow `[REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/references/SHIPPING_AND_OPS_CHECKLIST.md` strictly (Phase 2 packaging & shipping).

## Source Artifacts (Verified on Disk)
Directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/wave3_roth_vojta_converse_motives/`
- `RothVojtaConverseMotivesEngine.lean` (`3,493L`, `import Std`, `268` theorems, `0` sorry/custom-axioms/`native_decide`, `54/54` `#print axioms` clean)
- `ROTH_VOJTA_CONVERSE_MOTIVES_MONOGRAPH.md`
- `FINDINGS.md`
- Both R4 verifiers listed in `SHA256SUMS.txt` (verify exact filenames from `SHA256SUMS.txt`!).

## Tasks
1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` FIRST (mandatory on ALL external writing!).
2. Locate our local `Foundation-0/math0` checkout (same repo used for PR H `#627` / PR I `#626`; check `[REDACTED_SECRET:unix_home_path]/Projects/math0` or `git remote -v` in `[REDACTED_SECRET:unix_home_path]/Projects/`).
3. Create a clean branch from latest `origin/main` (e.g., `wave3d/roth-vojta-converse-motives`), copy the Lean module, both R4 verifiers, `ROTH_VOJTA_CONVERSE_MOTIVES_MONOGRAPH.md`, `README.md`, and `SHA256SUMS.txt` under a clean directory `studies/roth_vojta_converse_motives/` (sanitize ANY host paths `[REDACTED_SECRET:unix_home_path]`, internal IDs `LPI-*`/`SOP-*`/`Wave 3D`/`EXP-Q*`, or vendor/CLI names from every tracked file!).
4. Run full Phase-2 verification inside the study directory:
   - `python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --pool lean --exec ...` running `lean -o` + `leanchecker --fresh` (NEVER call `leanchecker --help`/`-h`!) confirming `RC=0` and `0` warnings/sorry/custom axioms.
   - Run BOTH R4 verifiers in 3-mode parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`) confirming byte-identical stdout and `0` bare `assert`s.
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/verify_apros_gate.py --dupes --strict` on every Markdown file in the PR AND the PR description (must pass `0F/0W`, British English, zero em/en dashes, zero curly quotes, zero internal IDs/host paths/vendor names, include automated-posting blockquote).
5. Commit, push branch, open draft/ready PR against `Foundation-0/math0` (`gh pr create`), then run **live read-back** `gh pr view <num> --repo Foundation-0/math0 --json body -q .body` through `verify_apros_gate.py --dupes --strict` confirming `0F/0W`!
6. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/pure_math_physics/PR_J_MATH0_ROTH_VOJTA_RECEIPT.md` with exact PR URL, commit SHA, `leanchecker --fresh RC=0`, R4 3-mode SHA-256, and live `apros 0/0` receipt.
