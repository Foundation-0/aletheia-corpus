# Task: Live Upstream Preflight & Port Feasibility for Steinke–Zakynthinou CMI Sharpening (`300 → < 4.01` nats) on `1337isnot1337/solved-conjectures`

We just shipped `Foundation-0/math0#292` (56 Pure-`Init` Lean 4.36.0 theorems, `leanchecker --fresh RC=0`, blinded Round-2 `VERDICT=PASS`) sharpening the Steinke–Zakynthinou threshold-CMI constant from `300` nats to improper `< 1.038165` nats and proper `< 4.004901` nats (exact template `≈ 3.586` nats).

## Hard Rules
- **STRICTLY READ-ONLY** on GitHub (do NOT open any issues or PRs yet!).
- Do NOT dirty `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/solved_conjectured_1337/repo`.

## Steps (Fast — `<= 150s`!)
1. Locate all Steinke–Zakynthinou files in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/solved_conjectured_1337/repo` (`git fetch origin main` read-only or inspect `origin/main` directly) — find exact paths (e.g. `results/steinke-zakynthinou/...`, `lean/Conjectures/SteinkeZakynthinou.lean`, etc.) and check the exact Lean theorem statement around `300` nats (`SteinkeZakynthinou.lean`).
2. Run `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/upstream_pr_preflight.py --repo 1337isnot1337/solved-conjectures --base main --base-sha <current_origin_main_sha> --touched-file <each_steinke_path> --json` to verify ZERO open PRs or open/closed issues collide with Steinke–Zakynthinou!
3. Also check `gh issue list --repo 1337isnot1337/solved-conjectures --state open --limit 50` and `gh pr list --repo 1337isnot1337/solved-conjectures --state open --limit 50` for any title/mention of `steinke`, `zakynthinou`, `cmi`, or `threshold`.
4. Assess whether porting our `300 → < 4.01` nats sharpening into `1337isnot1337/solved-conjectures`'s existing `SteinkeZakynthinou` formalization is a clean drop-in upgrade (replacing `300` in the existing Lean statement/proof) OR a companion Pure-`Init` sharpening study.
5. Write a `<=20`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/solved_conjectured_1337/RECEIPT_STEINKE_UPSTREAM_PREFLIGHT.md` with exact `origin/main` SHA, preflight exit code/verdict, exact `SteinkeZakynthinou.lean` line/statement, and recommended `LPI-196` Claim Issue title & 3-sentence `apros`-style proposal!
