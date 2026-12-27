# Ship Braced-Kagome Lattice Metamaterials Study + Lean 4 Proof Suite to [REDACTED_SECRET:private_org_ref]

You are a meticulous release engineer (`CPU-only`, `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`).
Before writing or editing ANY external prose (PR body or any edited markdown), MUST read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`.

## Source Deliverable (Already Sealed, 4/4 apros 0/0, 22/22 SHA256SUMS OK, 14/14 Lean 4.34.1 Fresh-Checked)
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v5_metamaterials/deliverable/`

## Exact Task (Single PR ONLY on `[REDACTED_SECRET:private_org_ref]`)
1. **Check Open PRs & Clone Repo:**
   - Run `gh pr list --repo [REDACTED_SECRET:private_org_ref] --state open --json number,title,headRefName` to confirm no metamaterials PR exists.
   - Clone `[REDACTED_SECRET:private_org_ref]` into `/tmp/ship_v5_metamaterials_def` (delete before finishing!).
   - Inspect `.github/workflows/` and `studies/universal-rational-certificates/` (from PR #41, which also ships Lean 4 proofs!) so our folder structure and workflow match repo conventions cleanly.
2. **Stage Clean Study Directory in Branch `study/braced-kagome-lattice-metamaterials`:**
   - Copy `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v5_metamaterials/deliverable/` into `studies/braced-kagome-lattice-metamaterials/`, EXCLUDING `lean/.lake/` and any compiled binaries/`.so`/`__pycache__`!
   - Run hygiene sweep: `rg -n '/home/|V5|R1|R2|R4|SOP-|LPI-|EXP-|Track S|—' studies/braced-kagome-lattice-metamaterials/` -> MUST be 0 hits (scrub cleanly if any appear, keeping scripts intact!).
   - Run local verification inside `studies/braced-kagome-lattice-metamaterials/`:
     - `sha256sum -c SHA256SUMS` (regenerate ONLY if you modified any file).
     - Run `run_all.py` and `audit_verifier.py` under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` — confirm all pass cleanly!
     - Ensure `lean/LatticeMetamaterials.lean`, `lean/lakefile.toml`, `lean/lake-manifest.json`, `lean/lean-toolchain`, `lean/replay.txt`, `lean/check.sh` are committed cleanly (with ZERO `.lake/` cache committed!).
3. **Mandatory `apros 0/0` Gate:**
   - Run `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on `README.md`, `FINDINGS.md`, `AUDIT_FINDINGS.md`, `THEOREM_AND_LEAN_BLUEPRINT.md`, and `/tmp/pr_v5_body.md`. Fix until ALL return `0/0 PASS`!
   - End the PR body cleanly with the single line: `> Automated posting by agentic team with human oversight.`
   - Highlight the honest `VERIFIED, N0` algebraic core (14/14 Lean 4 theorems, `E <= r/3`, `r/[3(1+w)]` residual), `PARTIAL` beam/fracture caveats (`11.45%` patch-halving shift, `21.51%` element-refinement shift, `24/33` off-plane breaks), and `OBSTRUCTION` (static Bloch buckling cannot certify dynamic dispersion without inertia).
4. **Push, Open PR, Live Read-Back & CI Verification:**
   - Push `study/braced-kagome-lattice-metamaterials` and open PR on `[REDACTED_SECRET:private_org_ref]`.
   - Read back live PR body via `gh pr view <num> --repo [REDACTED_SECRET:private_org_ref] --json body -q .body > /tmp/live_v5_pr.md` and run `verify_apros_gate.py /tmp/live_v5_pr.md --dupes --strict` (`0/0 PASS`).
   - Check CI (`gh pr checks <num> --repo [REDACTED_SECRET:private_org_ref] --watch` or bounded check); fix and re-push if anything fails!
5. **Cleanup & Receipt:**
   - Delete `/tmp/ship_v5_metamaterials_def` and temp files.
   - Write compact (`<=25L`) receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/NANO_SHIP_V5_METAMATERIALS_RECEIPT.md` with PR URL, commit SHA, Lean theorem count, checksum count, live `apros` gate result, and CI status.
