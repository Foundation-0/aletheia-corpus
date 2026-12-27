# Seal & Ship 17/17 Kernel-Verified Lean 4 Formal-Conjectures Proofs (Foundation-0/math0 PR + Stage google-deepmind/formal-conjectures)

Working directory: `$HOME/Projects/expedition/scratch/sprint_dec24/portal_dec26_conjectures_laver/`

## CRITICAL CONSTRAINTS (DO NOT VIOLATE!)
- **DO NOT re-run `lake build` or `leanchecker`**! All 4 modules (`BinaryCertificate`, `Continuants`, `FranelValuations`, `PolygonalScreening`) ALREADY built cleanly (`BUILD.log`, `AXIOM_AUDIT.txt` 17/17 standard-axiom theorems, zero `sorry`) AND all 4 `leanchecker-*.log` files ALREADY exited `0` (`leanchecker-{BinaryCertificate,Continuants,FranelValuations,PolygonalScreening}.log`). A GPU job is running concurrently on this host — ZERO Lean/Lake processes may be launched!
- **NEVER include `.lake/` or `__pycache__/`** in `SHA256SUMS` or git commits!
- Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first before drafting `FINDINGS_ROUND2_LEAN.md` and the PR body.

## Exact Steps
1. **Fast Python Parity & Deterministic BinaryCertificate Check (`CUDA_VISIBLE_DEVICES=""`):**
   - Inside `deliverable/lean4/`:
     - Verify `python3 -I -B -W error GenerateBinary.py | cmp - BinaryCertificate.lean` exits `0`.
     - Verify `check_audit.py` exits `0` in all 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`).
   - Check `round2/verify_round2.py` and `round2/verify_round2_laver.py` (if present) across all 3 Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`) and confirm zero bare `assert` statements in all Python files under `deliverable/`.
2. **Write `deliverable/FINDINGS_ROUND2_LEAN.md` (`<= 40` lines) & Seal `deliverable/SHA256SUMS`:**
   - Summarize all 17 kernel-verified Lean 4 theorems across the 4 modules (`Continuants` = Formal Conjectures #12502 / MathOverflow 487169; `FranelValuations` + `BinaryCertificate` = Formal Conjectures #12529; `PolygonalScreening` = Formal Conjectures #9678 `optimum_5 = 40` and `optimum_7 = 25`), exact axiom audit (`[propext, Classical.choice, Quot.sound]`, zero `sorry`), exact `leanchecker --fresh` `exit status 0` on all 4 modules, and deterministic `GenerateBinary.py` reproducibility.
   - NO em-dashes (U+2014), NO `/home/` paths, NO internal IDs (`Track S*`, `EXP-*`, `SOP-*`, `CS-*`, `LPI-*`, `R4`, `Wave-*`, `Round-*`), NO promotional fluff.
   - Verify `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" deliverable/FINDINGS_ROUND2_LEAN.md --dupes --strict` passes `0/0`!
   - Generate `deliverable/SHA256SUMS` covering all deliverable files EXCLUDING `.lake/`, `__pycache__/`, and `SHA256SUMS` itself, and verify `sha256sum -c SHA256SUMS` exits `0` from `deliverable/`.
3. **Ship Org PR to `Foundation-0/math0`:**
   - Clone or update `Foundation-0/math0` in a clean temp dir (e.g. `/tmp/math0-conjectures-lean4-pr`), create branch `feat/formal-conjectures-lean4-proofs`, copy all sealed files from `deliverable/` (STRICTLY excluding `.lake/` and `__pycache__/`) into `studies/formal-conjectures-lean4/`, verify `sha256sum -c SHA256SUMS` inside `studies/formal-conjectures-lean4/`, commit (clean commit message, NO AI trailers, NO `/home/` paths), push branch, and open PR on `Foundation-0/math0`!
   - Draft the PR description to a file, include the once-per-thread footer `> Automated posting by agentic team with human oversight.`, verify `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" <pr_body> --dupes --strict` passes `0/0` pre-post, open the PR via `gh pr create`, AND read back the live PR body (`gh pr view <num> --repo Foundation-0/math0 --json body --jq .body`) and verify `verify_apros_gate.py` passes `0/0` live!
4. **Inspect `google-deepmind/formal-conjectures` Upstream Layout & Open PRs (`SOP-23` Staging Prep Only — DO NOT open 3rd-party PR yet!):**
   - Query `gh api` (read-only) for `google-deepmind/formal-conjectures`: check `CONTRIBUTING.md`, existing files/PRs for `#12502` (`Mathoverflow487169`), `#12529` (`Franel` / `Erdos` / whichever file), and `#9678` (polygonal screening), and whether any open PRs already solve them!
   - Write a concise `<= 30` line receipt to `deliverable/MATH0_SHIP_AND_FC_STAGE_RECEIPT.md` with the live `Foundation-0/math0` PR URL + commit SHA, `SHA256SUMS` count, live `apros 0/0` status, and exact upstream `google-deepmind/formal-conjectures` target file paths & open-PR conflict check for all 3 conjectures!
