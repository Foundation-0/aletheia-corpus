You are applying 1 tiny prose-gate fix (zero mathematical or code changes!) and shipping the independently audited Physics Axiom-Deletion study (200 Lean 4 theorems, zero choice, zero sorry, 17 exact models, 31 tampered controls) to `[REDACTED_SECRET:private_org_ref]` as a clean pull request.

### Source Material
- Audited deliverable directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi378_physics_axiom_deletion/deliverable/`
- Audit verdict (`PASS_WITH_PRE_SHIP_FIX`, 0 mathematical/formal/code blockers): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi378_physics_axiom_deletion/AUDIT_FLASH_VERDICT.md`

### Target Repository & Branch
- Repo: `[REDACTED_SECRET:private_org_ref]`
- Branch: `study/physics-axiom-deletion` (branch cleanly from latest `origin/main` in a clean temp clone `/tmp/ship_lpi378_physics` — delete `/tmp/ship_lpi378_physics` after pushing and verifying!)
- Target path inside repo: `studies/physics-axiom-deletion/`
- Do NOT touch any files outside `studies/physics-axiom-deletion/`.

### Exact Pre-Ship Steps
1. Clone `[REDACTED_SECRET:private_org_ref]` fresh into `/tmp/ship_lpi378_physics`, create branch `study/physics-axiom-deletion`, copy all 13 files from `deliverable/` (including `lean/`) into `studies/physics-axiom-deletion/` (NEVER copy `.lake/` or `*.olean` caches!).
2. Apply the ONLY pre-ship fix from `AUDIT_FLASH_VERDICT.md`:
   - In `studies/physics-axiom-deletion/AXIOM_DELETION_PHYSICS_REPORT.md` around line 64, replace the A4 cliché `"stated plainly"` (or rephrase that sentence cleanly in direct, grounded prose with zero clichés, zero em-dashes U+2014).
   - Regenerate `SHA256SUMS` inside `studies/physics-axiom-deletion/` covering all deliverable files (same file set as before, excluding `SHA256SUMS`) and verify `sha256sum -c SHA256SUMS` passes 13/13 exit 0!
3. Run verification checks inside `studies/physics-axiom-deletion/`:
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` on `README.md`, `FINDINGS.md`, and `AXIOM_DELETION_PHYSICS_REPORT.md` — ALL THREE MUST EXIT 0 (0 failures)!
   - Confirm forbidden-string grep returns ZERO hits across `studies/physics-axiom-deletion/`: `/home/`, `shahid`, `LPI-`, `SOP-`, `Track S`, `CS-`, `EXP-Q`, `AUDIT-`, U+2014 em-dashes, and model/vendor/CLI names.
   - Run `python3 -I -B verify_axiom_deletion.py` (or `run_all.py`) and confirm 17 models pass, 31 negative controls rejected, 0 bare asserts.
4. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first, then draft `/tmp/pr_body_phys_axdel.md` in crisp, grounded, Raz-clean prose:
   - Zero em-dashes (U+2014), zero internal IDs, zero `/home/` paths, zero hype.
   - Highlight the verified exact results:
     - 200 Lean 4 theorems (`116` in `lean/AxiomDeletionPhysics.lean` + `84` in `lean/ExactRing.lean`), fresh kernel replay via `leanchecker --fresh`, axiom footprint at most `{propext, Quot.sound}` (77 zero-axiom, 118 `[propext]`, 5 `[propext, Quot.sound]`, zero `Classical.choice`, zero `sorry`, zero custom axioms).
     - Exact necessary and sufficient characterization of reversible-plus-friction (GENERIC) velocity fields: $F = J e + M s$ reaches exactly those $F$ satisfying $F \cdot e = 0$ and ($F \cdot s > 0 \lor F = 0 \lor (F \cdot s = 0 \land e \nparallel s)$), with the skew part needed strictly on nonzero reversible motion.
     - Exact force-deletion rotational impossibility ($M \ge 0$, $H$ symmetric, $M H M H x = -\omega x$ with $\omega > 0 \implies x = 0$, so $v \times b = -M H v$ for all $v \implies b = 0$), degeneracy characterizations ($M e = 0$ iff First Law for all $s$; $J s = 0$ iff Second Law for all $e$), clock/horizon metric separation, discrete shell bounds $2/(N^2+1) \le d \le 8/N^2$, open-orbit drift vs in-plane return, and non-uniformity of the lossless wave limit.
     - 17 exact rational models passing, 31/31 tampered controls rejected for pre-named reasons, byte-identical across 3 Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`), `13/13 SHA256SUMS OK`.
   - End `/tmp/pr_body_phys_axdel.md` with the exact once-per-thread footer:
     `> Automated posting by agentic team with human oversight.`
   - Verify `/tmp/pr_body_phys_axdel.md` passes `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/pr_body_phys_axdel.md --dupes --strict` with 0 failures!
5. Commit cleanly, push `study/physics-axiom-deletion`, and open the PR against `main` via `gh pr create --repo [REDACTED_SECRET:private_org_ref] --base main --head study/physics-axiom-deletion --title "Add physics axiom-deletion study and exact reversible-plus-friction characterization" --body-file /tmp/pr_body_phys_axdel.md`.
6. Live verification:
   - Read back the live PR body via `gh pr view <num> --repo [REDACTED_SECRET:private_org_ref] --json body --jq .body > /tmp/live_pr_body_phys_axdel.md` and verify `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/live_pr_body_phys_axdel.md --dupes --strict` exits 0!
   - Check CI status (`gh pr checks <num> --repo [REDACTED_SECRET:private_org_ref]`, waiting up to ~120s for checks to finish).
   - Clean up `/tmp/ship_lpi378_physics` and `/tmp/*phys_axdel*`.
7. Write a concise receipt to:
   `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi378_physics_axiom_deletion/NANO_SHIP_LPI378_PHYSICS_RECEIPT.md`
   containing: PR URL, PR number, branch, commit SHA, `SHA256SUMS` result, `apros` local+live gate results, and exact CI check states.
