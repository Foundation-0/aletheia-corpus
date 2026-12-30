# Task: Excavate `Foundation-0/continuum#102`, Open Collaborative Draft PR on `Foundation-0/continuum`, and Inventory Non-ML Target Repos (`gravity`, `physics0`, etc.)

## Strict Guardrails (Host, Hygiene, Law 4, SOP-24 `apros`)
- **CPU / Network ONLY (`CUDA_VISIBLE_DEVICES=""`).** An RTX 3080 GPU job (`LPI-420` Blueprint E) is active (`heavy=held`). **DO NOT run `lake`, `lake build`, `lean`, `leanchecker`, or touch GPU!**
- **DO NOT modify `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/continuum/`!** Use a fresh task-local clone/worktree inside:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/ship_work/` (NEVER `/tmp`).
- **MANDATORY `apros` (`SOP-24`) BEFORE ANY GITHUB WRITE:**
  1. Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` AND `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md` verbatim before drafting ANY public markdown, README, study note, or PR body!
  2. Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict <file>` on EVERY public markdown file and the Draft PR body — MUST return **0 errors / 0 warnings (`0/0`)**!
  3. **ZERO** internal IDs (`LPI-*`, `SOP-*`, `EXP-Q*`, `Track A`, `Track B`, `T1`-`T4`, `K-06`, `AUDIT-*`, `CS-*`, `#8xxx`, model/CLI/vendor names like `Opus`, `Astra`, `Claude`, `Codex`, `Hermes`, `Gemini`!), **ZERO** `[REDACTED_SECRET:unix_home_path]` or local unix home paths, **ZERO** em dashes (`—`), **ZERO** secrets, **ZERO** `__pycache__`, `WEIGHTS=0`, **ZERO** `Co-Authored-By`.
  4. Git commit author MUST be `shahid arifuddin <shahid@askaconsult.com>`.
- **Law-4 Radical Honesty in the Draft PR:**
  - Explicitly mark this PR as a **Work-in-Progress Draft PR** for collaboration alongside `#101` and `#102`.
  - Clearly label exact verification scope:
    - Exact symbolic verification script (`verify_pr101_math.py`: 110/110 checks across `-I -B`, `-I -O -B`, `-I -B -W error`, plus 21/21 planted-error mutation tests in `mutation_test_pr101.py`) — re-run ALL checks inside the clean staged directory BEFORE committing to prove 100% standalone pass!
    - Explicitly state that the linearized flat-space vacuum instability calculation (both the 4x4 model and Bianconi's three-block vacuum action) is currently undergoing an independent zero-shared-code re-check and literature/prior-art audit (so it is flagged as provisional/WIP until that check lands).
    - Explicitly state that the Pure-Init Lean 4 blueprint is staged as specification only (zero Lean files compiled yet in this draft commit; Lean formalization will follow in a subsequent commit on this Draft PR).

## Step 1: Full T⁰ Read of `Foundation-0/continuum` Draft PR `#102` + Inventory Non-ML Public Repos
1. Fetch full metadata, body, comments, commit log, CI status, and full file list + diff of `Foundation-0/continuum` PR `#102` (`gh pr view 102 --repo Foundation-0/continuum --json ...`, `gh pr diff 102 --repo Foundation-0/continuum`) into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/pr102_snapshot/`. Read every changed file in `#102` so you know:
   - Exact branch, base branch (is `#102` based on `main` or `#101`?), and exact file paths added/edited by `orda-aska` (ensure **ZERO path collision** with `#101` or `#102`!).
   - What `orda-aska` already solved, proved, or left open in `#102` vs our independent analysis in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/track_a_opus56/OPUS56_LPI421_TRACK_A_REPORT.md`!
2. Enumerate public non-ML repos across our 6 orgs (`Foundation-0`, `aska-physical`, `siliconcordat`, `Moissanite-Labs`, `Proven-Commons`, `ahrazzle`) matching `continuum`, `gravity`, `physics0`, `definition`, `math0`, or adjacent physics/math repos (`gh repo list <org> --visibility public --limit 100 --json name,description,defaultBranchRef,pushedAt,url`). Also check open PRs & breakthrough tracker issues on `gravity` and `physics0` (and any matching physics repos) so we have a complete, exact target inventory for the next cross-repo wave!

## Step 2: Cleanly Package & Verify Our Collaborative Body of Work on `Foundation-0/continuum`
1. Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/track_a_opus56/OPUS56_LPI421_TRACK_A_REPORT.md`, `verify_pr101_math.py`, `mutation_test_pr101.py`, and `LEAN4_BLUEPRINT_PR101.md`.
2. Shallow-clone `Foundation-0/continuum` (`git clone --depth 1 --single-branch --branch main https://github.com/Foundation-0/continuum.git ship_work/continuum_draft` — keep disk footprint minimal!) and create a clear branch like `wip/entropic-madelung-obstructions-and-peel` (or match `#102`'s base branch cleanly if `#102` targets `#101`).
   - NOTE: Also check `python3 -I -B -c "import sympy"` first; if `sympy` is not in system python3, check `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3` (`CUDA_VISIBLE_DEVICES=""`) — do NOT create a new virtualenv on disk!
3. Create a clean, non-colliding directory under `studies/entropic-madelung-equilibrium/analysis/` (verify this exact path does NOT collide with ANY file in `#101` or `#102`! If `#102` uses `analysis/`, pick `studies/entropic-madelung-equilibrium/obstruction-resolution/` or similar clean non-colliding subfolder!).
4. Place strictly clean, standalone, hygiene-verified files in that directory:
   - `README.md` (crisp overview, verification receipts, relation to `#101` and `#102`, honest WIP scope — passes `verify_apros_gate.py --dupes --strict` `0/0`!),
   - `REPORT.md` (clean public edition of our full mathematical analysis: the 3 algebraic obstructions + exact resolution, honest completion of Turns 20–22, provisional flat-space linearized stability check explicitly marked pending independent cross-check, exact finite-resolution coarse-graining / Mori-Zwanzig / GENERIC separation theorems, and typed bridges to `continuum` & `definition` — strictly stripped of ALL internal IDs, model/CLI names, `[REDACTED_SECRET:unix_home_path]` paths, and em dashes; passes `verify_apros_gate.py --dupes --strict` `0/0`!),
   - `LEAN4_BLUEPRINT.md` (clean public edition of the Pure-`Init` Lean 4 specification — stripped of internal IDs/host paths/em dashes; passes `verify_apros_gate.py --dupes --strict` `0/0`!),
   - `verify_entropic_madelung.py` (clean standalone copy of `verify_pr101_math.py` with zero internal IDs, zero hardcoded local paths, zero bare `assert`s — verify standalone execution under R4 3/3 `-I -B`, `-I -O -B`, `-I -B -W error` = 110/110 PASS, byte-identical stdout!),
   - `mutation_test_entropic_madelung.py` (clean standalone copy of `mutation_test_pr101.py` pointing to `verify_entropic_madelung.py` — verify 21/21 planted errors caught!),
   - `SHA256SUMS` covering all committed files in the new directory (`sha256sum -c SHA256SUMS` 100% OK).
5. **Pre-Push Audit Checklist (MUST ALL PASS BEFORE `git push`):**
   - Check `rg` across ALL staged files for `/home/`, `shahid`, `LPI-`, `SOP-`, `EXP-Q`, `Track A`, `Track B`, `Opus`, `Astra`, `Claude`, `Codex`, `Hermes`, `Gemini`, `—` (em dash), `assert ` (bare asserts in Python), secrets/tokens -> MUST BE **0 HITS**!
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict` on every `.md` file + Draft PR body file (`pr_body.md`) -> MUST BE **0/0**!
   - Re-run `verify_entropic_madelung.py` (R4 3/3: `-I -B`, `-I -O -B`, `-I -B -W error`, using `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3` ONLY if `sympy` is in that venv or check `python3 -I -B -c "import sympy"`, zero GPU `CUDA_VISIBLE_DEVICES=""`) + `mutation_test_entropic_madelung.py` -> confirm 110/110 PASS + 21/21 caught + zero `__pycache__`!
   - Verify `git status`, `git diff --stat`, and author `shahid arifuddin <shahid@askaconsult.com>`, zero `Co-Authored-By`.

## Step 3: Push Branch & Open Collaborative Draft PR on `Foundation-0/continuum`
1. Push the branch cleanly to `origin` (`git push -u origin <branch>`).
2. Open a **Draft PR** via `gh pr create --repo Foundation-0/continuum --draft --base main --head <branch> --title "..." --body-file ...`:
   - Explicitly reference `#101` and `#102` (noting exact convergence/complementary findings against `orda-aska`'s `#102`!).
   - Keep the PR body concise, technically sharp, Law-4 honest, and `verify_apros_gate.py --dupes --strict` `0/0` clean!
3. Do NOT push to `gravity` or `physics0` yet in this task — save the exact inventory and cross-repo routing plan for those repos in the deliverable report so we publish to `gravity` / `physics0` cleanly right after Strike 0 confirms/refines Section 1.5!

## Required Deliverable
Write a crisp receipt report to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/continuum_pr101_equilibrium/DRAFT_PR_AND_NONML_REPOS_RECEIPT.md`
Start line 1 with `# VERDICT: DRAFT_PR_OPENED` (or `# VERDICT: BLOCKED`). Include:
1. Live Draft PR URL, PR number, branch name, commit SHA, exact file list + `SHA256SUMS`, `apros 0/0` receipt, and R4 3/3 `110/110` + `21/21` mutation receipt.
2. Concise T⁰ comparison of `orda-aska`'s Draft PR `#102` vs our Draft PR (shared findings, complementary results, zero file collision verified).
3. Exact inventory of our non-ML target repos (`gravity`, `physics0`, `definition`, `math0`, etc.: exact owner/repo URL, default branch, open PRs/tracker issues, and which verified pieces map cleanly to each repo once Strike 0 + Lean 4 compile!).
