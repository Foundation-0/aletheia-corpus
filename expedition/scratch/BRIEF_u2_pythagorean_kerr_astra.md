# Mission: Exact Classification of Subextremal Pythagorean-Spin Kerr Algebraic-Unit Family & Follow-Up PR to Foundation-0/fractals

## Context & Starting Portals
During depth-2 testing of the Kerr superradiance cubic caustic from `Foundation-0/fractals#68` (branch `feat/kerr-superradiance-cubic-caustic`, SHA `e884cf35`), the hypothesis that algebraic-unit boundaries were isolated to the extremal spin curve ($\chi = 1$) was cleanly **falsified** on rational spins:
- Local primary data:
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/physics_offensive/wave3_unlocks/U1_U5_EXACT_VERDICTS.json`
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/physics_offensive/wave3_unlocks/U1_U5_REPORT.md`
  - Inspect all probe scripts in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/physics_offensive/wave3_unlocks/` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/physics_offensive/wave2_fractals_physics0/`.
- Known witness already verified: `48` subextremal algebraic-unit boundaries found, including the Pythagorean-spin witness
  `(n, m, t, chi) = (2, 1, 3/4, 24/25) -> lower root = (3 - sqrt(5))/2 = phi^{-2}` (norm `+1`).
- Also inspect `Foundation-0/fractals#68` and `Foundation-0/fractals#69` via `gh pr view` to get the exact polynomial conventions, directory layout, CI setup, and ensure **100% disjoint branch and file paths** (zero merge conflicts with `#68` or `#69`).

## Scientific Goals (Exact Arithmetic Only — Zero Floats in Core Proofs)
1. **Exact Formulation & Extraction:**
   - Extract the exact Kerr superradiance boundary polynomial $P_{n,m,t,\chi}(\alpha)$ (and all related exact invariants) from `Foundation-0/fractals#68` and `U1_U5_EXACT_VERDICTS.json`.
   - Reproduce and verify all `48` known subextremal witnesses exactly over $\mathbb{Q}$ / quadratic fields $\mathbb{Q}(\sqrt{D})$ (`0` floats).
2. **Complete Algebraic & Diophantine Classification Theorem:**
   - Perform an expectation-mismatch inversion: WHY did extremal isolation fail on rational spins, and specifically on Pythagorean spins $\chi = \frac{2uv}{u^2+v^2}$ (where $\sqrt{1-\chi^2} = \frac{u^2-v^2}{u^2+v^2} \in \mathbb{Q}$)?
   - Prove the **exact necessary and sufficient conditions** for rational $(n, m, t, \chi)$ (both Pythagorean $\chi \in (0,1)$ with $\sqrt{1-\chi^2} \in \mathbb{Q}$ and general rational $\chi \in (0,1)$ — check whether non-Pythagorean rational $\chi$ can ever occur or are algebraically obstructed!) to yield a **quadratic algebraic unit** (norm $+1$ or norm $-1$, i.e., minimal polynomial $\alpha^2 + b\alpha \pm 1 = 0$) or a **cubic algebraic unit** of the Kerr superradiance equation.
   - Separate **norm $+1$** vs **norm $-1$** units:
     - Notice `(3 - sqrt(5))/2 = phi^{-2}` has norm `+1` (square of the extremal golden unit `phi^{-1}` of norm `-1`).
     - Does norm `-1` exist subextremally, or is there an exact arithmetic / sign / residue / norm obstruction? Prove whichever holds with minimal counterexamples or exact certificates!
     - Classify ALL quadratic real algebraic units $\alpha^2 - k\alpha \pm 1 = 0$ (e.g., $k=3 \implies \phi^{-2}$, $k=4 \implies 2-\sqrt{3}$ [Hagedorn!], $k=2 \implies \sqrt{2}-1$ [Ising!], etc.) that actually occur vs are forbidden on the subextremal Kerr locus! (Look carefully: does $2-\sqrt{3}$ or $\sqrt{2}-1$ appear, or is there a sharp Diophantine selection rule on $k$?)
   - Determine whether the subextremal algebraic-unit locus contains **infinite parameterized families** (explicit rational / Pell / elliptic / conic curves in $(n, m, t, \chi)$) and/or sporadic points, and verify their relation to the fold caustic $\chi_* = \frac{24\sqrt{6}\,nm}{27m^2 + 32n^2}$.
   - Characterize exact modular obstructions (analogous to the mod-9 irreducible cofactor obstruction in `#68`) and test whether the 48 points are an exhaustive slice of an explicit infinite classification family.
3. **Adversarial Verification, 0-Shared-Code Oracle, Matched Nulls & Mutant Kill Suite:**
   - Implement exact-$\mathbb{Q}$ / exact-$\mathbb{Z}$ verifier scripts (pure `fractions.Fraction`, `int`, `math.isqrt`; SymPy optional for symbolic sanity only, core verifier must pass standalone with stdlib Python).
   - Zero bare `assert`s anywhere (use explicit checks raising `AssertionError(...)` so `-O` never strips checks).
   - Include a 0-shared-code independent crosscheck oracle (e.g., Sturm / resultant / norm / direct polynomial division & exact radical substitution).
   - Include matched nulls (non-Pythagorean spins, wrong branch/sign perturbations, perturbed $\chi$ off the curve) AND a deliberate **mutant kill suite** (at least 10 distinct algebraic mutants that MUST be rejected).
   - Pass **3x R4 parity**:
     - `python3 -I -B <verifier>`
     - `python3 -I -O -B <verifier>`
     - `python3 -I -B -W error <verifier>`
     with `0` failures and `PYCACHE=0`.
4. **Local Deep-Why & Neighbor Analysis (Local Scratch Only — NOT in Public Repo):**
   - Write a thorough `SOP-27` Why-Peel (`L0 ->` physical/mathematical bedrock stop) + `LPI-95` Neighbor Excavation (`U-1..U-5` next-step gates) to:
     `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/physics_offensive/wave4_u2_pythagorean_kerr/SOP27_WHY_PEEL_U2_PYTHAGOREAN_KERR.md`
   - Also save exact machine-readable classification certificates/verdicts to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/physics_offensive/wave4_u2_pythagorean_kerr/PYTHAGOREAN_KERR_CLASSIFICATION.json`.
5. **Ship Clean Follow-Up PR to `Foundation-0/fractals`:**
   - First read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` (and `source-examples.md` if present) and apply Raz's voice strictly to all public markdown, docstrings, comments, and the PR description.
   - Clone `Foundation-0/fractals` to `$HOME/.cache/aletheia-work/wave4-u2-pythagorean-kerr` from `main`.
   - Check open PRs `#68` and `#69` file lists via `gh pr view` to guarantee **0 overlapping files** and **0 merge conflicts**.
   - Create branch `feat/kerr-subextremal-pythagorean-units`.
   - Place the new proof report, exact verifier, independent crosscheck/mutant suite, and JSON certificate in a clean, self-contained, disjoint folder/files matching the repo's layout (and integrate cleanly with repo CI if appropriate).
   - **STRICT PUBLIC HYGIENE (Verify with automated grep before pushing):**
     - ZERO internal IDs (`LPI-`, `SOP-`, `EXP-`, `CS-`, `U-1`..`U-5`, `AUDIT-`, `Track S`, `Wave `, `K-06`..`K-15`, `KG-`).
     - ZERO host paths (`/home/`, `/Users/`, `.gemini/`, `expedition/`).
     - ZERO AI model, vendor, CLI, or agent names (`Claude`, `Codex`, `Gemini`, `Astra`, `GPT`, `Anthropic`, `OpenAI`, `Savant`, `Aletheia` internal machinery, `Co-Authored-By`).
     - ZERO secrets, ZERO weights (`WEIGHTS=0`), ZERO `__pycache__` (`PYCACHE=0`), ZERO Lean builds (`LAKE_BUILDS=0`), ZERO GPU (`GPU_RUNS=0`).
   - Commit with author `Ahraz Arifuddin <shahid@askaconsult.com>`.
   - Push branch and open PR via `gh pr create -R Foundation-0/fractals ...` (referencing `#68` naturally as the companion extremal Kerr caustic work without any internal IDs).
   - Verify remote commit SHA and check initial CI status if available.
6. **Mandatory Cleanup & Receipt:**
   - Remove `$HOME/.cache/aletheia-work/wave4-u2-pythagorean-kerr` via Python `shutil.rmtree` and verify it no longer exists (`CLEANUP_OK=YES`).
   - Write a concise receipt (<=25 lines) to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/wave4_u2_pythagorean_kerr_receipt.txt` containing:
     `PR_URL`, `BRANCH`, `SHA`, `CHECKS_TOTAL`, `WITNESSES_48_REPRODUCED`, `NORM_PLUS1_AND_MINUS1_SUMMARY`, `INFINITE_FAMILY_SUMMARY`, `CROSSCHECKS`, `MUTANTS_KILLED`, `R4_PARITY`, `CORE_FLOATS=0`, `BARE_ASSERTS=0`, `HYGIENE=PASS`, `SOP27_PATH`, `JSON_PATH`, `LAKE_BUILDS=0`, `GPU_RUNS=0`, `CLEANUP_OK=YES`.
