# Stage Lean v4.35.0 PR for 1337isnot1337/solved-conjectures: Fast JL 6-Step V^T D V Boosting + 5-Step Optimality Wall

We have an already-proved, 115-theorem, zero-`sorry`, zero-axiom Pure-`Init` Lean 4 formalization of the Fast JL Walsh-block $V^\top D V$ boosting recurrence (`a_{n+1} = 2 a_n - 1/4096` reaching $\ge 1/4$ in **6 steps** instead of the baseline 9 steps, PLUS an exact optimality wall proving **5 steps cannot reach $1/4$** under any strict sub-doubling step $A_{n+1} < 2 A_n$ from $A_0 = 32$) live in `Foundation-0/math0` PR `#290` (`feat/fast-jl-walsh-block-boosting-and-submatrix-walls`, commit `7d739207`), AND its source files are locally available or fetchable from `Foundation-0/math0`.

Your task is to prepare a clean, CI-passing PR branch for `1337isnot1337/solved-conjectures` adding Lean `v4.35.0` verification and the 6-step sharpening + 5-step impossibility wall for `results/fast-johnson-lindenstrauss/` (currently status `⬜` no Lean verification!).

## Steps (Follow `solved-conjectures/AGENTS.md` Strictly!)
1. **Locate / Clone Repo & Read Rules:**
   - Check if `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/solved_conjectured_1337/repo` exists (if not, shallow clone `https://github.com/1337isnot1337/solved-conjectures.git` with `main` and `research`, and add remote `fork https://github.com/ahrazzle/solved-conjectures.git`).
   - Read `AGENTS.md`, `results/fast-johnson-lindenstrauss/` (`README.md`, `embedding.md`, `power.md`, `audit.md`, `check.py`), `lean/lakefile.*`, `lean/lean-toolchain` (`v4.35.0`), and recent Lean PRs/commits (`git log -n 8 --oneline origin/research` and `origin/main`) to follow the EXACT conventions of the repo (branch base `research` vs `main`, module naming under `lean/Conjectures/...` or wherever verified results live, docstring format, `lean-status` / `README.md` / `CONTENTS.md` / `HISTORY.md` updates if required!).
2. **Fetch Our Verified Fast JL Lean Source:**
   - Retrieve our verified Lean files from `Foundation-0/math0` branch `feat/fast-jl-walsh-block-boosting-and-submatrix-walls` (via `git show` from local math0 clone or `gh api` / sparse fetch into `/tmp/` — NEVER leave stray files in `solved-conjectures/repo`).
   - Inspect how our theorems map directly onto `results/fast-johnson-lindenstrauss/power.md`, `embedding.md`, and `check.py`!
   - **CRITICAL HONESTY RULE (Law 4):** State clearly what is formalized in Lean (`V^T D V` boosting recurrence sharpening `9 -> 6` steps, exact 5-step optimality wall, submatrix/spectral step algebra, rational witnesses) vs what remains in the paper markdown (e.g., if full randomized sub-Gaussian tail / FFT runtime is not formalized in Lean, mark the Lean status accurately per `AGENTS.md` — e.g. partial Lean verification of the boosting core & sharpening, NEVER mislabel partial as full!).
3. **Port & Compile Under Lean `v4.35.0`:**
   - Create clean branch `feat/fast-jl-boosting-lean` from the appropriate base branch (`origin/research` if `AGENTS.md` directs work PRs to `research`, or `origin/main` — check `AGENTS.md` carefully and report which!).
   - Port the Lean files to compile cleanly with ZERO errors, ZERO warnings, ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, standard axioms only (`#print axioms`) under `solved-conjectures`'s exact `lean/lean-toolchain` (`v4.35.0`)!
   - Note: check if `elan` has `v4.35.0` installed (`PATH="$HOME/.elan/bin:$PATH"`); check if `lean/.lake` needs a targeted build ONLY of our new module (avoid rebuilding all of Mathlib if not needed! If our files are Pure-`Init` with zero Mathlib imports, `lake build Conjectures.FastJohnsonLindenstrauss` should compile in **seconds**!).
4. **Run ALL Repo Pre-Merge CI Checks:**
   - Run the repo's exact verification scripts referenced in `AGENTS.md` / `.github/workflows/`:
     - `check_readme_verification.py` (if present)
     - `check_lean_docs.py` (if present)
     - `check_github_math.py --changed-since origin/<base>` (if present)
     - `test_build_site.py` / `build_site.py` / `check_site.py` (if present and fast)
   - Verify author/committer is `Ahraz Arifuddin <ahraz.arifuddin@gmail.com>`, ZERO `Co-Authored-By`, ZERO internal tracking IDs (`LPI-*`, `EXP-*`, `SOP-*`, `math0#290` unless linking publicly as `Foundation-0/math0#290`), ZERO `/home/` leaks (`RG_EXIT=1`).
   - Do **NOT** push yet! Commit cleanly on the local branch `feat/fast-jl-boosting-lean` and stop so we can run a quick blinded cross-family check before pushing and opening the `apros` PR.
5. **Receipt (`<=30L`):**
   Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/solved_conjectured_1337/RECEIPT_FASTJL_UPSTREAM_STAGE.md` with:
   - target base branch (`research` or `main`, quoting `AGENTS.md`)
   - commit SHA & exact files changed (`git diff --stat`)
   - `lake build` exit code, timing, warning count, theorem count, `#print axioms`
   - exact pass/fail of every repo CI script (`check_lean_docs.py`, `check_github_math.py`, `check_readme_verification.py`, `check_site.py`)
   - honest scope summary (partial vs full verification status per `AGENTS.md`) & leak scan `RG_EXIT=1`.
