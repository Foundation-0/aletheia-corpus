# W20-CREATE-DIFFUSION-REPO: Create `Moissanite-Labs/diffusion` + Initial Verified PR

You are creating ONE clean, dedicated public repository **`Moissanite-Labs/diffusion`** under the `Moissanite-Labs` GitHub organization, configuring standard org hygiene (branch protection, Breakthrough Tracker Issue #1, `apros`-passing README), and opening **PR #1** capturing our verified synchronous scan-cycle diffusion, fluid relaminarization, loop-invariant, and bare-metal C++20 Silicon-Mirror work.

## 0. Mandatory Style & Rules to Read First
Read before authoring any public markdown (`README.md`, docs, Issue #1, PR #1):
1. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
2. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/clean-writing.md`
3. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md`

Also inspect existing org repo conventions quickly (e.g., `gh repo view Moissanite-Labs/hone`, `gh api repos/Moissanite-Labs/hone/branches/main/protection` if accessible, and check local clone layout under `[REDACTED_SECRET:unix_home_path]/Projects/`).

## 1. Pre-Creation Checks (Fail-Closed)
1. Run the daily repo rate-limit guard:
   ```bash
   PYTHONDONTWRITEBYTECODE=1 python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/repo_rate_limit_guard.py" --requested 1
   ```
   Confirm `"allowed": true`.
2. Confirm `Moissanite-Labs/diffusion` does NOT already exist via `gh repo view Moissanite-Labs/diffusion`.
3. Verify git authorship settings for ALL commits:
   `GIT_AUTHOR_NAME="Ahraz Arifuddin"`, `GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com"`,
   `GIT_COMMITTER_NAME="Ahraz Arifuddin"`, `GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"`.

## 2. Create `Moissanite-Labs/diffusion` and Initialize `main`
1. Create public repo `Moissanite-Labs/diffusion`:
   - Description (zero em dashes, zero internal IDs): `"Synchronous scan-cycle diffusion, fluid relaminarization operators, and bare-metal C++20 engines."`
   - Clone into `[REDACTED_SECRET:unix_home_path]/Projects/Moissanite-Labs/diffusion` (create parent directory if needed; check if sibling clones live in `[REDACTED_SECRET:unix_home_path]/Projects/Moissanite-Labs/`).
2. Commit initial scaffold on `main`:
   - `LICENSE` (MIT License, Copyright 2026 Ahraz Arifuddin / Moissanite Labs)
   - `.gitignore` (ignore `__pycache__/`, `*.pyc`, `*.o`, `*.so`, `*.splits`, compiled binaries `cpp20/stage1_dssc/dssc_stage1`, `cpp20/stage2_neural/dssc_stage2_neural`, `.cache/`, `*.log`)
   - `README.md` written cleanly in Raz's voice (`apros` + `clean-writing.md`):
     - Clearly explains what this repository is: treating diffusion models as synchronous global scan cycles with formal control-theoretic stability (anti-Zeno hysteresis latches, priority-DAG interlocks, simultaneous KKT barrier projections), four-operator fluid relaminarization (Reynolds-Orr bypass damping, Helmholtz-Hodge curl removal, honeycomb transverse damping dual to RMSNorm radial annihilation, hyperviscosity), and bare-metal C++20 execution aligned to hardware memory hierarchies.
     - Summarizes verified exact-rational checks (`420/420` across 6 standalone pure-diffusion/flow/loop/relaminarization/silicon-mirror suites), the `435`-pair operator-ordering audit, and the Stage-1 C++20 engine (`447x` to `757x` measured speedups over Python with bit-exact `0` parity diff and `100/100` gates; plus Stage-2 real neural C++20 if already complete!).
     - Gives exact quickstart commands (`make test` / `bash tests/run_all.sh`).
     - ZERO internal IDs (`LPI-*`, `W19`, `W20`, `Track S*`, `EXP-*`, `SOP-*`, `CS-*`, `KG-*`, `AUDIT-*`), ZERO `[REDACTED_SECRET:unix_home_path]` paths, ZERO em dashes!
3. Push `main` cleanly.
4. Check CodeQL default setup (`gh api repos/Moissanite-Labs/diffusion/code-scanning/default-setup`) and apply standard `main` branch protection matching sibling `Moissanite-Labs` repos (require pull requests on `main`, block force pushes; keep practical for solo/org PR workflow without blocking merges needlessly).
5. Open **Issue #1: Breakthrough Tracker** summarizing verified operator families, exact-rational test coverage, `435`-pair destructive-interference obstructions, and bare-metal C++20 benchmarks (clean public prose, `apros`-gated, zero em dashes, zero internal IDs).

## 3. Open PR #1 (`feat/dssc-relaminarization-cpp20-foundation`)
Create branch `feat/dssc-relaminarization-cpp20-foundation` from `main` and populate clean, self-contained, thoroughly sanitized research code and documentation from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/`:

### Repository Layout for PR #1
- `docs/ARCHITECTURE_DSSC_LAMINAR_PLC.md`:
  - Clean public edition derived from `ARCHITECTURE_SPEC_W19_LAMINAR_PLC_DSSC.md` (sanitized of all internal IDs `W19`, `LPI-*`, `Track S*`, `SOP-*`, `CS-*`, `KG-*`, `EXP-*`, `[REDACTED_SECRET:unix_home_path]` host paths, and em dashes!).
- `docs/OPERATORS_AND_OBSTRUCTIONS.md`:
  - Concise, dense technical reference consolidating the 6 pure diffusion/control/relaminarization/loop/silicon-mirror findings (DSSC & PLC anti-Zeno + interlock DAG livelock; 4-operator relaminarization; Hone/Verge Lyapunov & cross-channel loop invariants; Thomson = Dirichlet = Benamou-Brenier energy + `128x` SRAM cliff + `K* = 3/2` external codec crossover; `435`-pair non-commutativity & destructive-interference table). Note: DO NOT include `intellect4` here (it is an autoregressive MoE quant audit and does not belong in `diffusion`).
- `verifiers/`:
  Clean standalone copies of the 6 pure diffusion/flow/loop/relaminarization/silicon-mirror exact-rational verifier scripts (`420` total exact-rational checks, zero bare `assert`s, zero `[REDACTED_SECRET:unix_home_path]` paths, zero internal IDs):
  1. `verify_diffusion_operators.py` (159 checks)
  2. `verify_flow_plc_diffusion_operators.py` (31 checks)
  3. `verify_flow_plc_livelock_peel.py` (32 checks)
  4. `verify_hone_verge_diffusion_loops.py` (76 checks)
  5. `verify_relaminarization_diffusion_operators.py` (73 checks)
  6. `verify_silicon_mirror_diffusion.py` (49 checks)
  Verify each script runs cleanly under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` from inside the repo root with ZERO external scratch path dependencies! (If any script reads a local file or prints an internal ID/path, clean that cleanly without altering any mathematical check!)
- `cpp20/stage1_dssc/`:
  - `dssc_stage1.cpp` (sanitized of any internal IDs/host paths; zero changes to math/kernels!)
  - `dssc_stage1_pyref.py`
  - `verify_dssc_stage1.py` (adjusted to work relative to its directory with zero hardcoded `[REDACTED_SECRET:unix_home_path]` paths!)
  - `Makefile` compiling `dssc_stage1` with `g++ -std=c++20 -O3 -march=native -fopenmp -ffp-contract=off -Wall -Wextra -Werror`
  - `RESULTS_STAGE1.md` (clean benchmark & parity summary table derived from `REPORT_W19_CPP20_DSSC_STAGE1.md`, zero em dashes, zero internal IDs).
  - **DO NOT commit compiled ELF binaries (`dssc_stage1`) or `__pycache__`.**
- **Check Stage-2 Neural (`dssc_stage2_neural_cpp20/`):**
  - Check if `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W19_CPP20_DSSC_STAGE2_NEURAL.md` already exists and shows PASS.
  - If YES, ALSO include `cpp20/stage2_neural/` (`dssc_stage2_neural.cpp`, `verify_stage2_neural.py`, `Makefile`, `RESULTS_STAGE2.md`, strictly source + reproducible harness, NO ELF binary and NO multi-MB `.splits` dumps!).
  - If NO (still running), ship PR #1 cleanly with Stage-1 + all 6 verifiers + docs, and note in PR #1 that Stage-2 neural C++20 follows in PR #2.
- `Makefile` & `tests/run_all.sh`:
  - `bash tests/run_all.sh` runs all 6 Python verifiers (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` -> `420/420` PASS), builds `cpp20/stage1_dssc` cleanly with `-Wall -Wextra -Werror`, and executes `verify_dssc_stage1.py` (`100/100` PASS), plus Stage-2 if included!

## 4. Mandatory Pre-Push Gates (ALL Must Pass!)
1. Run `bash tests/run_all.sh` inside `[REDACTED_SECRET:unix_home_path]/Projects/Moissanite-Labs/diffusion` and confirm exit `0` with ALL exact-rational and C++20 checks passing (remember to `make clean` before `git add` so no ELF binaries or temp files are committed!).
2. Run hygiene grep across the entire repo tree (`git ls-files`) confirming:
   - `0` matches for `[REDACTED_SECRET:unix_home_path]`, `LPI-`, `W19`, `W20`, `Track S`, `EXP-Q`, `SOP-`, `CS-`, `KG-`, `AUDIT-`, `chabi`, or API keys/tokens.
   - `0` compiled ELF binaries, `0` weight files (`*.safetensors`, `*.gguf`, `*.pt`, `*.bin`), `0` `__pycache__`.
   - `0` bare `assert ` statements in Python files.
3. Run fail-closed `verify_apros_gate.py --dupes` on EVERY markdown file (`README.md`, `docs/*.md`, `cpp20/**/RESULTS_*.md`, plus drafted `ISSUE_1.md` and `PR_1_BODY.md` in scratch before posting):
   ```bash
   PYTHONDONTWRITEBYTECODE=1 "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes ...
   ```
   MUST EXIT `0` (`0` em dashes, `0` violations)!
4. Push `feat/dssc-relaminarization-cpp20-foundation` and open PR #1 with `gh pr create --repo Moissanite-Labs/diffusion ...` using the `apros`-gated PR body.

## 5. Deliverable Receipt
Write a concise receipt (`<=18 lines`) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W20_CREATE_DIFFUSION_REPO.md`
Include:
- Repo URL, Issue #1 URL, PR #1 URL, branch name, HEAD commit SHA
- `repo_rate_limit_guard.py` verdict (`allowed: true`)
- Branch protection status on `main`
- Exact test results (`420/420` exact-rational, `100/100` Stage-1 C++20, whether Stage-2 was included)
- Exact `verify_apros_gate.py --dupes` exit code (`0`) and hygiene grep count (`0`).
