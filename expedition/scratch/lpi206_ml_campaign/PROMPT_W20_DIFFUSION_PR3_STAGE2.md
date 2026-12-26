# W20-DIFFUSION-PR3-STAGE2: Open PR #3 on `Moissanite-Labs/diffusion` (Stage-2 Neural C++20 + Honest Surprise Peel + 537,983 Exact Checks)

You are opening a clean, independent **PR #3** on `https://github.com/Moissanite-Labs/diffusion` capturing the verified Stage-2 bare-metal C++20 AVX-512 real neural experiments AND the complete four-test surprise peel (`537,983` exact integer/rational checks per run), AND posting a concise progress comment on Breakthrough Tracker Issue #1 (`https://github.com/Moissanite-Labs/diffusion/issues/1`).

## 0. Mandatory Style & Primary Sources to Read First
1. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md`
2. `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/clean-writing.md`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W19_CPP20_DSSC_STAGE2_NEURAL.md`
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W19_STAGE2_NEURAL_SURPRISE.md`
5. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/dssc_stage2_neural_cpp20/{dssc_stage2_neural.cpp,verify_stage2_neural.py}`
6. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/scripts/verify_stage2_surprise_peel.py`

## 1. Branching Strategy (Clean, Zero Merge Conflicts with PR #2!)
Work inside `[REDACTED_SECRET:unix_home_path]/Projects/Moissanite-Labs/diffusion`:
- Fetch origin, verify `main` is clean, and create a fresh branch **`feat/stage2-neural-cpp20-and-surprise-peel`** directly from `origin/main` so PR #3 touches ONLY brand-new files and has zero merge conflicts with open PR #2 (`feat/dssc-relaminarization-cpp20-foundation`)!
- Authorship for ALL commits:
  `GIT_AUTHOR_NAME="Ahraz Arifuddin"`, `GIT_AUTHOR_EMAIL="ahraz.arifuddin@gmail.com"`,
  `GIT_COMMITTER_NAME="Ahraz Arifuddin"`, `GIT_COMMITTER_EMAIL="ahraz.arifuddin@gmail.com"`.

## 2. Files to Add in PR #3 (100% Sanitized, Self-Contained, Zero Binaries/Splits)
1. `cpp20/stage2_neural/dssc_stage2_neural.cpp`:
   - Sanitized of any internal IDs (`W19`, `LPI-*`, `KG-*` if any in comments/prints — NOTE: if changing any printed string would alter a test check in `verify_stage2_neural.py`, update `verify_stage2_neural.py` consistently and re-verify ALL `6/7` gates and `0` parity diffs!). NEVER change any mathematical operation, RNG seed, hyperparameter, or threshold!
2. `cpp20/stage2_neural/verify_stage2_neural.py`:
   - Standalone relative to `cpp20/stage2_neural/`, zero hardcoded `[REDACTED_SECRET:unix_home_path]` paths, zero bare `assert`s.
3. `cpp20/stage2_neural/Makefile`:
   - Builds `dssc_stage2_neural` with `g++ -std=c++20 -O3 -march=native -fopenmp -ffp-contract=off -Wall -Wextra -Werror`, has `test` and `clean` targets.
4. `cpp20/stage2_neural/RESULTS_STAGE2.md`:
   - Clean public writeup of the 5-seed AVX-512 real neural runs (`6/7` preregistered gates PASS, committed-token churn gate FAIL reported honestly with zero threshold relaxation; N1 `-51.80%` / `-63.39%` violation reductions, `40.94%` skip; N2 `-29.84%` NFE=8 MSE, `sliced W2: 0.0957 -> 0.0805` vs overdamped null `0.4694`; `12.13s` native wall time; `1.19 MiB` / `1.21 MiB` L2 hot working sets).
5. `docs/STAGE2_SURPRISE_ANALYSIS.md`:
   - Clean public edition of `SOP27_WHY_PEEL_W19_STAGE2_NEURAL_SURPRISE.md` (zero internal IDs `W19`/`W20`/`LPI-*`/`SOP-*`/`KG-*`/`Track S*`, zero `[REDACTED_SECRET:unix_home_path]` paths, zero em dashes, full four-test sieve results: N1 `5,916` repair / `4,068` neutral / `5,791` regress flip partition & `ceil(positive V drop / 2)` lower bound; N2 `M3` `15/8` midpoint speed amplification, normalized skew fraction drop `0.038047 -> 0.028857`, genuine equal-arc turn rise `0.003124 -> 0.012242`, honest open boundaries).
6. `verifiers/verify_stage2_surprise_peel.py`:
   - Standalone clean copy of `scripts/verify_stage2_surprise_peel.py` running `537,983` exact integer/rational checks cleanly under `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` with identical stdout SHA-256 and zero hardcoded `[REDACTED_SECRET:unix_home_path]` paths or internal IDs!
7. `tests/run_stage2.sh`:
   - Builds & runs `cpp20/stage2_neural` verification + runs `verifiers/verify_stage2_surprise_peel.py` across all 3 R4 modes, leaving zero binaries or `.splits` files behind when cleaned.

**DO NOT commit compiled ELF binaries (`dssc_stage2_neural`), `.splits` files, `run*.json` multi-KB dumps, or `__pycache__`!**

## 3. Mandatory Verification & Hygiene Gates BEFORE Push
1. Run `bash tests/run_stage2.sh` inside the repo and verify:
   - `dssc_stage2_neural.cpp` compiles cleanly with `-Wall -Wextra -Werror` (0 warnings), reproduces exact `6 PASS / 1 FAIL` (with zero threshold relaxation), `0` scan parity diffs, `0` train/test overlap.
   - `verifiers/verify_stage2_surprise_peel.py` passes all `537,983` exact checks in all 3 R4 modes with identical stdout SHA-256!
2. Clean build artifacts (`make -C cpp20/stage2_neural clean` and remove any generated `.splits`/`run*.json`/`*.log` files) and verify `git status` shows ONLY clean source/doc/script files.
3. Run hygiene grep over all staged files:
   - `0` matches for `[REDACTED_SECRET:unix_home_path]`, `LPI-`, `W19`, `W20`, `Track S`, `EXP-Q`, `SOP-`, `CS-`, `KG-`, `AUDIT-`, `chabi`, or secrets.
   - `0` ELF binaries, `0` weight files, `0` bare `assert ` statements.
4. Run fail-closed `verify_apros_gate.py --dupes` across `cpp20/stage2_neural/RESULTS_STAGE2.md`, `docs/STAGE2_SURPRISE_ANALYSIS.md`, plus drafted `PR_3_BODY.md` and `ISSUE_1_STAGE2_COMMENT.md` — MUST exit `0` (`0` em dashes, `0` violations)!
5. Push branch `feat/stage2-neural-cpp20-and-surprise-peel`, open PR #3 via `gh pr create --repo Moissanite-Labs/diffusion`, and post the `apros`-gated update comment on Issue #1 (`gh issue comment 1 --repo Moissanite-Labs/diffusion`).

## 4. Deliverable Receipt (`<=16 lines`)
Write to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W20_DIFFUSION_PR3.md`:
- PR #3 URL, branch name, HEAD commit SHA, Issue #1 comment URL
- Exact verification counts (Stage-2 `6 PASS / 1 FAIL` + `0` parity diff + `537,983` exact checks x 3 R4 modes)
- `verify_apros_gate.py --dupes` exit code (`0`) and hygiene grep count (`0`).
