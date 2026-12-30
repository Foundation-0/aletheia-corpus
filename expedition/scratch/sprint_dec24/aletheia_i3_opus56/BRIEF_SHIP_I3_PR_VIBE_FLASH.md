# Task: Ship Independently Certified Aletheia Invariant `I3` (`satisfiable-hypothesis` Witness Guard) PR to `Foundation-0/aletheia-s168-velocity-engine`

You are a CPU/git/network-only shipping worker (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1`).
- **STRICTLY DO NOT RUN** `lake`, `lean`, `leanchecker`, or any GPU workload! (RTX 3080 GPU is active; all Lean 4.36.0 gates were already independently verified in `ROUND3_FINAL_LEAN_AUDIT_VERDICT.md`.)
- **STRICTLY READ-ONLY** on `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-s168-velocity-engine`! NEVER modify, stage, commit, checkout, stash, or touch ANY file there (it has unrelated pre-existing uncommitted work that must stay untouched).
- **Disk hygiene (`/home` has ~26 GiB free):** Use a clean shallow clone (`git clone --depth 1 --single-branch https://github.com/Foundation-0/aletheia-s168-velocity-engine.git ...`) inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/aletheia_i3_opus56/ship_work_i3/` and **DELETE `ship_work_i3/` completely** after verifying push + PR creation!

## Pre-Verified Source Files & Receipts (Read-Only)
- Verified Round-3 independent verdict: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/aletheia_i3_opus56/ROUND3_FINAL_LEAN_AUDIT_VERDICT.md`
- Verified SOP-27 Why-Peel: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/aletheia_i3_opus56/SOP27_WHY_PEEL_I3_MACRO_CLOSED.md`
- Patch summary: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/aletheia_i3_opus56/OPUS56_I3_MACRO_PATCH_REPORT.md`
- Verified source tree (READ-ONLY): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-s168-velocity-engine/` with exact SHA-256s:
  - `aletheia/hypothesis_witness.py` (`1e418667bc0123a79134c0e736d47508db47fd6503451c764cfe359a401ccbeb`)
  - `aletheia/claims_lock.py` (`23b2a2541ad70e55cdeb83fcd5c14d4515236265a85a9983c5b3bbf50fe4e4f2`)
  - `tests/test_hypothesis_witness_i3.py` (`a153a789872182fff2a38721bbb00e612fd43419591f9d27f5f04085f13a36fc`)
  - `tests/test_claims_lock_r5.py` (`b02ab934e8dbc95dfbe123f3903db15a4b72c3a2b9b7b5d37d48ecfaaa2d6f65`)
  - `aletheia/cli.py` (`a1005f86f074c0f3de4bb3e240967c298f923eae1fdc68bb8f717795ef05148e`)
  - `aletheia/audit_check.py` (`f2668d3a9cd72116bbdca9f3c3752e58a87a2268511b1b2af1060113d5d2feb6`)

## Exact Execution Steps
1. **Check open PRs & `main` on `Foundation-0/aletheia-s168-velocity-engine`:**
   - Run `gh pr list --repo Foundation-0/aletheia-s168-velocity-engine --state open --json number,title,headRefName,baseRefName` to see if `feat/claims-lock-and-planted-faults` or any related PR is already open or already merged into `main`.
2. **Shallow-clone `main` into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/aletheia_i3_opus56/ship_work_i3/`** and create branch `feat/i3-satisfiable-hypothesis-witness-guard`.
3. **Inspect exact diff between `ship_work_i3/` (`origin/main`) and the 6 files in `publish/aletheia-s168-velocity-engine/`:**
   - Copy `aletheia/hypothesis_witness.py` and `tests/test_hypothesis_witness_i3.py` verbatim (verify exact SHA-256 match!).
   - Carefully compare `aletheia/claims_lock.py`, `aletheia/cli.py`, `aletheia/audit_check.py`, and `tests/test_claims_lock_r5.py` against `origin/main` in `ship_work_i3/`: port **ONLY** the clean `I3` (satisfiable-hypothesis witness guard + compiled-module enumeration + lock pinning + CLI/audit-check wiring + tests) changes! **NEVER** bring over unrelated uncommitted changes (`law2b_rescue_guard`, `sop12_guard`, `zone_b_fuzzer`, `magnetic_field_v21`, `flow_audit`, etc.) or break any newer code on `origin/main`!
   - Confirm `git diff --stat` in `ship_work_i3/` touches ONLY the clean `I3` files (plus any minimal doc/export line if strictly needed by tests).
4. **Pure-Python R4 3/3 Verification (ZERO Lean invocations!):**
   - Run pure-Python tests in `ship_work_i3/` using `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3` in all 3 R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONPATH=.` with `CUDA_VISIBLE_DEVICES=""` and `ALETHEIA_SKIP_LEAN=1` or running `unittest` on `tests/test_hypothesis_witness_i3.py` & `tests/test_claims_lock_r5.py` and full non-Lean suite — ensuring ZERO `lake`/`lean` subprocesses are spawned!).
   - Verify `0` `__pycache__` directories in `ship_work_i3/` and `0` in `publish/aletheia-s168-velocity-engine`.
5. **Strict Hygiene & `apros` Gate:**
   - Read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` first!
   - Verify ZERO forbidden tokens in all staged code, commit message, PR title, and PR body: zero `/home/<user>` paths, zero secrets, zero model/vendor/tier/CLI names, zero internal IDs (`LPI-*`, `SOP-*`, `Track S*`, `CS-*`, `EXP-Q*`, `KG-*`, `AUDIT-*`, `Round-2/3` internal labels -> use plain engineering prose!), zero `Co-Authored-By` trailers, zero em dashes (`—`).
   - Run `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict <pr_body_file>` -> MUST return **`0 failure(s), 0 warning(s)`**!
6. **Commit, Push, Open PR, Clean Up:**
   - Commit with author `shahid arifuddin <shahid@askaconsult.com>` (`--author="shahid arifuddin <shahid@askaconsult.com>"`), push `feat/i3-satisfiable-hypothesis-witness-guard` to `origin`, verify `git ls-remote`, open PR against `main` via `gh pr create` (clear technical description of the satisfiable-hypothesis witness guard, content-based compiled-module enumeration, `source` fail-closed behavior, verified test coverage, and honest T4 documented scope boundary on referenced `._proof_1` steps & unsigned lock policy).
   - **DELETE `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/aletheia_i3_opus56/ship_work_i3/`** immediately after confirming PR URL & pushed SHA!
7. **Write Receipt:**
   - Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/aletheia_i3_opus56/I3_PR_SHIP_RECEIPT.md` starting with `# VERDICT: I3_PR_SHIPPED` (or `# VERDICT: I3_PR_BLOCKED` with exact blocker if `origin/main` has a structural conflict requiring Lean re-verification). Include PR URL, commit SHA, exact file diff & SHA-256s, R4 3/3 outputs, `apros` gate output, and `ship_work_i3/` deletion + `df -h /home` receipt.
