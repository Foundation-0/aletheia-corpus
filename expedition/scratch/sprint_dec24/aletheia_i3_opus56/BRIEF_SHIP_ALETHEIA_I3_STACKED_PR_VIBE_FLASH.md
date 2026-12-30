# Worker Brief — Open Certified Stacked PR for Aletheia Invariant `I3` on `Foundation-0/aletheia#171`

**Environment & Hygiene Rules (STRICT):**
- CPU / git / pure-Python only: `CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`.
- **ZERO Lean / `lake` / `leanchecker` executions!** (A GPU job is active or scheduled on this machine; Lean 4.36.0 verification was already independently certified in `ROUND3_FINAL_LEAN_AUDIT_VERDICT.md`.)
- **READ-ONLY on `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-s168-velocity-engine`:** NEVER modify a single byte or create any `__pycache__` in `publish/`. Record BEFORE and AFTER SHA-256 hashes of all 6 certified files.
- Author identity: `shahid arifuddin <shahid@askaconsult.com>`. **ZERO `Co-Authored-By` trailers.**
- Disk headroom on `/home` is tight (~26 GB free): shallow-clone into `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/aletheia_i3_opus56/ship_work_i3_stacked/` and **`rm -rf ship_work_i3_stacked/` immediately after verifying `git ls-remote` and PR creation**.
- External writing gate (**MANDATORY**): read `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/SKILL.md` and `[REDACTED_SECRET:unix_home_path]/.agents/skills/apros/references/source-examples.md`. Gate the PR body with:
  `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict <file>` -> **0/0** required!
- **ZERO forbidden leaks** in code, tests, commit message, or PR body: ZERO `/home/` paths, ZERO model/vendor/CLI names (`claude`, `opus`, `codex`, `astra`, `vibe`, `mistral`, `gemini`, `gpt`), ZERO internal IDs (`LPI-`, `SOP-`, `EXP-Q`, `KG-`, `CS-`, `AUDIT-`, `Track S`), ZERO Unicode em dashes (`—`), ZERO secrets.

---

## Step 1 — Verify Read-Only Source Hashes (BEFORE)
In `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-s168-velocity-engine`, verify these exact 6 SHA-256 hashes from `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/aletheia_i3_opus56/ROUND3_FINAL_LEAN_AUDIT_VERDICT.md`:
1. `aletheia/hypothesis_witness.py`: `1e418667bc0123a79134c0e736d47508db47fd6503451c764cfe359a401ccbeb`
2. `aletheia/claims_lock.py`: `23b2a2541ad70e55cdeb83fcd5c14d4515236265a85a9983c5b3bbf50fe4e4f2`
3. `tests/test_hypothesis_witness_i3.py`: `a153a789872182fff2a38721bbb00e612fd43419591f9d27f5f04085f13a36fc`
4. `tests/test_claims_lock_r5.py`: `b02ab934e8dbc95dfbe123f3903db15a4b72c3a2b9b7b5d37d48ecfaaa2d6f65`
5. `aletheia/cli.py`: `a1005f86f074c0f3de4bb3e240967c298f923eae1fdc68bb8f717795ef05148e`
6. `aletheia/audit_check.py`: `f2668d3a9cd72116bbdca9f3c3752e58a87a2268511b1b2af1060113d5d2feb6`

If any hash differs, STOP and fail closed (`# VERDICT: I3_STACKED_PR_BLOCKED`).

## Step 2 — Check PR `#171` Live State & Shallow-Clone Base Branch
1. Check `gh pr view 171 --repo Foundation-0/aletheia --json state,headRefName,headRefOid,baseRefName,mergeable` and check if any existing `feat/i3-*` branch or PR already exists on `Foundation-0/aletheia`.
2. Shallow-clone base branch `feat/claims-lock-and-planted-faults`:
   `git clone --depth 1 --single-branch --branch feat/claims-lock-and-planted-faults https://github.com/Foundation-0/aletheia.git [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/aletheia_i3_opus56/ship_work_i3_stacked`
3. Create branch `feat/i3-satisfiable-hypothesis-witness-guard` from that HEAD.

## Step 3 — Surgical `I3`-ONLY Port Across the 6 Files
Compare each of the 6 files in `publish/aletheia-s168-velocity-engine` against `ship_work_i3_stacked` (`diff -u`):
- `aletheia/hypothesis_witness.py` and `tests/test_hypothesis_witness_i3.py`: new files — copy cleanly and verify they only depend on symbols present in `feat/claims-lock-and-planted-faults` + our `I3` hunks.
- `aletheia/claims_lock.py`, `aletheia/cli.py`, `aletheia/audit_check.py`, `tests/test_claims_lock_r5.py`: **PORT ONLY THE `I3` HUNKS!**
  - **CRITICAL:** `publish/aletheia-s168-velocity-engine` may contain unrelated deltas (e.g., `law2b`, `sop12`, `zone_b`, or other local CLI commands not in PR `#171`). **DO NOT port ANY unrelated hunks!**
  - Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/aletheia_i3_opus56/ROUND3_FINAL_LEAN_AUDIT_VERDICT.md` (and `OPUS56_I3_MACRO_PATCH_REPORT.md` if present) to be 100% certain every macro-closed `I3` piece (kernel-environment `env` witness check, `source` fail-closed `I3_UNDECIDED`, `MacroGeneratedClaim` rejection, `audit_check.py` / `cli.py` integration, and full test coverage) IS included, and NOTHING unrelated leaks in.
- Inspect the entire `git diff` and `git status` line-by-line. Confirm zero unintended files, zero forbidden strings, zero `__pycache__`.

## Step 4 — Pure-Python R4 3/3 Verification (ZERO Lean!)
Inside `ship_work_i3_stacked/`:
1. Run R4 3/3 (`-I -B`, `-I -O -B`, `-I -B -W error`) on `tests/test_hypothesis_witness_i3.py` and `tests/test_claims_lock_r5.py` (with `PYTHONPATH=.` since `-I` drops CWD):
   - `PYTHONPATH=. python3 -I -B -m unittest tests/test_hypothesis_witness_i3.py tests/test_claims_lock_r5.py`
   - `PYTHONPATH=. python3 -I -O -B -m unittest tests/test_hypothesis_witness_i3.py tests/test_claims_lock_r5.py`
   - `PYTHONPATH=. python3 -I -B -W error -m unittest tests/test_hypothesis_witness_i3.py tests/test_claims_lock_r5.py`
2. Run the full pure-Python unit test suite (`PYTHONPATH=. python3 -I -B -m unittest discover -s tests -p "test_*.py"`) — **ONLY** if it does not invoke `lake`/`lean` subprocesses! Check first with `rg -n "lake|leanchecker" tests/` so no Lean subprocess is triggered; if any test invokes Lean, run all other test files explicitly and document which Lean-subprocess test was skipped here (already certified in Round-3 Lean 4.36.0 audit).
3. Run a quick pure-Python CLI smoke test (`PYTHONPATH=. python3 -I -B -m aletheia --help` and `claims-lock --help` / `audit-check --help`) to verify zero import/wiring errors from the surgical port.
4. Confirm `find . -name __pycache__ | wc -l` == `0`.

## Step 5 — Commit, Push, Open Stacked PR on `#171`, and Clean Up
1. Commit with:
   `git -c user.name="shahid arifuddin" -c user.email="shahid@askaconsult.com" commit -m "Enforce macro-closed I3 satisfiable-hypothesis witness checks in claims lock"`
2. Push branch `feat/i3-satisfiable-hypothesis-witness-guard` to `origin` and verify with `git ls-remote`.
3. Draft PR body in Raz's voice per `apros`, explaining:
   - Stacked cleanly on `#171` (`feat/claims-lock-and-planted-faults`), strictly scoped to invariant `I3`.
   - What it closes: macro-generated vacuous theorem claims (`MacroGeneratedClaim`), kernel-environment (`env`) verification vs fail-closed `I3_UNDECIDED` in `source` mode, and `audit-check` / `claims-lock` CLI wiring.
   - Verification results: pure-Python R4 3/3 pass counts on this exact stacked branch, plus independent Lean 4.36.0 certification (23/23 Round-2 adversarial probes, 5/5 fresh Round-3 probes, 21/21 `source` & 22/22 `lean` planted faults, 0 false positives across 469 compiler-generated constants on 315 real theorems) — **with ZERO model/vendor/CLI names and ZERO internal IDs**.
   - Transparent residual limits from the audit: referenced `._proof_1` compiler-proof representation boundary, and unsigned lock-file CI-policy boundary.
4. Gate the PR body with `verify_apros_gate.py --dupes --strict` -> MUST be **0/0**!
5. Open PR:
   `gh pr create --repo Foundation-0/aletheia --base feat/claims-lock-and-planted-faults --head feat/i3-satisfiable-hypothesis-witness-guard --title "Enforce macro-closed I3 hypothesis-witness guard in claims lock" --body-file <gated_body>`
6. Delete `ship_work_i3_stacked/` completely (`rm -rf`).
7. Re-verify all 6 SHA-256 hashes (AFTER == BEFORE) and `0` `__pycache__` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/aletheia-s168-velocity-engine`.

## Step 6 — Write Receipt
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/aletheia_i3_opus56/I3_STACKED_PR_RECEIPT.md` starting with:
- `# VERDICT: I3_STACKED_PR_LIVE` (or `# VERDICT: I3_STACKED_PR_BLOCKED` if any check failed closed).
Include PR URL, stacked base (`#171`, exact base SHA), head SHA, `git diff --stat`, R4 3/3 pure-Python pass counts, `apros 0/0` gate result, BEFORE==AFTER 6-file SHA-256 verification, and confirmation that `ship_work_i3_stacked/` was deleted and ZERO Lean processes ran.
