# AUDIT-OPTIFAB-15-16-FF — Clean-Room Sign-Off on Strict-FF Post-`#17`/`#18` Merges for `aska-physical/optifab#15` & `#16`

- **Audit Scope:** Fast independent clean-room sign-off on local strict-FF staging merges `optifab#15` (`f0fa9bee`) and `optifab#16` (`85866cff`)
- **Verdict:** **`VERIFIED`** — Both staging branches are strict fast-forwards of their untouched live PR heads, cleanly merge current live `origin/main` (`33b1b802`), pass all execution/regression/negative/hygiene gates `100%`, and are cleared for strict-FF push.
- **Constraints Honored:** CPU-only (`CUDA_VISIBLE_DEVICES=""`), `0` GitHub writes/pushes, `0` GPU touch, `0` edits to source repos, all scratch snapshots deleted (`ALL_SNAPS_CLEAN=OK`), `AUDIT_LOG.md` untouched.

---

## 1. Live GitHub Baseline (Read-Only)

- **Repository:** `aska-physical/optifab` — `private = false`, `default_branch = main`
- **Live `origin/main` SHA:** `33b1b8020a6532e296259588d88193fc0c2f4282` (includes merged `#17` v0.3.1 and `#18` `schur-metrology-closure`; `#19` v0.3.2 remains `OPEN` / `MERGEABLE`, not yet merged)
- **Live PR `#15` (`studies/cycle-thermal-contraction-audit`):** `state = OPEN`, `mergeable = CONFLICTING`, `headRefOid = 955c227f390ef7d1f57dde9c9c2f21e320477069`
- **Live PR `#16` (`fix/nan-swallowing-and-zoneb-cert`):** `state = OPEN`, `mergeable = CONFLICTING`, `headRefOid = 39740199424722b75b1a63e6eda18471472ed916`

---

## 2. Git Integrity, Strict-FF Ancestry & Diff Audit

| Check | PR `#15` (`publish/optifab-pr15-merge`) | PR `#16` (`publish/optifab-pr16-merge`) |
|---|---|---|
| Local `HEAD` | `f0fa9bee88b5989a16319373e4c0b6d38e77554a` | `85866cffbdd207c4f01073b5c05090fdde9d5256` |
| `HEAD^1 == live PR head` | `YES` (`955c227f390e...`) | `YES` (`397401994247...`) |
| `HEAD^2 == live origin/main` | `YES` (`33b1b8020a65...`) | `YES` (`33b1b8020a65...`) |
| `git merge-base --is-ancestor <live_pr> HEAD` | `YES` (`rev-list = 0 10`, strict FF) | `YES` (`rev-list = 0 10`, strict FF) |
| `git merge-base --is-ancestor <live_main> HEAD` | `YES` | `YES` |
| `git merge-tree --write-tree origin/main HEAD` | `RC=0`, `tree == HEAD^{tree}` (`8c0b602b...`) | `RC=0`, `tree == HEAD^{tree}` (`bc7a90d7...`) |
| `DIRTY` / `PYC` / `GHA_DIFF` / `DCO` | `0` / `0` / `0` / `1` | `0` / `0` / `0` / `1` |
| `git diff --stat origin/main..HEAD` | `5` files (`+1,317 / -1`) | `4` files (`+825 / -15`) |

### Exact Diff Review
- **PR `#15`:** `results/certificate.json` differs from `origin/main` (`33b1b802`) solely on the single line `"python_files_scanned": 10 -> 12` (accounting for the 2 added study scripts under `studies/cycle-thermal-contraction-audit/`). All 4 study artifacts (`README.md`, `optifab_bio_thermal_audit.py`, `optifab_bio_thermal_certificate.json`, `test_optifab_bio_thermal_r5.py`) are intact.
- **PR `#16`:** `results/certificate.json` differs from `origin/main` solely on `"python_files_scanned": 10 -> 12` (accounting for `verify_guards.py` and `tests/test_nan_and_zoneb_hardening.py`). `verify.py` cleanly preserves all `#17` v0.3.1 plant-model and archived-run additions alongside `#16`'s NaN/Zone-B hardening and upgrades `archived_runs()` (`verify.py:1016`) to `verify_guards.strict_parse_json_bytes()`; AST inspection confirms **`0` bare `json.loads()` calls remain in `verify.py`**.

---

## 3. Clean-Room Scratch Execution & Hygiene Receipts (`100% PASS`)

All execution ran on isolated `0o700` scratch snapshots (`ALL_SNAPS_CLEAN=OK`; post-audit `DIRTY=0, PYC=0` verified on both source repos):

### PR `#15` (`f0fa9bee`)
- `verify.py` (venv Python w/ `sympy`, `-B`, `-O -B`, `-B -W error`): **`PASS ×3`** (`optifab v0.3.1: 29/29 controls, Weft vectors 15/15, plant radius 0.1989, Lean replay 3072 decisions 0 mismatches`).
- `tools/render_map.py` + `git diff --exit-code -- docs`: **`PASS` (`0` B diff)**.
- `test_optifab_bio_thermal_r5.py` (`-I -B`, `-I -O -B`, `-I -B -W error`): **`PASS ×3`**.
- `optifab_bio_thermal_audit.py --standalone --json`: byte-identical across `-I -B` and `-I -O -B` (`0909b143baa908e39812756c8b6f54d9751ea61232f6ce543736b06a2dadb2e2`); `--check optifab_bio_thermal_certificate.json`: **`PASS ×3`** (`-I -B`, `-I -O -B`, `-I -B -W error`).
- Merged `#18` `test_optifab_schur_metrology_r5.py` (`-I -B`, `-I -O -B`, `-I -B -W error`): **`PASS ×3`**.
- AST bare asserts across all `13` `.py` files: **`0`**.
- Dual `aletheia audit-check --strict-ancestors --safety-scan` (`aletheia-fix-lean-gates-v2` R9 & `aletheia-v2`) on all `5/5` PR files: **`PASS ×2`** (`0` failures, `0` leaks, `0` safety findings).

### PR `#16` (`85866cff`)
- `verify.py` (venv Python w/ `sympy`, `-B`, `-O -B`, `-B -W error`): **`PASS ×3`** (`optifab v0.3.1: 29/29 controls, Weft vectors 15/15, plant radius 0.1989, Lean replay 3072 decisions 0 mismatches`, including canonical Zone-B verification).
- `tools/render_map.py` + `git diff --exit-code -- docs`: **`PASS` (`0` B diff)**.
- `tests/test_nan_and_zoneb_hardening.py` (`-I -B`, `-I -O -B`, `-I -B -W error`): **`PASS ×3`**.
- Merged `#18` `test_optifab_schur_metrology_r5.py` (`-I -B`, `-I -O -B`, `-I -B -W error`): **`PASS ×3`**.
- **Adversarial `archived_runs()` `NaN` injection probes (`4/4` `results/v0.3.0/*.json`):** Injecting `NaN` into `model_ledger.json`, `model_ledger_2.json`, `model_run.json`, and `model_run_2.json` fails closed cleanly on **`4/4`** (`rc=1`, `Traceback=False`, `ERROR: non-finite JSON constant rejected: NaN`).
- AST bare asserts across all `13` `.py` files: **`0`**.
- Dual `aletheia audit-check --strict-ancestors --safety-scan` (`aletheia-fix-lean-gates-v2` R9 & `aletheia-v2`) on all `4/4` PR files: **`PASS ×2`** (`0` failures, `0` leaks, `0` safety findings).

---

## 4. Sequencing Note (Non-Blocking)

Both `#15` and `#16` are 100% mergeable and verified against live `main @ 33b1b802`. Because both PRs bump `results/certificate.json`'s `python_files_scanned` (`10 -> 12`), whichever PR merges second (or after open `#19` v0.3.2 merges) will require a standard trivial follow-up sync on `results/certificate.json`.
