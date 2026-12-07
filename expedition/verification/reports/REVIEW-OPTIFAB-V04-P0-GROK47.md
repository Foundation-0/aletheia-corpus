# REVIEW-OPTIFAB-V04-P0-GROK47 — Cross-Family Adversarial Edge-Case & Math Audit of `aska-physical/optifab` v0.4 Phase P0 + `L0`

- **Review ID:** `REVIEW-OPTIFAB-V04-P0-GROK47`
- **Timestamp:** `2026-11-25T10:58Z`
- **Reviewer Provenance:** xAI **Grok 4.7 Build Fast** (`grok-4.7-build-fast`, `--reasoning-effort low`, via `grok 1.0.92`, `--no-subagents --disallowed-tools search_replace`, strictly read-only, `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`)
- **Repository & Target Commit:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/optifab-v04-p0-q-core/` — branch `feat/v04-p0-golden-and-q-core` @ `13bca8765145e8018bd2c987003c1c9abd07a94f` vs `origin/main` (`012f8bbf`, `11 additive files, +1985/-0`)
- **Post-Review Repo Hygiene:** `git status --porcelain` verified empty (`HEAD 13bca8765145e8018bd2c987003c1c9abd07a94f` untouched)
- **Verdict:** **`REQUEST_CHANGES`** — Independently reproduced BOTH live interval defects flagged alongside Claude Code: (1) `ln_q(Fraction(10**300))` **AND** `exp_q(Fraction(1, 10**200))` raise raw uncaught `ValueError: Exceeds the limit (4300 digits) for integer string conversion` instead of `QError`; (2) `exp_q(Fraction(-67))` and `exp_q(Fraction(-100))` underflow `lo` to `0` (`QI(0, 1/2**96)`), breaking `qi_ln(exp_q(Fraction(-100)))` with `QError: DOMAIN_ERROR: qi_ln requires iv.lo > 0, got 0`. Independently confirmed live `verify.py` `[PASS] optifab v0.3.3: 30/30`, `10/10 OK ×3 -I`, `0` diff on existing files, `PI_QI` & moderate 100-digit Decimal checks, forged `verify_ldlt_admit` rejection, and `q_from_str` 4,301-digit `QError: DIGIT_CAP`.

---

## Independent Verbatim Reviewer Output

**REQUEST_CHANGES.** Scope and the existing suite are clean. Two live interval defects are not.

### Receipts
- `13bca876` adds exactly 11 files (`optifab/__init__.py`, `optifab/q/{__init__,interval,inertia,linalg,farkas,canon}.py`, three golden JSON files, `tests/test_optifab_v04_p0_q_core.py`). `git diff origin/main..HEAD -- verify.py formal data results docs` is empty.
- `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` on `tests/test_optifab_v04_p0_q_core.py`: 10/10 OK.
- `verify.py`: `[PASS] optifab v0.3.3: 30/30`.
- `git status --porcelain` is empty.

### Defects
1. `ln_q(Fraction(10**300))` and `exp_q(Fraction(1, 10**200))` raise a raw `ValueError` under the default 4300-digit `int_max_str_digits` limit, not `QError`. Entries are `optifab/q/interval.py:290` (`ln_q`) and `:239` (`exp_q`); the dyadic conversion they finish in is `_floor_dyadic` / `_ceil_dyadic` at `:92` and `:97`. Message: `Exceeds the limit (4300 digits) for integer string conversion`. `q_from_str` is not this hole: a 4301-digit string is `QError: DIGIT_CAP` (`max_digits=800`).

2. Underflow enclosure collapses to a zero lower bound, so `exp` and `ln` do not round-trip. `exp_q(Fraction(-67))` and `exp_q(Fraction(-100))` both return `QI(0, 1/2**96)` with `lo == 0` (`exp_q` at `:239`, reciprocal then `outward_round` at `:148`–`:150`). `e^{-67} ≈ 8.0e-30` and `e^{-100} ≈ 3.7e-44` both sit in `(0, 2^{-96}]`, so the superset still covers the point, but `qi_ln` (`:318`) then raises `QError: DOMAIN_ERROR: qi_ln requires iv.lo > 0, got 0`. Concrete counterexample: `qi_ln(exp_q(Fraction(-100)))` does not contain `-100`.

### Probe limits
The inline probe aborted with `NameError` while printing the S99 golden schema, before Farkas shape checks, canon DEL/astral/surrogate/NUL/digest/caps, exact golden replay, `qi_pow` on real `QI` arguments, and zero-straddling division. Those are unverified, not cleared. Forged `verify_ldlt_admit` on `[[2,1],[1,2]]` with `L=[[1,0],[9,1]]`, `d=[1,1]` returned `False`. `sqrt_q(-1)`, `ln_q(0)`, and `ln_q(-1)` raised `QError` domain errors. `PI_QI = [103993/33102, 355/113]` contains `π`. Decimal checks for moderate `exp_q` / `ln_q` / `sqrt_q` inputs contained the 100-digit value.
