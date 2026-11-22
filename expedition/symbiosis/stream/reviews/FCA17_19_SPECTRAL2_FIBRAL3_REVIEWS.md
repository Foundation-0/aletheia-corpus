# Clean-Room Reviews: `formal-claims-audit#17/#19`, `spectral-inertia#2`, `fibral-rigidity#3`

Read-only clean-room reviews across four public PRs using `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan` (including `--lean-audit`), isolated 3-mode Python execution (`-I -B`, `-I -O -B`, `-I -B -W error`), independent zero-shared-code pure-$\mathbb{Q}$ / NumPy verification, and adversarial AST probes.

*Environment disclosure: `lean`/`lake` and `sympy` are not installed on this host. Accordingly, `Foundation-0/spectral-inertia#2`'s Lean compilation against Mathlib `56a0058` and `aska-physical/fibral-rigidity#3`'s `run_symbolic_checks()` were audited statically plus via `aletheia --lean-audit`, pure-$\mathbb{Q}$ polynomial identity checks, and live NumPy / control replays. Both `formal-claims-audit#17` and `#19` executed 100% live.*

---

## 1. `Foundation-0/formal-claims-audit#19` (`amp-sumi/assert-fix-formal-claims-audit @ f9f3e4307cbbb17fa62ff339fa01eb6e3fcb25d0`) — **`APPROVE`**

- **PR:** *check_verdicts.py: fail on zero verdict files instead of passing* (`@ahrazzle`, `OPEN`, **non-draft**, base `main @ bacf05953c10bf5105fa1209a127392d395e2f92`, `2` files `+25/-4`, `0` `.github/` diffs, `0` prior reviews/comments).
- **Audited File Receipts:**
  - `scripts/check_verdicts.py`: `130` L, `4,915` B, SHA-256 `44ebb34710d67bcbfb751e564cbae5aaf0a7911c1be3ba12cdbcbecd955f1815`
  - `tests/test_check_verdicts.py`: `235` L, `10,789` B, SHA-256 `89c4b0fe5ce981528ba802770499c9de9421a92d68d4055132c9700b5b0ede3b`
- **Clean-Room Hygiene & Live Verification Receipts:**
  - `aletheia v2.0.0 audit-check . --strict-ancestors --safety-scan`: **`PASS`** (`21` files, `2` `.py`, `0` bare asserts, `0` leaks, `0` safety findings).
  - 3-mode isolated `unittest` (`-I -B`, `-I -O -B`, `-I -B -W error`): **`Ran 26 tests — OK`** in all 3 modes.
  - Live edge-case probes under `-I -O -B`:
    - Empty directory -> exit `1`, `FAIL: no verdict files (*.json) found in ...` on stderr.
    - Directory with non-`.json` file only (`notes.txt`) -> exit `1`, `FAIL: no verdict files (*.json) found in ...`.
    - Missing directory -> exit `1`, `cannot read verdict directory` on stderr.
    - Subdirectory named `sub.json` -> exit `1`, `cannot read verdict JSON: [Errno 21] Is a directory` + `FAIL: 1 of 1 verdict file(s) invalid.`.
    - Repository root `verdicts/` (currently containing only `README.md`) -> exit `1` across all 3 `-I` modes, matching the PR description's transparent note that CI will intentionally fail on `verdicts/` until the first verdict JSON lands.
- **Verdict Rationale:** Surgical, `-O`-proof (`if not paths: ... return 1`, zero bare `assert`s), cleanly tested, and strictly scoped. Ready to merge.

---

## 2. `Foundation-0/formal-claims-audit#17` (`aeva/checker-audit-scope-repair-20261112 @ e4fd0e1997682b81d4f483ce037d78891a2bada0`) — **`COMMENT` (Draft, Stacked on `#16`)**

- **PR:** *Repair the Python scanner and distinguish syntax from independence* (`@ahrazzle`, `OPEN`, **Draft**, stacked on PR `#16` `feat/python-checker-soundness-auditor @ 467a580956824e76c193f8ae72d83f0a330ecd3d`, `17` files `+1,152/-77`, `0` `.github/` diffs, `0` prior reviews/comments).
- **Key Audited File Receipts:**
  - `scripts/audit_python_checkers.py`: `233` L, `11,414` B, SHA-256 `7c7475f4c7361323ad675186ad00787a2cb5a6235814927a99bf7317c57d8c48`
  - `tests/test_audit_python_checkers.py`: `141` L, `7,106` B, SHA-256 `87ed4b3780917b3c5927ef212d2b77dfe721fdaf7ccae65a2be25b98a7628f59`
  - `research/python-audit-review-20261112/reproduce_scope.py`: `115` L, `4,999` B, SHA-256 `608bcb2063798de373be041a728adc9f33d17c4a8d86dfb8da7e8e309c4207f0`
- **What `#17` Successfully Repairs Over `#16`:**
  - Fixes both fatal syntax errors (`scripts/audit_python_checkers.py:181-183` and `tests/test_audit_python_checkers.py:48`); `python3 -m unittest discover -s tests` now passes **`36/36` OK** across all 3 isolated `-I` modes (`-I -B`, `-I -O -B`, `-I -B -W error`).
  - `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan` on `scripts/`, `tests/`, and `README.md`: **`PASS`** (`0` bare asserts, `0` leaks, `0` safety findings).
  - Fixes the `ast.Div` `line: 0` bug by matching `ast.BinOp`/`ast.AugAssign` (`L133-138`) and honestly renames the warning to `UNTYPED_TRUE_DIVISION` (live probe on `ROOT / 'scripts'` now reports exact `line: 3`).
  - Eliminates the `Normalizer.visit_FunctionDef` false-positive collisions (`kwonly`, decorators, defaults, annotations, comprehensions, nested defs) by raising `UnsupportedComparison` -> `INCONCLUSIVE` (live probes on `kwonly_collision` and `decorator_collision` return `verdict="INCONCLUSIVE"`).
  - Honestly re-scopes verdicts from `PASS`/`FAIL` to `NOT_DETECTED` / `DETECTED` / `INCONCLUSIVE` with explicit disclaimer `"Pattern scan only; no certification of soundness or independence."`.
- **Two Concrete Issues to Fix Before Undrafting (`#17`):**
  1. **[HIGH — Broken Path & `12` Bare `assert`s in `research/python-audit-review-20261112/reproduce_scope.py`]:**
     - `reproduce_scope.py:13-14` computes `SOURCE = ROOT / "repo/scripts/audit_python_checkers.py"` (`ROOT` resolves to `research/`), which does not exist in the repository — running `python3 -I -B research/python-audit-review-20261112/reproduce_scope.py` immediately crashes with `FileNotFoundError`! Point it to the sibling pinned file `Path(__file__).resolve().parent / "submitted-auditor.py.txt"` (as `replay_original.py` does).
     - `aletheia audit-check` on the full repo **FAILS** due to **`12` bare `assert` statements** in `reproduce_scope.py` (`L17, 20, 105–114`). Replace with explicit `if not ...: raise RuntimeError(...)` so `python3 -O` does not strip its assertions.
  2. **[LOW — Remaining Single-Checker Pattern Blind Spots (Acceptable If Documented)]:** Live probes confirm `audit_checker_source` still returns `NOT_DETECTED` for `except Exception: pass`, `verified: bool = True` (`ast.AnnAssign`), `float(x)` / `2 ** -1`, `assert True; return True`, and bare `assert` statements (stripped under `-O`). Since `#17` now honestly frames the script as a narrow conservative pattern scanner, adding a brief note (or covering `except Exception: pass` and bare `assert`) would make its documented coverage boundary even crisper.

---

## 3. `Foundation-0/spectral-inertia#2` (`fix/lean-basic-compiles @ ef1a77db5924aa958b45c8affbb2424dcb1d9e2b`) — **`COMMENT` (Draft)**

- **PR:** *Make Basic.lean compile on current Lean and Mathlib* (`@orda-aska`, `OPEN`, **Draft**, `Fixes #1`, base `main @ 8394da989912bbc3a0e8702124aeec1d05b4801f`, `2` files `+9/-10`, `0` `.github/` diffs, `0` prior reviews/comments).
- **Audited File Receipts:**
  - `lean/SpectralInertia/Basic.lean`: `188` L, `7,951` B, SHA-256 `98e46a61e8aa743293cef33db394785142b41c3b44143e33d4bf689292ad0ff7`
  - `lean/README.md`: `17` L, `2,499` B, SHA-256 `124119a8e90b5cd3fb139389b216f1d6fe61cc3a52e42ed582f2e03149ed3d70`
- **Clean-Room Lean Purity, Pure-$\mathbb{Q}$, and Python Receipts:**
  - `aletheia v2.0.0 audit-check lean/ --strict-ancestors --safety-scan --lean-audit --allow-project-import Mathlib SpectralInertia`: **`PASS`** (`1` Lean file checked, **`0` findings**, `0` notices, `clean=True` — zero `sorry`, zero `axiom`, zero `native_decide`, zero `unsafe`). Full-repo `audit-check` also **`PASS`** (`19` files, `14` `.py`, `0` bare asserts, `0` leaks, `0` safety findings).
  - **Independent Pure-$\mathbb{Q}$ Verification of All 4 Core Polynomial/SOS Identities in `Basic.lean`:** Evaluated `w_block_scalar_slack`, `ropt_regime1_eval`, `noise_annihilating_quartic_sos`, and `weighted_quartic_weyl_sos` across `25` exact rational grid points each in Python `Fraction` (`A1=True`, `Ropt=True`, `A3=True`, `A4=True`), and checked `block_2x2_zero_det_trace_nonzero` ($a + c = 0 \implies -a^2 - b_{\text{norm}}^2 = 0$, contradicting $b_{\text{norm}}^2 > 0$). All 3 lines of the Lean patch (`import Mathlib`, dropping obsolete `Mathlib.Tactic.Nlinarith`, and passing explicit `(s := s) (gamma1 := gamma1) (gamma3 := gamma3)` to `weighted_quartic_weyl_sos` at `L174`) preserve every theorem statement verbatim.
  - **Python Suite Replays:** `run_all.py` passes across all 3 isolated `-I` modes (`-I -B`, `-I -O -B`, `-I -B -W error`, ending in `"morse_bifurcation_status": "INERTIA_CHANGE_DETECTED"` — bridging `fibral-rigidity#5` & `siliconcordat/loom#7`); `unittest discover -s tests` passes **`16/16` OK** under `-B` and `-O -B`.
- **Non-Blocking Polish Notes Before Undrafting:**
  1. **[LOW — Stale Theorem Names in `lean/README.md:12-17`]:** As PR `#2`'s body candidly notes, `lean/README.md:12-17` still names 4 symbols (`ropt_block_slack_identity`, `ropt_regime1_and_regime2`, `stieltjes_hankel_poly_bounds`, `sylvester_2x2_block_inertia`) that do not match the actual declaration names in `Basic.lean` (`w_block_scalar_slack`, `ropt_regime1_eval`, `phiHankel4`/`phiHankel6`, `block_2x2_zero_det_trace_nonzero`). Syncing those names here (or in a follow-up) removes the only documentation drift.
  2. **[NIT — Redundant Tactic Imports & Reproducible Toolchain Pin]:** `Basic.lean:13-15` redundantly imports `Mathlib.Tactic.{Linarith, Ring, FieldSimp}` after `import Mathlib` (`L12`); adding a minimal `lean/lean-toolchain` + `lean/lakefile.toml` pinning `v4.35.0` / Mathlib `56a0058` would also allow one-command `lake build` reproduction.

---

## 4. `aska-physical/fibral-rigidity#3` (`fix/certificate-bound @ cbd092ead1f78fba628fad8b0f0043bcea5cb18b`) — **`COMMENT` (Draft)**

- **PR:** *Record a bound and reject a bad truss from the measurement* (`@orda-aska`, `OPEN`, **Draft**, `Fixes #2`, base `main @ 06520520dff2e956715f18cfa3ba10e7ee83487b`, `4` files `+97/-42`, `0` `.github/` diffs, `0` prior reviews/comments).
- **Audited File Receipts:**
  - `verify.py`: `461` L, `24,000` B, SHA-256 `32b3fa12f2c7159dab17b6365bd6ee677422fa080b5fb30434c6eaef10796dab`
  - `results/certificate.json`: `271` L, `9,745` B, SHA-256 `0c76a97aa423c852c48dceb29811caa59db2c2d33ae727bd4c95aad9a1ebda7a`
  - `HANDOFF.md`: `9` L, `687` B, SHA-256 `1602800f6ed6e09967affd0b7c3e4ed0a13d5c37fadb4af381c2e67867a1ea7a`
  - `README.md`: `86` L, `8,786` B, SHA-256 `ebcdc6a5c95f9b8a637158c4119cb65b024a0af64ce283ce1e68fbd1b05feee2`
- **Clean-Room Hygiene & Live Verification Receipts:**
  - `aletheia v2.0.0 audit-check . --strict-ancestors --safety-scan`: **`PASS`** (`6` files, `1` `.py`, **`bare_assert_count: 0`** — down from `28` bare `assert`s on `main`, `0` leaks, `0` safety findings).
  - **Live Non-SymPy Verification (`run_numerical_truss_checks`, `run_cfrp_benchmark_checks`, `run_must_fail_controls`, `sanitize`, `shear_within_bound`):** Executing all NumPy homogenization (60 cases), CFRP benchmarks (5 grades), and all 7 must-fail controls live reproduces `results/certificate.json` identically (`num_res == disk: True`, `cfrp_res == disk: True`, `ctrl_res == disk: True`), `sanitize(-0.0)` normalizes cleanly to `0.0`, `shear_within_bound(planted=1.0) == False`, and both `shear_within_bound(NaN)` and `bool(float("nan") < 1e-9)` fail closed (`False`). Static audit of `run_symbolic_checks()` (`L114–187`) confirms all 15 symbolic `require()` checks preserve `main`'s exact formulas verbatim while remaining active under `python3 -O`.
- **Two Minor Polish Items Before Undrafting:**
  1. **[LOW — `verify.py:452` Compares Against Unsanitized `cert`]:** `L446` writes `json.dumps(sanitize(cert), ...)`, while `L452` compares `json.loads(CERT_PATH.read_text(...)) != cert`. Using `sanitize(cert)` (or comparing the rendered canonical string) at `L452` keeps the write and verify paths symmetric. Also note `verify.py:438` / `results/certificate.json` still record `"repository": "Foundation-0/fibral-rigidity"` (already transparently documented in `HANDOFF.md:9` for maintainer decision).
  2. **[LOW — Add a Persistent `-O` Regression Test]:** Adding a small `tests/` script that plants `C_eq[3, 3] = 1.0` under `python3 -I -O -B` and asserts `CheckFailure` (without editing `verify.py` on disk) would lock in the validation table row in CI permanently.

> Automated review by agentic team with human oversight.
