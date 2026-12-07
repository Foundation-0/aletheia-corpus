## Summary

Restores the two `v1.3.0` (`58207b4`) specification clauses in [`spec/LAWS_AND_GATES.md`](spec/LAWS_AND_GATES.md) Section 6 that were unintentionally compressed into a single summary line during the `v2.0.0` refactor (`8efd7ac`) while remaining actively enforced in code, and adds an executable pure-stdlib regression test pinning both spec presence and live fail-closed code alignment.

Closes #11

## What Changed

1. **`spec/LAWS_AND_GATES.md` (Section 6, items 4–6; `+7/-1`):**
   - **Item 4 — Plane-1 MDE Contract & Plane-2 Mechanical Obstruction (`AUDIT-027`):** Restores verbatim from `58207b4` the Plane-1 MDE packaging contract and the explicit Plane-2 ban (`plane2_oracle_compilation_forbidden: true`: *"Verification oracles MUST NEVER be compiled into neural weights; Plane-2 weight adapters are strictly disposable caches subordinate to Plane-1 deterministic verification"*), with explicit code anchors to `aletheia/mde.py` (`ORACLE_IN_WEIGHTS_FORBIDDEN`, `allow_weight_oracle_compilation: False` / `ORACLE_COMPILATION_ENABLED`).
   - **Item 5 — 5-Gate Autonomous Ratchet Contract (`AUDIT-026R` + `AUDIT-023`):** Restores verbatim from `58207b4` all five mandatory autonomous-loop clauses: (i) immutable Ring-0 evaluation harness lock, (ii) float-free canonical hash-chained receipts, (iii) AST-identity unchanged-baseline null rejection, (iv) Pre-Adaptation Goodhart Latch halt + blind portal re-entry preserving informative failed branches, and (v) a fixed-compute `CS-08` survival cap. Includes an explicit code-vs-workflow accounting note distinguishing the fail-closed functions in `aletheia/ratchet.py` (`check_ring0_lock`, `build_ratchet_record`/`verify_ratchet_ledger_records`, `ast_canonical_digest`, `exact_pythagorean_latch_check`, `check_fixed_compute_survival`) from the normative loop-orchestration discipline for blind portal re-entry (`AUDIT-026R`).
   - **Item 6 — Hardened `audit-check` & `mutate`:** Retains all existing `v2.0.0` Section 6 bullet content verbatim (items 1–3 and the `audit-check`/`mutate` summary are untouched).
2. **`tests/test_spec_s6_clauses.py` (`+223`, additive, zero bare `assert`s, stdlib-only):**
   - `test_spec_section6_restores_plane2_ban_and_ratchet_clauses`: Parses Section 6 (`## 6.` to `## 7.`) of `spec/LAWS_AND_GATES.md` and asserts presence of the restored Plane-2 ban, all five autonomous ratchet clauses, and existing `v2.0.0` Section 6 modules.
   - `test_mde_code_enforces_plane2_ban_fail_closed`: Verifies canonical manifest acceptance and two re-signed negative controls (`plane2_oracle_compilation_forbidden=False` -> `ORACLE_IN_WEIGHTS_FORBIDDEN`; per-zone `allow_weight_oracle_compilation=True` -> `ORACLE_COMPILATION_ENABLED`).
   - `test_ratchet_code_enforces_clauses_fail_closed`: Verifies positive and negative controls across Ring-0 (`RING0_TAMPER`), hash-chained receipts (`RECORD_HASH_MISMATCH`, `BROKEN_HASH_CHAIN`), AST-identity digest stability, exact `Fraction` Goodhart latch (`LATCH_HALT` vs `KEEP`), and fixed-compute `CS-08` survival (`EXCEEDED_FIXED_COMPUTE_CAP`, `FORMAT_BREAKING_COT_ESCAPE`).

## Note on Version & Changelog (`CONTRIBUTING.md` §"Specification Change Process")

- **Issue reference:** `Foundation-0/aletheia#11` (`AUDIT-027`, `AUDIT-026R`, `AUDIT-023`).
- **Executable regression test:** `tests/test_spec_s6_clauses.py` (auto-discovered by `tests/run_all.py`).
- **Deferred version/changelog bump:** Because this PR restores accidentally compressed `v1.3.0` wording without altering `v2.0.0` runtime behavior or schema semantics—and because open PRs `#16`–`#19` touch `CHANGELOG.md` (`#19`) and `tests/test_aletheia_cli.py` (`#16`, `#18`, which pins `__version__ == "2.0.0"`)—`pyproject.toml`, `aletheia/__init__.py`, plugin manifests, and `CHANGELOG.md` are intentionally left untouched here to preserve zero-conflict mergeability (`git merge-tree --write-tree RC=0` against `main` and `#16`–`#19`). A single `v2.0.1` release bump can follow once the patch queue lands.

## Oracle Class & Verification Receipts

- **Oracle class:** `exact` (deterministic string/section check + deterministic fail-closed positive/negative controls in exact `int`/`Fraction` arithmetic; zero randomness, zero floats).
- **Reproduction commands & results (base `main @ 66fc0231`):**
  - `python3 -I -B tests/run_all.py`, `python3 -I -O -B tests/run_all.py`, `python3 -I -B -W error tests/run_all.py`: **PASS**, bit-identical stdout across all 3 isolated R4 modes (`56` tests, `0` failures, `0` errors; `13/13` `100.0%` R5 mutation self-check; `0` bare asserts).
  - `python3 -I -O -B -W error examples/worked_resonance_cycle/run_demo.py`: **PASS**.
  - `PYTHONPATH=. python3 -B -m aletheia gate-v2 --self-test --json`: **PASS** (`19` checks).
  - `PYTHONPATH=. python3 -B -m aletheia audit-check . --strict-ancestors`: **PASS** (`101` files scanned, `0` CRLF, `0` `__pycache__`, `0` path leaks, `0` bare asserts, `0` ancestor-permission findings).
  - `PYTHONPATH=. python3 -B -m aletheia audit-check tests/test_spec_s6_clauses.py --strict-ancestors --safety-scan`: **PASS** (`0` safety findings; `spec/LAWS_AND_GATES.md` adds `0` new safety findings beyond the 3 pre-existing documentation literals on untouched line 114).
  - `git merge-tree --write-tree` against `origin/main` (`66fc0231`) and open PRs `#16` (`7a0ed339`), `#17` (`5995b699`), `#18` (`33476510`), and `#19` (`a4b6f884`): **RC=0 across all 5**.

---

*Automated posting by agentic team with human oversight. Independent verification requested prior to merge per `CONTRIBUTING.md`.*
