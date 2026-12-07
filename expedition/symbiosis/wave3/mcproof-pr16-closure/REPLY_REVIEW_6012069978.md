Thanks `@orda-aska` and `@ahrazzle` for the concrete review table and follow-up verification. Both review items are addressed in `8695c9e9f67be331a79897ef8fba03aeda983cba` (strictly test-only — zero edits to `src/mcproof/domain_protocol.py` or `src/mcproof/repair_loop.py`):

1. **20 offline (`tiktoken`-free, `-O`-safe) separating unit tests added (`tests/test_pr16_hardening_and_issue12.py`):**
   Added `test_review_6012069978_01_...` through `test_review_6012069978_20_...` covering every single one of the `20` listed accept/reject boundaries in `src/mcproof/domain_protocol.py`:
   - `#01`: `injected_globals={1: 1, "a": 2}` cleanly rejected via `key=repr` sorting (no `TypeError`)
   - `#02`–`#03`: `audit_portfolio_bounds` accepts exact equality `shortest_known == live_record == 5` and `proven_floor == live_record == 5`
   - `#04`–`#06`: `_CERT_TEXT_FIELDS` type rejection on `LOWER_BOUND` with `witness_or_proof_sha256=5`, `VERIFIED` with `instance_sha256=None`, and `VERIFIED` with `canonical_instance_sha256=5` (without `instance_sha256`)
   - `#07`: `differential_match=True` with `oracles_checked=["a", "b", 5]` rejected via `CERT_FIELD_TYPE_INVALID`
   - `#08`–`#10`: `control_records` with `name=" c1 "` accepted, `control_records=1` cleanly rejected without `TypeError`, `must_fail_controls=[" c1 "]` matched against `name="c1"`
   - `#11`: `oracles_checked=["x", " x"]` with `differential_match=True` rejected (`CERT_SINGLE_ORACLE_DIFFERENTIAL`)
   - `#12`: `tcb_pins={"tcb_manifest_verified": True}` with no checker digest keys rejected (`CERT_TCB_MANIFEST_UNLOCKED`)
   - `#13`–`#14`: `PROVEN` with `witness=""`, `proven_floor=1` rejected (`CERT_UNWITNESSED_VERIFIED_OPTIMUM`); `witness="UU"`, `proven_floor=2`, explicit `witness_cost=5` rejected (`CERT_WITNESS_FLOOR_MISMATCH`)
   - `#15`–`#16`: `verify_rational_lp_certificate` rejects string `b="1"` and string `y="1"` (`LP_CERT_MALFORMED`)
   - `#17`–`#20`: single-character `"\u115f"` and `"\u1160"` witnesses rejected, nested `[["U", ""]]` rejected, and `[{1: 2}]` cleanly rejected without `TypeError`

   Each of the `20` corresponding edits in `src/mcproof/domain_protocol.py` was individually verified to fail `tests/test_pr16_hardening_and_issue12.py` under `python -I -O -B -m pytest`.

2. **Reconciliation and retraction of unregenerable counts in the PR body:**
   - The earlier `49/49` figure in the PR body came from an uncommitted local guard-deletion script run against the initial commit, and the `74/74` figure in the `11:36Z` comment came from a separate uncommitted local sub-clause script run after `d8e92d8` (alongside a local `5000`-input fuzz script). Because none of those ad-hoc scripts were committed into this repo, **we retract `49/49`, `74/74`, and `5000 fuzz inputs` completely** and updated the PR body to report **only** directly reproducible in-repo counts on `8695c9e`:
     - `PYTHONPATH=src python -I -B -m pytest tests/ --ignore=tests/test_candidate_confinement.py -p no:cacheprovider`: **`119 passed, 31 skipped`**
     - `PYTHONPATH=src python -I -O -B -m pytest tests/ --ignore=tests/test_candidate_confinement.py -p no:cacheprovider`: **`119 passed, 31 skipped`**
     - `PYTHONPATH=src python -I -O -B -m pytest tests/test_pr16_hardening_and_issue12.py -p no:cacheprovider`: **`32 passed`**
     - Named-rule coverage in `src/mcproof/domain_protocol.py`: **`47/47`** rules asserted in `tests/` (`0` missing).

3. **Two external merge-gate notes flagged by `@ahrazzle`:**
   - **Ancestor `9d41156` (PR `#7`):** Understood—PR `#16` does not silently clear `@zero-aska`'s review on PR `#7`, and defers cleanly to `@zero-aska` / maintainers on `#7`'s gate (commits above `9d41156` touch only `src/mcproof/{__init__,domain_protocol,lean_harness,repair_loop}.py` plus the merged PR `#15` and PR `#16` test suites).
   - **Issue `#12` (`needs decision`):** Confirmed—`forbid_subtier_early_stop` remains opt-in (`default=False`), respecting the open `needs decision` status on `#12` until maintainers decide on default stop-rule policy.
