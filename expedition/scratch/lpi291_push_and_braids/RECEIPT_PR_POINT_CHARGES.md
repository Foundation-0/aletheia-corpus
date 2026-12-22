# Receipt: point-charges PR

- **PR:** https://github.com/Foundation-0/point-charges/pull/47 (open, base `main`)
- **Branch:** `feat/maxwell-three-charge-simple-caustic-and-3d-counts`
- **Commit SHA:** `b099fa80e3fef2b345ba50f64b7e8b068ca5512b`
- **Added:** `studies/maxwell-three-charge-simple-caustic/{README.md,REPORT.md,verify_maxwell_simple_caustic_and_3d.py}`, `.github/workflows/verify-maxwell-simple-caustic.yml`. Edited: `README.md` (one link).
- **R4 stdout SHA-256 (all three modes, identical):** `eca17849a63c4c3fd4ed405bbbc4dc9128a21d9dd1d5c6c8d8e3e2a598c38f2d`
- **Modes:** `-I -B`, `-I -O -B`, `-I -B -W error`: rc 0, empty stderr, 8/8 negative controls rejected, 0 `assert`.
- **Verifier SHA-256:** `76d52e1fab948790733d9fd8aae9e5e7de57d08165b9939900178ca56acea319` (only the docstring differs from the source).
- **Hygiene (`audit_hygiene.py`):** all 5 files and the study directory `ok=True`; dash=0, home=[], id=[], priv=[]; `__pycache__` count 0.
- **apros gate:** PR body PASS (0 failures, 1 length warning); study README PASS (1 length warning).
- **Report edits:** removed internal labels and the internal hash rows; all theorems, formulas, boxes and scope statements kept.
- **Not done:** CI run result not checked; `REPORT.md` was not run through the apros gate (math prose).
- **Cleanup:** `/tmp/point-charges-pr-caustic` and the staging directory removed.
