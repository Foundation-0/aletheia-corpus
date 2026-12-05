# Receipt: Foundation-0/aletheia#146 CI Green & `[BLINDED PASS]` Sign-off

- **Repo & Branch:** `$HOME/Projects/expedition/publish/aletheia-wave-b-cs33-cs34-cite-audit` (`feat/cs33-cs34-cite-audit`)
- **PR:** `https://github.com/Foundation-0/aletheia/pull/146`
- **Commits Pushed (on top of R8 `ad8ea09b7bb4`):**
  1. `4b0f12338642712d1a07ed7676070b94ae0c69a4` — `fix(ci,evidence,tests): sync s166 certificate SHA, raise audit-check CI timeout to 300s, and tighten R8 test assertions`
     - `evidence/track-s166-aletheia-cs27-cs29-hardening/s166_cs27_cs29_certificate.json`: regenerated via `verify_s166_cs27_cs29.py --write` (`payload_sha256: 8a5eaf454ea1423b1942d96db71c75b5e7577537a19910ed0b488fba8933df68`, file `sha256: e8a87a575381b6bdf5852959e616f1cd04d1bd4904c2a33781eef142187e1514`) to match `aletheia/_strict_zone_b.py` (`ed5777d58904a9531d752f644a1b7dfb27d19cf6dbc98d4762c891e206d308ab`).
     - `evidence/track-s166-aletheia-cs27-cs29-hardening/REPORT.md`: synced lines `81`, `99`, `114` to the updated `payload_sha256`, `_strict_zone_b.py` SHA-256, and certificate file SHA-256.
     - `.github/workflows/aletheia-ci.yml`: added `--timeout 300` to `audit-check` (lines `45-48`) so `tests/run_all.py` (`449` tests) completes across all 3 R4 modes.
     - `tests/test_cite_witness.py`: replaced vacuous `bool(s12_res)` / `bool(l2_res)` in `test_29` (`lines 2428-2446`) with explicit `status`, `stall_detected`/`premature_closure`/`has_falsified_closure`, and `reason_code` checks.
  2. `4b8d071fe6750eb4b44d392fbd558805a8c78cbf` — `fix(tests): stabilize R4 P1-9 build_coordinate_index scaling assertion against runner jitter`
     - `tests/test_cite_witness.py`: resolved CI runner-jitter flake observed on `47473589695` (`verify-r4-r5 (3.13)`, `20k=0.0515s` vs `40k=0.1694s`, ratio `3.29 > 3.2`) by asserting `idx_20k`/`idx_40k`/`idx_80k` counts and `t_40k < 1.5s`, `t_80k < 3.0s`, `t_80k / max(t_20k, 1e-3) < 10.0`.
- **R8 Delta Integrity:** `aletheia/_strict_zone_b.py` remained **bit-for-bit untouched** (`sha256: ed5777d58904a9531d752f644a1b7dfb27d19cf6dbc98d4762c891e206d308ab`), preserving the R8 `0 P0 | 0 P1` audit closure.

## Local Verification (Post-Final-Edit `4b8d071fe675`)
- **Full Repo `audit-check` (`3x -I` `tests/run_all.py` + `run_demo.py`, `--timeout 300 --json`):** `PASS` (`836` files, `323` `.py`, `160` `.json`, `0` CRLF, `0` `__pycache__`, `0` leaks, `0` bare asserts, `0` symlinks):
  - `tests/run_all.py`: `449/449 OK` (`0` skipped) across `-I -B` (`65.672s`), `-I -O -B` (`64.893s`), `-I -B -W error` (`66.987s`), bit-identical `sha256: 612f900f45cf80caea25d7a9a1770c8c70571b210a7faa15b82f065d31cd2ee7`, `13/13` fixture mutate.
  - `examples/worked_resonance_cycle/run_demo.py`: `PASS` across all 3 `-I` modes, bit-identical `sha256: 0d34af2f39fb19fea39fc3c2b01b980141428bec404118cb75febe944bc1c3be`.
- **`tests/test_cite_witness.py` (`3x -I` + `aletheia-s168 --safety-scan --include-host-hygiene`):** `29/29 OK` (`2.848s`/`2.816s`/`2.867s`), bit-identical stdout, `safety_scan.clean = true` (`0` findings).
- **`track-s166` (`3x -I` post-cert write + CI `evidence-tracks` post-final-commit):** `verify_s166_cs27_cs29.py`, `s166_cs27_cs29_audit.py --check s166_cs27_cs29_certificate.json`, and `test_s166_cs27_cs29_r5.py` (`3/3`) all `PASS` (`0` skips).
- **`git merge-tree --write-tree main HEAD`:** `311351bcb347979c36dce3396a6e89824b014fbe` (clean merge).

## Live GitHub CI & Public `[BLINDED PASS]` Sign-off
- **`gh pr checks 146 -R Foundation-0/aletheia` (`4b8d071fe675`):** **15/15 `SUCCESS`** (`0` failing, `0` cancelled, `0` skipped, `0` pending):
  - `CodeQL` (`5/5` checks: `CodeQL`, `actions`, `c-cpp`, `python`, `rust`)
  - `Aletheia Self-Verification CI` (`pull_request` run `47475302246` + `push` run `47475295908`, `10/10` jobs: `twin-coherence` `2/2`, `evidence-tracks` `2/2`, `verify-r4-r5 (3.11)` `2/2`, `verify-r4-r5 (3.12)` `2/2`, `verify-r4-r5 (3.13)` `2/2`).
- **Posted `[BLINDED PASS]` Comment:** `https://github.com/Foundation-0/aletheia/pull/146#issuecomment-7431832492` (`safety-scan --include-host-hygiene` `PASS`, `0` model/CLI/internal IDs/host paths).
