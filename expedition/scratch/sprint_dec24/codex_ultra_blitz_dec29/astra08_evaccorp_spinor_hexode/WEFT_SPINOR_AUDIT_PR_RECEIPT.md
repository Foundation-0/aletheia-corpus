# WEFT SPINOR AUDIT PR RECEIPT
- PR: https://github.com/Moissanite-Labs/weft-loom/pull/91 (OPEN)
- Branch: `feat/spinor-llg-operator-audit` off `main`; commit `96b8966e59e155ab5d33115c69f52b9e2c8bfbe5`
- Record: `studies/spinor-llg-operator-audit/`, 18 files committed
- Cross-refs in PR body: Moissanite-Labs/kernels#91, Moissanite-Labs/holosphere#37

## Verification (CPU-only, CUDA_VISIBLE_DEVICES="", ulimit -v 2600000)
- 3x R4 (`-I -B`, `-I -O -B`, `-I -B -W error`) on `verify_spinor_llg_operators.py`: RC=0,
  0-byte stderr, byte-identical stdout, in staging clone and fresh clone.
- 3x R4 stdout SHA-256: `b7038b52e380ca99667807607fe3a7d4a6862e55dfccc43f55240d4c8d132d03`
  (2295 bytes; byte-identical to the original ASTRA-8 audit run; ends
  `PASS rejected 36 mutations/counterclaims (21 distinct)`)
- `run_r4.py` (saved as `R4.txt`): R4 PASS, 5/5 in-memory mutations rejected.
- `sha256sum -c SHA256SUMS`: 17/17 OK in staging clone and fresh clone.
- Fresh-clone verify (`$HOME/.cache/pr_stage/weft_spinor_verify/`): commit present, hashes
  OK, 3x R4 byte-identical. Both staging clones deleted after verification.

## apros gate (`verify_apros_gate.py --dupes --strict`, 0 failures / 0 warnings each)
- Staged `README.md`: PASS 0/0; staged PR body: PASS 0/0; fresh-clone `README.md`: PASS 0/0.
- Live PR body (re-fetched via `gh pr view`): PASS 0/0; ends with
  `Posted via an automated research workflow on behalf of ahrazzle.`

## Scrubs on the way in (no math changed)
- Verifier renamed to `verify_spinor_llg_operators.py`; docstring tag `ASTRA-8` removed;
  `run_r4.py` filename reference updated.
- `replay_hex.sh`: internal default checkout path and `$HOME` venv path replaced by a
  required argument and plain `python3` default.
- All committed files grepped clean: no internal IDs, `/home/` paths, em/en dashes or
  @-mentions. No `.log`, `.zip`, weights or third-party clones committed.

## Note
- Trapped starts published as 51/105 (S^2), 56/105 (S^3) with decomposition (42/96 and
  47/96 isotropic + all 9 antipodal points); the brief's 51/96 and 56/96 is imprecise
  (instrumented re-run shows the point set is 105).
