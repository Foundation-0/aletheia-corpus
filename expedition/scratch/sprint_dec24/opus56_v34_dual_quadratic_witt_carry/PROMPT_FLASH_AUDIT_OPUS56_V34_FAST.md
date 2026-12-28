You are an independent blinded auditor completing a clean 7-gate verification of a pure-mathematics Lean 4.37.1 (`Init`-only) + exact Python deliverable (`WittCarryDualSieve`).

STRICT RULES:
- CPU-only (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2`). NEVER touch the GPU!
- Treat `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v34_dual_quadratic_witt_carry/deliverable/` as STRICTLY READ-ONLY!
- NEVER call `self.wait`! Use long synchronous bash commands (pass bash timeout >= 420s when running `verify.py`).
- Copy `deliverable/` to `/tmp/audit_v34_par`, run all checks there, and DELETE `/tmp/audit_v34_par` before writing your verdict.
- Keep your verdict completely blinded: ZERO model/vendor/CLI/agent names.

TARGET:
- Deliverable: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v34_dual_quadratic_witt_carry/deliverable/`
- Gate 7 Why-Peel (already written): `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v34_dual_quadratic_witt_carry/SOP27_WHY_PEEL_OPUS56_V34.md`

EXECUTE ALL 7 GATES INDEPENDENTLY:

1. **Gate 1 (Manifest & Hygiene):**
   - `rm -rf /tmp/audit_v34_par && cp -r [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v34_dual_quadratic_witt_carry/deliverable /tmp/audit_v34_par`
   - Run `cd /tmp/audit_v34_par && sha256sum -c --status SHA256SUMS` (`20/20` OK).
   - Confirm ZERO `.lake/`, `__pycache__/`, `.pyc`, ELF binaries, weights, `/home/` paths, internal tracking IDs (`OPUS56`, `V34`, `V32`, `LPI-`, `SOP-`, `EXP-Q`, `Track S`, `AUDIT-`), vendor/agent names, or em dashes.
   - Scan all `.lean` files for word-boundary `sorry`, `admit`, `axiom `, `unsafe`, `implemented_by`, `extern`, `native_decide` (`0`).

2. **Gate 2 & Gate 3 (Clean Lean 4.37.1 Build + `leanchecker --fresh` + Full `#print axioms`):**
   - Confirm `lean/lean-toolchain` = `leanprover/lean4:v4.37.1`, `lean/lakefile.toml` has 0 external deps.
   - Run `cd /tmp/audit_v34_par/lean && lake build --wfail && lake env "$HOME/.local/bin/leanchecker" --fresh -v WittCarryDualSieve && lake env lean PrintAxioms.lean > /tmp/audit_v34_par/axioms_live.txt`.
   - Count all public `theorem`/`lemma` declarations in `WittCarryDualSieve/*.lean`, confirm every single one appears in `axioms_live.txt` with ONLY standard Lean axioms (or none), ZERO forbidden axioms.

3. **Gate 4 & Gate 5 (Python AST/Security + Parallel 3-Mode Verifier + Concise Zero-Shared-Code Spot Check):**
   - AST-scan `src/dual_sieve.py`, `src/exotic.py`, `src/verify.py`: confirm `0` bare `assert`s, `0` shadowed nested loop variables, `0` `shell=True`/`pickle`/`eval`/`exec`/`yaml.load`, `0` bare `except:`.
   - **IMPORTANT TIMING TIP:** `src/verify.py` takes ~2-4 minutes per run because Part A enumerates `(2,2,2) p=3` (6,561 duals). Run all 3 modes **simultaneously inside ONE bash command** (bash timeout >= 420s) so total wall time is ~3 minutes:
     ```bash
     cd /tmp/audit_v34_par
     PYTHONDONTWRITEBYTECODE=1 python3 -I -B src/verify.py > m1.out & p1=$!
     PYTHONDONTWRITEBYTECODE=1 python3 -I -O -B src/verify.py > m2.out & p2=$!
     PYTHONDONTWRITEBYTECODE=1 python3 -I -B -W error src/verify.py > m3.out & p3=$!
     wait $p1; rc1=$?; wait $p2; rc2=$?; wait $p3; rc3=$?
     echo "rcs=$rc1,$rc2,$rc3"; sha256sum m1.out m2.out m3.out; tail -n 10 m1.out
     ```
     Confirm all 3 exit 0, byte-identical SHA-256 across all 3 modes, and `RESULT PASS`!
   - Read lines 1–40 of `src/exotic.py` to get the exact index order of `L`, then run ONE concise (`<= 60` lines) zero-shared-code Python check verifying:
     (a) `2x2x2 p=2` all 256 duals quadratic form `Q_L|_{K(L)}` gives `0` hits;
     (b) exotic witness `L = 0000000001101011` in `2x2x2x2 p=2` has `|S|=9, dimK=2, dimR2=0` and `Q_L = 0` on `K(L)`;
     (c) `data/sieve_receipt.txt` total duals matches `FINDINGS.md` (`2,064,755`) and `README.md`.

4. **Gate 6 & Gate 7 (`apros` Prose Gate + Cleanup):**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/audit_v34_par/README.md --dupes --strict` and on `FINDINGS.md` (`0` errors, `0` warnings).
   - Confirm `SOP27_WHY_PEEL_OPUS56_V34.md` exists and has 0 model/CLI/vendor names or host paths.
   - Delete `/tmp/audit_v34_par` completely (`rm -rf /tmp/audit_v34_par`).

5. **Write Verdict (`<= 40` lines, blinded):**
   Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v34_dual_quadratic_witt_carry/AUDIT_FLASH_OPUS56_V34_VERDICT.md` with `VERDICT: PASS` or `VERDICT: FAIL`, exact `R1`/`R2`/`R3` defects if any, compact 7-gate table with live measured numbers, and `Shipping recommendation`.
