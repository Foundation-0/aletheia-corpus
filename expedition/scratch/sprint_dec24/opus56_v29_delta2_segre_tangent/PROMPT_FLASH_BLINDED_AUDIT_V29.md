# Independent Blinded 7-Gate Audit of `Delta2SegreTangent` Deliverable

Audit the packaged deliverable at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v29_delta2_segre_tangent/deliverable` (strictly read-only on `deliverable/` — do NOT modify files inside `deliverable/`).

**Required output:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v29_delta2_segre_tangent/AUDIT_FLASH_OPUS56_V29_VERDICT.md`

Run strictly CPU-only (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2`).

## 7 Gates to Verify Independently
1. **Clean-room Lean 4.37.1 build:** Copy `deliverable/lean/` (without any `.lake/`) to `/tmp/audit_v29_lean`. Verify `lean-toolchain` = `leanprover/lean4:v4.37.1`, `lake-manifest.json` has zero external packages (if present) / `lakefile.toml` has zero Mathlib deps, and run `lake build --wfail` (exit 0, zero warnings).
2. **Lean source hygiene:** Word-boundary grep over all `.lean` files for `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `extern`, `Mathlib` -> 0 tactic/import hits.
3. **Complete axiom footprint:** Enumerate EVERY declared theorem in `deliverable/lean/`, generate an auditor-owned `#print axioms` file in `/tmp/audit_v29_lean`, run `lake env lean`, verify EVERY theorem uses only standard axioms `{propext, Classical.choice, Quot.sound}` (0 missing, 0 custom axioms).
4. **Independent kernel replay:** Run `lake env "$HOME/.local/bin/leanchecker" --fresh -v Delta2SegreTangent` in `/tmp/audit_v29_lean` -> exit 0. Delete `/tmp/audit_v29_lean` cleanly afterward.
5. **Python 3-mode parity + AST + zero-shared-code spot check:**
   - AST-check all `.py` files in `deliverable/src/` -> 0 bare `assert`s.
   - Verify `deliverable/reproduce.sh` or run `solver.py` and `verify_independent.py` across `-I -B`, `-I -O -B`, `-I -B -W error` (or verify `verify_independent.py` runs cleanly across all 3 modes with byte-identical output and matches `results/verifier_receipt.json`).
   - Run a small auditor-owned zero-shared-code script in `/tmp/audit_v29_indep.py` (delete afterward) verifying the exact `F_2` `2×2×2` census (`256` total, `244` in `σ_2 ∪ Tan`, `12` excluded by pencil vs `120` odd Cayley) and `F_3` `2×2×2` census (`6561` total, `5697` in `σ_2 ∪ Tan`, `864` excluded by non-square Cayley) plus checking one excluded `F_2` and `F_3` witness.
6. **Hygiene, privacy, `apros`, `SHA256SUMS`:**
   - Check `deliverable/` has NO `.lake/`, NO `__pycache__/`, NO `*.pyc`, NO binary files, study-local `.gitignore` present.
   - Grep `deliverable/` for internal IDs (`OPUS56`, `V29`, `V28`, `V26`, `LPI-`, `SOP-`, `AUDIT-`, `EXP-Q`, `KG-`, `CS-`, `#45xx`), `/home/` host paths, secrets, agent/vendor names -> 0 hits (report any hit as a blocker!).
   - Run `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py deliverable/README.md --dupes --strict` -> 0/0 PASS.
   - Run `sha256sum -c SHA256SUMS` inside `deliverable/` -> 100% OK, covering every file except `SHA256SUMS` itself.
7. **SOP-27 Why-Peel check:** Inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v29_delta2_segre_tangent/SOP27_WHY_PEEL_OPUS56_V29.md` and verify explicit T1–T4 false-bedrock verdicts are present and sound (flag any gap).

Write a concise `AUDIT_FLASH_OPUS56_V29_VERDICT.md` (`<= 60` lines) containing the 7-gate table, any blockers or non-blocking observations, and final `VERDICT: PASS` or `VERDICT: FAIL`.
