You are an independent blinded auditor completing a strict 7-gate verification on a pure-mathematics Lean 4.37.1 (`Init`-only) + exact Python deliverable.

STRICT RULES:
- CPU-only (`CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=2`). NEVER touch the GPU!
- Treat `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v34_dual_quadratic_witt_carry/deliverable/` as STRICTLY READ-ONLY! Do NOT edit any file inside it.
- NEVER call `self.wait` or launch background subshells! Run each bash command synchronously to completion, combining fast checks into a single shell command so there are only 4-6 total tool calls.
- Copy `deliverable/` to `/tmp/audit_v34_sync`, run all Lean builds, `leanchecker`, and Python checks there, and DELETE `/tmp/audit_v34_sync` before writing your verdict.
- Keep your verdict completely blinded: ZERO model/vendor/CLI/agent names.

TARGET:
- Deliverable: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v34_dual_quadratic_witt_carry/deliverable/`
- Existing Gate 7 Why-Peel: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v34_dual_quadratic_witt_carry/SOP27_WHY_PEEL_OPUS56_V34.md` (already written; verify it exists and has zero model/CLI/vendor names or host paths).

EXECUTE ALL 7 GATES INDEPENDENTLY (synchronously in ~4-5 bash calls):

1. **Gate 1 (Manifest & Hygiene):**
   - `rm -rf /tmp/audit_v34_sync && cp -r [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v34_dual_quadratic_witt_carry/deliverable /tmp/audit_v34_sync`
   - Run `cd /tmp/audit_v34_sync && sha256sum -c SHA256SUMS` (verify all 20 files OK).
   - Confirm ZERO `.lake/`, `__pycache__/`, `.pyc`, ELF binaries, weights, `/home/` host paths, or internal tracking IDs (`OPUS56`, `V34`, `V32`, `LPI-`, `SOP-`, `EXP-Q`, `Track S`, `AUDIT-`) across all deliverable files.
   - Scan all `.lean` files for word-boundary `sorry`, `admit`, `axiom `, `unsafe`, `implemented_by`, `extern`, `native_decide` (must be 0).

2. **Gate 2 & Gate 3 (Clean Lean 4.37.1 Build + `leanchecker --fresh` + Full `#print axioms`):**
   - Confirm `lean/lean-toolchain` is `leanprover/lean4:v4.37.1` and `lean/lakefile.toml` has ZERO external dependencies.
   - Run `cd /tmp/audit_v34_sync/lean && lake build --wfail && lake env "$HOME/.local/bin/leanchecker" --fresh -v WittCarryDualSieve && lake env lean PrintAxioms.lean > /tmp/audit_v34_sync/axioms_live.txt`
   - Verify EVERY `theorem`/`lemma` in `WittCarryDualSieve/*.lean` is printed in `axioms_live.txt`, count exact public theorem count, and confirm ONLY standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`, or none) — ZERO forbidden axioms (`sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`).

3. **Gate 4 & Gate 5 (Python AST/Security + 3-Mode Verifier + Zero-Shared-Code Spot Check):**
   - AST-scan `src/dual_sieve.py`, `src/exotic.py`, `src/verify.py`: confirm `0` bare `assert`s, `0` `shell=True`/`pickle`/`eval`/`exec`/`yaml.load`, `0` shadowed nested loop variables, `0` bare `except:`.
   - Run `src/verify.py` in all 3 modes (`-I -B`, `-I -O -B`, `-I -B -W error`, `PYTHONDONTWRITEBYTECODE=1`) inside `/tmp/audit_v34_sync` -> confirm exit 0 and byte-identical stdout across all 3 modes.
   - Run a small independent zero-shared-code Python spot check (from `/tmp/audit_v34_sync/zsc_check.py`) directly verifying:
     (a) `2x2x2 p=2` all 256 duals quadratic form `Q_L|_{K(L)}` gives `0` hits;
     (b) exotic witness `L = 0000000001101011` in `2x2x2x2 p=2` has `|S|=9, dimK=2, dimR2=0` and STILL evaluates `Q_L = 0` on `K(L)`;
     (c) `data/sieve_receipt.txt` sum of duals matches `FINDINGS.md` and `README.md`.

4. **Gate 6 & Gate 7 (`apros` Prose Gate + Cleanup):**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py /tmp/audit_v34_sync/README.md --dupes --strict` and on `FINDINGS.md` -> both must report `0` errors and `0` warnings.
   - Verify `SOP27_WHY_PEEL_OPUS56_V34.md` exists, covers Layers 0-3 with T1-T4 sieve, and has 0 blinded-audit leaks.
   - Delete `/tmp/audit_v34_sync` completely (`rm -rf /tmp/audit_v34_sync`).

5. **Write Verdict (`<= 45` lines, blinded):**
   Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/opus56_v34_dual_quadratic_witt_carry/AUDIT_FLASH_OPUS56_V34_VERDICT.md` with:
   - Header: `VERDICT: PASS` or `VERDICT: FAIL` (list exact `R1`/`R2` defects if any)
   - Concise table of Gates 1–7 with exact live-measured numbers (file count, Lean theorem count, axiom breakdown, 3-mode stdout SHA-256, zero-shared-code spot check numbers, `apros` scores)
   - `Shipping recommendation` (`READY FOR PR TO Foundation-0/math0` or `HOLD FOR FIX`).
