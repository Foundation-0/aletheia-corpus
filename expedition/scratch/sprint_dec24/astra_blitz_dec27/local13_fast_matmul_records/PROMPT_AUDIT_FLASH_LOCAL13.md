# Independent Blinded Verification Audit: 4x4 Skew-Symmetric Integer Matrix Multiplication (22 Products, 54 Additions)

Source deliverable (READ-ONLY — never modify!):
`$HOME/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local13_fast_matmul_records/deliverable/`
Write your audit verdict to:
`$HOME/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local13_fast_matmul_records/AUDIT_FLASH_LOCAL13_VERDICT.md`

## Rules
- Never modify anything in the source deliverable directory. Copy it to `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local13_skew_matmul/` for all tests and DELETE that temp copy when done.
- Keep `CUDA_VISIBLE_DEVICES=""` and `OMP_NUM_THREADS=2`.
- **CRITICAL LEAN 4.37.1 SAFETY:** NEVER run `leanchecker --help`, `leanchecker --version`, or bare `leanchecker` without `--fresh <ModuleName>`. Only run `lake build --wfail` and `lake env "$HOME/.local/bin/leanchecker" --fresh -v Skew`.

## Seven Required Checks
1. **Integrity & Hygiene:**
   - Run `sha256sum -c SHA256SUMS` in source and copy (must be `17/17 OK`).
   - Confirm ZERO `.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`, host paths (`/home/`), secrets, internal tracking tags, or vendor/model/CLI names anywhere in the deliverable.
2. **Lean 4.37.1 Fresh Build + Kernel Check:**
   - Confirm `lean-toolchain` is `leanprover/lean4:v4.37.1`, `import Init` only, zero `sorry`, `admit`, custom `axiom`, `native_decide`, `unsafe`, or `Mathlib`.
   - Run `lake build --wfail` and `lake env "$HOME/.local/bin/leanchecker" --fresh -v Skew` (both exit 0). Check `#print axioms` on all theorems (only standard Lean axioms or empty).
3. **Zero-Shared-Code Independent Algebraic Verification:**
   - Write your OWN short standalone Python script (`python3 -I -B`, NOT importing deliverable scripts) reading `factors.txt` and `circuit.txt` directly:
     - Verify exact coefficient ternarity (`{-1, 0, 1}`), count exact nonzeros (`140`), count exact products (`22`), count exact circuit additions/subtractions (`12 + 12 + 30 = 54`), verify exact algebraic identity on ALL `576` bilinear tensor coordinates (`6 * 6 * 16` or exact skew-symmetric basis inputs) AND `2,000` random integer skew-symmetric pairs, plus confirm a 1-entry sign flip is rejected.
4. **Deliverable Oracles 3-Mode Parity:**
   - Run `oracle_a.py` and `oracle_b.py` under `-I -B`, `-I -O -B`, and `-I -B -W error` (all 6 exit 0, zero bare `assert`s in scripts, identical output hashes).
5. **Novelty & Comparison Claims Audit:**
   - Inspect `README.md`, `FINDINGS.md`, and `REPORT.md` to confirm that claims are honest, exact, and bounded (upper bound of 22 products / 54 additions, finite shared-addition lower bounds apply to the two published factor sets, global additive optimality explicitly stated as open, honest weighted-cost crossover `> 17/4`).
6. **External Prose Gate:**
   - Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" <md_file> --dupes --strict` on every Markdown file in the deliverable (must exit 0 with 0 failures and 0 warnings).
7. **Target PR Repo Readiness (`Foundation-0/math0` @ `studies/fast-matmul-flip-graph-records/`):**
   - Confirm clean file permissions, zero stray files outside `SHA256SUMS`, and no path collision.

Re-verify `sha256sum -c SHA256SUMS` on the untouched source, remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local13_skew_matmul/`, and conclude `AUDIT_FLASH_LOCAL13_VERDICT.md` with **`VERDICT: PASS (7/7)`** or **`VERDICT: FAIL`** with exact blockers.
