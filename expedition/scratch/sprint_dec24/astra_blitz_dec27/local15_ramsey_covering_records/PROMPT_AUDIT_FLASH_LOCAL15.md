# Independent Blinded Verification Audit: Multicolor Ramsey Number Record `R(C_4, C_4, C_4, K_4) >= 36`

Source deliverable (READ-ONLY — never modify!):
`$HOME/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local15_ramsey_covering_records/deliverable/`
Write your audit verdict to:
`$HOME/Projects/expedition/scratch/sprint_dec24/astra_blitz_dec27/local15_ramsey_covering_records/AUDIT_FLASH_LOCAL15_VERDICT.md`

## Rules
- Never modify anything in the source deliverable directory. Copy it to `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local15_ramsey/` for all tests and DELETE that temp copy when done.
- Keep `CUDA_VISIBLE_DEVICES=""` and `OMP_NUM_THREADS=2`.
- **CRITICAL LEAN 4.37.1 SAFETY:** NEVER run `leanchecker --help`, `leanchecker --version`, or bare `leanchecker` without `--fresh <ModuleName>`. Only run `lake build --wfail` and `lake env "$HOME/.local/bin/leanchecker" --fresh -v Quadrilateral`.

## Seven Required Checks
1. **Integrity & Hygiene:**
   - Run `sha256sum -c SHA256SUMS` in source and copy (`13/13 OK`).
   - Confirm ZERO `.lake/`, `__pycache__/`, `.pyc`, `.o`, `.html`, host paths (`/home/`), secrets, internal tracking tags, or vendor/model/CLI names anywhere in the deliverable.
2. **Lean 4.37.1 Fresh Build + Kernel Check:**
   - Confirm `lean-toolchain` is `leanprover/lean4:v4.37.1`, `import Init` only, zero `sorry`, `admit`, custom `axiom`, `native_decide`, `unsafe`, or `Mathlib`.
   - Run `lake build --wfail` and `lake env "$HOME/.local/bin/leanchecker" --fresh -v Quadrilateral` (both exit 0). Confirm `#print axioms` reports only standard Lean axioms or empty.
3. **Zero-Shared-Code Independent Exhaustive Graph Verification:**
   - Write your OWN standalone Python script (`python3 -I -B`, zero code reused from deliverable) reading the 35-vertex edge-coloring matrix directly:
     - Verify symmetric 35x35 matrix, zero/no self-loop diagonal, every unordered pair `{u, v}` (`0 <= u < v < 35`) assigned one of 4 colors (3 `C_4` colors + 1 `K_4` color).
     - Exhaustively test ALL `C(35, 4) = 52,360` 4-subsets: verify ZERO monochromatic `C_4` in colors 0, 1, 2 (checking all 3 cyclic orderings of each 4-subset!) AND ZERO monochromatic `K_4` in color 3!
     - Perform a tamper check: flip edge `{0, 1}` to each forbidden color and verify your independent checker immediately detects forbidden `C_4` or `K_4` copies.
4. **Deliverable Oracles 3-Mode Parity:**
   - Run `oracle_a.py` and `oracle_b.py` under `-I -B`, `-I -O -B`, and `-I -B -W error` (all 6 exit 0, identical SHA-256, zero bare `assert`s, zero float literals).
5. **Novelty & Honest Scope Accounting:**
   - Verify prose accurately cites Radziszowski DS1 rev. 18 §6.3.3(a) (`34..48` -> `36..48`), states optimality remains open, and distinguishes the Lean-proved lower bound from the computational extension check.
6. **External Prose Gate:**
   - Run `python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" <md_file> --dupes --strict` on every Markdown file in the deliverable (exit 0, 0 failures, 0 warnings).
7. **Target PR Repo Readiness (`Foundation-0/math0` @ `studies/ramsey-and-covering-records/`):**
   - Confirm clean permissions, zero stray files outside `SHA256SUMS`, and no path collision.

Re-verify `sha256sum -c SHA256SUMS` on untouched source, delete `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_local15_ramsey/`, and conclude `AUDIT_FLASH_LOCAL15_VERDICT.md` with **`VERDICT: PASS (7/7)`** or **`VERDICT: FAIL`**.
