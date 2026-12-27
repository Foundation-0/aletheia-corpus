Complete and seal the independent, blinded cross-family verification audit (R2 fast seal) of the collective synchronisation pure-mathematics deliverable at:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi393_avian_continuum_latency/opus56_pure_math/deliverable`

Write your structured verdict report to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi393_avian_continuum_latency/opus56_pure_math/AUDIT_FLASH_VERDICT.md`

## Time-Budget Note (Why R2 Exists)
In R1, all 7 checks succeeded, but `timeout 240 lake env leanchecker --fresh AvianSyncPureMath` consumed 240s timing out (exit 124) on this Lean v4.36.0 + Mathlib dependency graph, causing the 600s outer budget to expire right after Check 7 cleanup before `AUDIT_FLASH_VERDICT.md` was written. In R2:
- **DO NOT** run `lake env leanchecker --fresh` (record honestly that `--fresh` timed out at 240s in R1 on Mathlib v4.36.0 and is replaced by `lean/check.sh`'s full 46,366-declaration transitive-closure empty-kernel replay + your own independent `#print axioms` check on all 160 theorems!).
- Complete all 7 checks cleanly in ~3 minutes and write `AUDIT_FLASH_VERDICT.md` well before the 480s timeout!

## Non-Negotiable Audit Rules
- NEVER modify any file inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi393_avian_continuum_latency/opus56_pure_math/deliverable`.
- Run all builds and checks inside `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_avian_pure_math_r2` (NEVER `/tmp`).
- NEVER run `pkill` or `killall`. NEVER run `leanchecker --help`.
- Cap threads: `export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=4 OPENBLAS_NUM_THREADS=4 MKL_NUM_THREADS=4`.

## Mandatory Checks (All 7 Required)
1. **Pre-audit Checksums:** Verify `sha256sum -c SHA256SUMS` (`11/11 OK`) in `deliverable/`, copy cleanly to `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_avian_pure_math_r2/pkg`.
2. **Static Hygiene Scan:** Python `ast` parse confirming 0 bare `assert` in `verify_avian_sync_math.py`; scan all 12 files (`11` payload + `SHA256SUMS`) for `/home/`, usernames, `LPI-`, `SOP-`, `Track S`, `CS-`, `EXP-Q`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`, em-dashes (U+2014), model/vendor/CLI names; 0 stray `.lake/`/`__pycache__`/`.pyc`.
3. **3-Mode Python Parity:** Run `verify_avian_sync_math.py` under `-I -B`, `-I -O -B`, and `-I -B -W error` (exit 0, empty stderr, byte-identical stdout, `49/49` positive checks pass, `35/35` negative controls rejected).
4. **Lean 4 Formal Verification (inside `pkg/lean/`):**
   - Scan `AvianSyncPureMath.lean` for `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `Float` (0 expected) and count `theorem` declarations (`160` expected).
   - Run `lake exe cache get` FIRST, then `lake build`, then `bash check.sh` (verify full transitive-closure empty-kernel replay succeeds cleanly!).
   - Run your OWN independent `#print axioms` script covering all 160 declared theorems (verify 160 declared == 160 checked, ONLY `[propext, Classical.choice, Quot.sound]`, 0 `sorryAx`, 0 custom axioms).
5. **Independent Zero-Shared-Code Spot-Audit (standalone script outside `pkg/`, importing NOTHING from `pkg/`):**
   - Verify from scratch: (a) centred `0 < x < 4` vs one-sided `4 - 2ηΔt/χ` gap witness; (b) complex directed-graph `J χ (Im μ)² < η² Re μ` + 5-pt directed k-NN non-real eigenvalue + `0, 2, 3` non-symmetric spin witness + `0, 1, 10, 11` disconnected union witness; (c) optimal damping `η* = 2 sqrt(χ J λ_1)` & critical diameter `2π sqrt(Jχ)/η`; (d) `1/r` multipole remainder `ρ^(p+1)/(1-ρ)`; (e) wavefront-vs-barrier odd-`M` rotating-straggler bound `(b-a)((M-1)q - M)`; (f) `v × b = -MHv` forces `b = 0` & parabolic `[[1,1],[0,1]]` inner-product obstruction.
6. **External Prose Gate (`--dupes --strict`):**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py pkg/README.md pkg/FINDINGS.md pkg/PURE_MATH_OPERATOR_MAP.md --dupes --strict` and report exact failures and warnings per file.
7. **Cleanup & Post-Audit Checksums:**
   - Remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_avian_pure_math_r2`.
   - Re-verify `(cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi393_avian_continuum_latency/opus56_pure_math/deliverable && sha256sum -c SHA256SUMS)` (`11/11 OK`).
8. **Write `AUDIT_FLASH_VERDICT.md`** with top-line verdict (`PASS` or `PASS_WITH_PRE_SHIP_FIX`), 7-row table, spot-audit summary, honest note on `leanchecker --fresh` 240s Mathlib v4.36.0 timeout vs `check.sh` 46,366-declaration empty-kernel replay, and itemized fixes (if any).
