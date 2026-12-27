Conduct a rigorous, independent, blinded cross-family verification audit of the collective synchronisation pure-mathematics deliverable at:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi393_avian_continuum_latency/opus56_pure_math/deliverable`

Write your structured verdict report to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi393_avian_continuum_latency/opus56_pure_math/AUDIT_FLASH_VERDICT.md`

## Non-Negotiable Audit Rules
- NEVER modify any file inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi393_avian_continuum_latency/opus56_pure_math/deliverable`.
- Run all builds, Lean checks, and Python scripts inside an isolated SSD copy: `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_avian_pure_math` (NEVER use `/tmp`!).
- **CRITICAL MATHLIB CACHE RULE:** This project uses Mathlib. Inside `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_avian_pure_math/pkg/lean`, run `lake exe cache get` FIRST (it unpacks prebuilt `.olean` files from `~/.cache/mathlib` in ~15 seconds — NEVER compile Mathlib from source!).
- NEVER run `pkill` or `killall`. NEVER run `leanchecker --help` (it replays Mathlib and exhausts RAM).
- Cap threads: `export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 OMP_NUM_THREADS=4 OPENBLAS_NUM_THREADS=4 MKL_NUM_THREADS=4`.

## Mandatory Checks (All 7 Required)
1. **Pre-audit Checksums:** Verify `(cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi393_avian_continuum_latency/opus56_pure_math/deliverable && sha256sum -c SHA256SUMS)` (`11/11 OK`). Copy `deliverable/` cleanly to `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_avian_pure_math/pkg`.
2. **Static Hygiene Scan (across all 11 files in `pkg/`):**
   - Zero bare `assert` statements in `verify_avian_sync_math.py` (check via Python `ast` parse!).
   - Zero forbidden strings: `/home/`, personal usernames, internal IDs (`LPI-`, `SOP-`, `Track S`, `CS-`, `EXP-Q`, `AUDIT-`, `WHY_PEEL`, `WhyPeel`), em-dashes (U+2014), or model/vendor/CLI names.
   - Confirm no stray `.lake/`, `__pycache__/`, or `.pyc` files inside `deliverable/`.
3. **3-Mode Python Parity & Oracle Integrity (inside `pkg/`):**
   - Run `verify_avian_sync_math.py` in all 3 modes:
     - `python3 -I -B verify_avian_sync_math.py`
     - `python3 -I -O -B verify_avian_sync_math.py`
     - `python3 -I -B -W error verify_avian_sync_math.py`
   - Confirm exit 0, empty stderr, byte-identical stdout across all 3 modes, and confirm `49/49` positive checks pass and `35/35` negative controls are rejected for the predicted reason. Inspect `verify_avian_sync_math.py` to confirm real recomputation (no hardcoded outputs).
4. **Lean 4 Formal Verification (inside `pkg/lean/`):**
   - Scan `AvianSyncPureMath.lean` for forbidden constructs: `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `Float`. Count exact number of `theorem` (and `lemma`, if any) declarations (`160` expected).
   - Run `lake exe cache get` FIRST, then `timeout 120 lake build` (confirm exit 0, 0 warnings in `AvianSyncPureMath.lean`).
   - Run `timeout 240 lake env leanchecker --fresh AvianSyncPureMath` ONCE (do NOT run it twice!). Record exact exit code and elapsed seconds. If `leanchecker --fresh` times out at 240s, also replay `lean/check.sh` (transitive closure export + empty-kernel replay) and record exact result honestly.
   - Write and run your OWN independent `#print axioms` audit script covering **EVERY SINGLE ONE** of the declared theorems in `AvianSyncPureMath.lean`: verify declared count == checked count, and confirm ONLY standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) — zero `sorryAx`, zero custom axioms!
5. **Independent Zero-Shared-Code Spot-Audit (standalone script outside `pkg/`, importing NOTHING from `pkg/`):**
   - Independently re-verify at least 6 core mathematical theorems/obstructions from scratch in exact arithmetic (or high-precision rational/interval check):
     - (a) Centred friction (`0 < Δt²(J/χ)λ < 4`) vs one-sided friction (`4 - 2ηΔt/χ`) Schur stability roots on concrete rational witnesses (including a point strictly in `(4 - 2ηΔt/χ, 4)` where centred is strictly stable and one-sided diverges!).
     - (b) Complex directed-graph Laplacian threshold `J χ (Im μ)² < η² Re μ` AND the 5-point directed nearest-neighbour planar witness having a non-real eigenvalue + growing at `η = 0`, plus the 3-point `0, 2, 3` (`k = 1`) spin-conservation counterexample and `0, 1, 10, 11` (`k = 1`) disconnected union-graph counterexample.
     - (c) Exact optimal damping `η* = 2 sqrt(χ J λ_1)` and critical diameter `L < 2π sqrt(Jχ) / η`.
     - (d) Exact far-field `1/r` multipole remainder bound `ρ^(p+1)/(1-ρ)` attained by aligned points.
     - (e) Exact wavefront-vs-barrier odd-`M` rotating-straggler schedule gap `>= (b-a)((M-1)q - M)` over `Mq` waves on concrete odd `M = 3, 5, 7` and `q = 2, 3`.
     - (f) Non-existence of symmetric-Hessian rotation (`v × b = -MHv` for all `v` forces `b = 0`) and parabolic `[[1,1],[0,1]]` preserving no positive-definite inner product.
6. **External Prose Gate (`--dupes --strict`):**
   - Run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py pkg/README.md pkg/FINDINGS.md pkg/PURE_MATH_OPERATOR_MAP.md --dupes --strict` and report exact failures and warnings per file (itemize any warnings clearly if a minor pre-ship prose adjustment is recommended).
7. **Cleanup & Post-Audit Checksums:**
   - Remove `[REDACTED_SECRET:unix_home_path]/.cache/aletheia-snaps/audit_avian_pure_math`.
   - Re-verify `(cd [REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi393_avian_continuum_latency/opus56_pure_math/deliverable && sha256sum -c SHA256SUMS)` (`11/11 OK`).

## Output Format for `AUDIT_FLASH_VERDICT.md`
- Top-line verdict: `PASS`, `PASS_WITH_PRE_SHIP_FIX`, or `FAIL`.
- Complete 7-row check table with exact counts, exit codes, elapsed times, theorem counts, and axiom breakdown.
- Independent zero-shared-code spot-audit summary.
- Exact itemized pre-ship fixes (or "None").
