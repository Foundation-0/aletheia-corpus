# Continuation: Assemble & Seal Frontier V8 Solid-State Battery Dendrite Wall Deliverable

Your prior session already completed all exploratory physics, patching (`work/patch1.py`..`patch13.py`), test runs (`work/t1.py`..`t11.py`, `work/t*.txt`), and wrote the core solver `deliverable/coupled_ccd_solver.py` (42 KB).

**DO NOT repeat exploratory sweeps!** Focus 100% on assembling, verifying, and sealing the clean publication-grade deliverable in `deliverable/`:
1. Inspect `deliverable/coupled_ccd_solver.py` and the latest verified numbers in `work/t10_*.txt`, `work/t11_*.txt`, `work/t9_*.txt`, `work/t8_*.txt`.
2. Build/finalize in `deliverable/`:
   - `coupled_ccd_solver.py` (clean, zero bare `assert`s, R4 3-flag clean)
   - `independent_verifier.py` (independent zero-shared-code check of fracture/electrochemistry conservation laws, CCD scaling bounds, pulse/graded-interlayer mechanisms, and negative controls — zero bare `assert`s!)
   - `run_all.py` (deterministic end-to-end reproduction + verification script, multiprocessing `<= 4`, zero GPU, `RC=0` across `-I -B`, `-I -O -B`, and `-I -B -W error`!)
   - `THEOREM_AND_LEAN_BLUEPRINT.md` (exact chemo-mechanical CCD theorem, sharp obstructions/counterexamples, and Lean 4 formalization blueprint)
   - `README.md` and `FINDINGS.md` (`<= 40` lines, crisp honest numbers, `N0`/`N1` scope, ZERO internal IDs like `V8`, `R1`/`R2`/`R4`, `SOP-*`, `LPI-*`, ZERO `/home/` paths, ZERO em-dashes `—` — verify both pass `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` `0/0`!)
   - `SHA256SUMS` covering all deliverable files (`sha256sum -c SHA256SUMS` `RC=0`).
3. Verify `run_all.py` passes ALL THREE R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) with `RC=0` and zero bare `assert`s before finishing.
