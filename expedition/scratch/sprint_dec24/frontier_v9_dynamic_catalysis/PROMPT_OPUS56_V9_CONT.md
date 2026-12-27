# Continuation: Assemble & Seal Frontier V9 Dynamic Electrocatalysis Sabatier/BEP Wall Deliverable

Your prior session already built and ran the full C + Python coupled microkinetic/dynamic-potential simulation suite in `work/` (`nl.c`, `lin.c`, `libnl.so`, `liblin.so`, `dual1.py`, `wave.py`, `sens.py`, `four.py`, `pump3.py`, `extra.py`, `scan2.*.json`, `t3.out`, `t4.out`).

**DO NOT repeat exploratory sweeps!** Focus 100% on assembling, verifying, and sealing the clean publication-grade deliverable in `deliverable/`:
1. Inspect the verified outputs in `work/` (`extra.py`, `dual1.py`, `wave.py`, `sens.py`, `pump3.out`, `scan2.*.json`, `nl.c`, `lin.c`) and copy/clean the exact C sources and Python driver into `deliverable/` (compile cleanly from C source inside `run_all.py` with `-O2 -ffp-contract=off -fno-fast-math` — do NOT commit platform-specific `.so` binaries without source!).
2. Build/finalize in `deliverable/`:
   - `catalysis_kernel.c` (clean combined/portable C99 source from `work/nl.c` + `work/lin.c`)
   - `dynamic_catalysis_solver.py` (clean deterministic solver reproducing the Sabatier/BEP static ceiling, dynamic potential resonance gain, dual-site spillover gain, thermodynamic dissipation / Second-Law efficiency accounting, and sharp failure regimes — zero bare `assert`s!)
   - `independent_verifier.py` (independent zero-shared-code verifier checking detailed balance / microscopic reversibility, mass conservation, Second-Law entropy production $\ge 0$, static Sabatier ceiling, and rejecting negative controls — zero bare `assert`s!)
   - `run_all.py` (deterministic end-to-end build + run + verify, multiprocessing `<= 4`, zero GPU, `RC=0` across `-I -B`, `-I -O -B`, and `-I -B -W error`!)
   - `THEOREM_AND_LEAN_BLUEPRINT.md` (exact thermodynamic/microkinetic theorem for beating the static Sabatier/BEP ceiling vs energy cost, sharp obstructions, and Lean 4 blueprint)
   - `README.md` and `FINDINGS.md` (`<= 40` lines, crisp honest numbers, `N0`/`N1` scope, ZERO internal IDs like `V9`, `R1`/`R2`/`R4`, `SOP-*`, `LPI-*`, ZERO `/home/` paths, ZERO em-dashes `—` — verify both pass `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py <file> --dupes --strict` `0/0`!)
   - `SHA256SUMS` covering all deliverable files (`sha256sum -c SHA256SUMS` `RC=0`).
3. Verify `run_all.py` passes ALL THREE R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`) with `RC=0` and zero bare `assert`s before finishing.
