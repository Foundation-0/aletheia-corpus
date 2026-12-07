# Stage-1 Report: S236 Foundation-0 Tri-Cornerstone Track

- **Mode**: `live_lean` (`in_script`)
- **Overall Pass**: `True`
- **Exact-Q vs Independent Oracle Parity**: `True`
- **Lake Build**: `PASS`
- **Lean Total Theorems**: `83`
- **NonVacuity Bundles Verified**: `27`
- **Lean Axiom Union**: `Quot.sound, propext`
- **Gate M3 (`comparator.json`)**: `PASS` (`enable_nanoda=True`, `theorem_names=83`)
- **Hygiene**: `files_scanned=16`, `pyc_count=0`, `host_leaks=0`

## Lean Modules
- `CircCSS.lean`: `m1=PASS`, `m2=PASS`, `theorems=18`
- `GaugeShadow.lean`: `m1=PASS`, `m2=PASS`, `theorems=24`
- `HalfTie.lean`: `m1=PASS`, `m2=PASS`, `theorems=11`
- `SchurOmitted.lean`: `m1=PASS`, `m2=PASS`, `theorems=16`
- `TuranTrace.lean`: `m1=PASS`, `m2=PASS`, `theorems=14`

## Exact-Q & Integer Highlights
- `BB144`: `n=144`, `entries=5184`, `nonzero=0`, `rank_x=66`, `rank_z=66`, `k=12`
- `Half-tie (q=3329)`: `witnesses=[832]`, `naive_eq_rhu_all=True`
