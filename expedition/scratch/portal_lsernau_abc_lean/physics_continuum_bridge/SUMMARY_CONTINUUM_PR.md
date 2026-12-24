# Grounded taps and the four-point tripod
PR https://github.com/Foundation-0/continuum/pull/87 (open against main)
Commit `22691245364e60b8097183e4d8e2365338c5080a`
Lean file `studies/brownian-tap-schur-tripod/TapTripod.lean`
SHA-256 `f2b4b8150d9c0ab183eddcb46cc91a4cca880c2e53c85d47919a56ef20b65df9`
Lean and Mathlib 4.36.0. Both `lake build` and `lake env lean TapTripod.lean` exited 0 with zero warnings.
All 22 theorems had the same `#print axioms` output apart from the name.
```text
'TapTripod.Clock.tap' depends on axioms: [propext, Classical.choice, Quot.sound]
'TapTripod.Tripod.no_embedding' depends on axioms: [propext, Classical.choice, Quot.sound]
```
- `python3 -I -B verify_tap_tripod.py` exited 0
- `python3 -I -O -B verify_tap_tripod.py` exited 0
- `python3 -I -B -W error verify_tap_tripod.py` exited 0

Each run checked 120 chains, 1,434 tap sets and 4,302 augmented determinants. Tripod values were −3, −4, 4/3 and −32.
Leak grep found zero matches across the eight staged files and PR body. No proof placeholders or bare assertions.
Verified the PR head and removed the temporary worktree.
