Update on the January 1, 2027 formalization and upstream runs (all checks passed with zero `sorry`, zero custom axioms, `lean -DwarningAsError=true`, `leanchecker --fresh`, and `verify_apros_gate.py --dupes --strict` clean):

## Upstream (`tristanbuckmaster/navier-stokes`)

- `#30`: follow-up comment referencing the streaming certificate index and codec PR below (`header_index.ndjson.gz` 151.5 KB covering 7,643 real tar headers across 141.45 GB, plus the lossless `.nsz` round-trip CLI).

- `#32`: comparator wiring fix (`6` files, `+36/-2`, addressing `#26`); `lake build` passed on Lean `v4.33.1` (`10963` jobs, `2267` `.olean` files, including `CellLayerChallenge`, `CellLayerTheorems`, and `Solution`).

- `#33`: guards `Disc.cos_sin` (`certificate/nsorbit/holds/covers.py`, lines 209-218) with `monitor.disc(size, True)` and finite-centre `radius = inf` fallback on overflow or non-finite inputs (CPU-only `torch` check: bit-exact on finite discs).

- `#34`: guards `Disc.__init__` (lines 174-177, orthogonal to the `cos_sin` patch) so non-finite centres or radii cannot turn `math.inf` into `nan` (fixing `Disc(0+0j, 0).inv()`, `Disc(nan, 0).sqrt()`, and `Disc(0.5, nan).upper()/ellipse()`).

## Organization PRs

- `Moissanite-Labs/diffusion#11`: `DiffusionThermalBridge.lean` (`97` pure-`Init` theorems) plus R4 3/3 verifier (`140,343` checks).

- `Foundation-0/math0`: `#651` (streaming certificate index and `.nsz` codec), `#652` (`MixedRadixZornCrt.lean`, `96` theorems), and `#653` (`RelAlgRigidityAndSchur.lean`, `78` theorems).

- Total Lean 4.37.1 pure-`Init` or prelude theorems shipped across the current `math0` and `diffusion` run: 1,641.
