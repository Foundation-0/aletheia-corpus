# FINDINGS: SUBQ-S3 Krawczyk × Sylvester Inertia × Morse Parity Braid

- **PR:** https://github.com/Foundation-0/spectral-inertia/pull/6 (OPEN, unmerged, add-only `studies/krawczyk-sylvester-morse-braid/`)
- **Branch / HEAD SHA:** `feat/krawczyk-sylvester-morse-braid` @ `1923810a337999062f5b63efd8963f17b88f45cc`
- **CI (`gh pr checks 6`):** `PASS` (`2/2` successful: `CodeQL/Analyze (python)` `43s`, `CodeQL` `4s`; `0` failing/pending)
- **Canonical `certificate.json` SHA-256:** `97d3a46fb07deaf04d6f35bf328bb85af32c4025e2c5079f1fa243fbc57cdde7` (`2,035` B)
- **Maxwell `n = 4` Coulomb (11 equilibria):** `55/55` disjoint box pairs, `11/11` Krawczyk contractions (`rho_max = 60695809327360 / 1152921504606846976` ≈ `5.2645e-5`), `11/11` harmonic traces (`max_width = 1458 / 2^30`), `V` profile `[0,4,7,0]` (`+3`), `E = -∇V` profile `[0,7,4,0]` (`-3 = 1 - 4`).
- **Grid blind spots (`11^3 = 1,331` pts):** polynomial 3D (grid floor `1/1600`, interior det `-3/1600`, cell `[-3,1]`) and real 4-charge Coulomb (all vertices `(1,0,2)`, eq `#2` in cell `[5,5,0]` flipped `(2,0,1)`): both caught by interval Sylvester.
- **Pivoted `0 ∈ Δ₁` & `binary64` trap:** permutation `(2,1,0)` certifies `(2,0,1)` (`det3 ∈ [-3060000, -2940000]`); exact cleared harmonic matrix (`D = 3355443200`) certifies field index `1` (parity `-3`), while `binary64` cancellation flips to index `2` (parity `-1`).
- **3D fold pair:** adjacent branches `(1,0,2)` / `(2,0,1)` (`indices [1,2]`, `rho = 16/64`), signed sum `0`.
- **Python verifier (`python/verify_krawczyk_morse.py`):** stdlib-only exact-$\mathbb{Q}$, `0` bare `assert`s, bit-exact 3-mode parity (`-I -B`, `-I -O -B`, `-I -B -W error`), **`76/76` mutants killed** (`0` survivors).
- **C11 verifier (`src/krawczyk_sylvester_morse.c`):** `-std=c11 -pedantic -Wall -Wextra -Werror` (`0` warnings, explicit `(i128)`/`(u128)` widening casts):
  - `-O3` (`40M` iters): `25.54M` wall / `25.89M` CPU checks/s (`checksum=e209a6e79c1f33dc`); `check.sh` (`20M` iters): `28.62M` wall checks/s (`checksum=34e30e7cfc092dd4`).
  - `-O1 -fsanitize=address,undefined` (`2M` iters): `6.75M` wall checks/s (`checksum=59cf684c4648cbb0`), `0` ASan/UBSan diagnostics.
  - Both byte-identical to Python & `certificate.json`.
- **Lean `4.36.0` (`lean/KrawczykSylvesterMorseCert.lean`):** `prelude` + `Init.Data.Int.Basic` + `Init.NotationExtra` (`0` Mathlib, `0` `sorry`, `0` `Classical.choice`), **`107/107` public theorems depend on `[]` (zero axioms)**, `lake build` `1.72 s` (`278.87 MiB` RSS), `leanchecker --fresh KrawczykSylvesterMorseCert` `RC=0` in `1.80 s` (**`178.20 MiB` peak RSS**).
- **Audit & Hygiene:** `aletheia audit-check --safety-scan --lean-audit` `PASS` (`12` files, `0` findings), `0` forbidden tokens/IDs/paths/model names, root `run_all.py` `PASS` (`16/16` unit tests, `41/41` mutants), `./check.sh` `PASS`.
- **Cleanup:** `/tmp/work_s3_inertia` and temporary `/tmp` scratch files removed.
