# FINDINGS — SIL-2I-01 (`2I` 600-Cell Spherical 11-Design Codebook)

- **PR:** https://github.com/Moissanite-Labs/siliquant/pull/157 (`OPEN`, `MERGEABLE`, `11/11` CI & CodeQL checks GREEN)
- **Branch / HEAD:** `feat/600cell-2i-spherical-11design-codebook` @ `f42dfa50dc6c39cbff94e4c61cc5265562b2cf21` (`studies/600cell-2i-spherical-11design-codebook/`, `STUDY.md` keeps branch isolated from generated hub index)
- **SHA-256:** `certificate.json` = `0d2b1d953b7cf49652827fc0bf06e47b7e535016d367fb7b4194f602de8b803e`; byte-identical `core_json` (Python `-I -B`/`-I -O -B`/`-I -B -W error` + C11 `-O3`/ASan+UBSan) = `5b46369565ad81e0b05d34c89649368531b3a035a4edbe699df3050f578bd96a`
- **Exact `Q(sqrt(5))` Geometry (`WEIGHTS=0`):** `120` unit vertices, antipodal + 4-axis reflection closed, uniform pairwise spectrum `1,12,20,12,30,12,20,12,1`, exact spherical `11`-design (even zonal `1, 1/4, 1/8, 5/64, 7/128, 21/512`), first miss at deg-12 (`133/4096` vs sphere `132/4096 = 33/1024`).
- **Covering-Radius Correction (all `600` tetrahedral cells, strict empty caps `< 0`):** tetrahedral-hole `cos² θ_cov = (7+3√5)/16 ≈ 0.8567627458` (`θ_cov ≈ 22.2387561°`), strictly beating `D4` (`45°`, `cos² = 1/2`); `(5+√5)/8` (`18°`) is the edge midpoint (`(5+√5)/8 > (7+3√5)/16 > 1/2`).
- **Binary64 Voronoi Trap:** `u = (9,-9,9,1)` has exact 3-way tie `{36, 87, 112}` (`(18+18√5)/4`); `binary64` splits tie (`sign = +1`), integer `qsign` recovers all 3.
- **Ablation MSE (512 blocks/dist, unrotated / `H4`; cosine in `certificate.json`; honest mixed kill gate):**

| Codebook (`bpw`) | Gaussian (unrot / H4) | Correlated `pcwsc` (unrot / H4) | Heavy-tail `outlier` (unrot / H4) |
|---|---|---|---|
| `2I-dual-256` (`2.000`) | `0.03445` / `0.03553` | **`0.02861`** / **`0.02933`** | **`0.000409`** / **`0.000409`** |
| `2I-120` (`1.727`) | `0.03780` / `0.03880` | `0.03076` / `0.03165` | `0.010009` / `0.010009` |
| `int2-hypercube` (`2.000`) | **`0.02778`** / `0.04348` | `0.03293` / `0.03795` | `0.081932` / `0.027787` (`2.95×` H4 drop) |
| `random120-x10` (`1.727`) | `0.05221` / `0.05143` | `0.04296` / `0.04503` | `0.041497` / `0.045535` |
| `2O-48` (`1.396`) | `0.06193` / `0.06193` | `0.04732` / `0.04732` | `0.010009` / `0.010009` |
| `D4-24` (`1.146`) | `0.09057` / `0.09057` | `0.08071` / `0.08071` | `0.010009` / `0.010009` |

- **Strict C11 (`src/sixhundred_cell_cert.c`):** `-std=c11 -pedantic -Wall -Wextra -Werror` clean at `-O3` (**`435,413,643` checks/s**) & `-O1 -fsanitize=address,undefined`; upgraded to independently compute all `core_json` fields (11-design moments, deg-12 miss, 600 cells + strict empty caps, edge midpoint, trap, `H4`); `0` CodeQL alerts.
- **Pure-`Init` Lean 4 (`lean/SixHundredCellCodebookCert.lean`):** `Init.Data.Int.Basic` only (`0` Mathlib, `0` `sorry`), **`41` theorems** (upgraded from tautological `equalQ` to exact 120-vertex `zonalSum120` ring sums + explicit tetrahedral cell `[0,21,22,29]` covering proof + strict ordering chain; finite Parseval witnesses labelled honestly), `#print axioms` = `[]`, `leanchecker --fresh SixHundredCellCodebookCert` `RC=0` at **`116.48 MiB`** peak RSS.
- **Adversarial & Hygiene Audit:** `72/72` mutants killed (`0` false accepts); `aletheia audit-check --safety-scan --lean-audit` PASS (`0` leaks/asserts/Lean/safety findings); PR body scrubbed of vendor attribution and revised in `apros` prose; `/tmp/work_2i_siliquant` deleted.
