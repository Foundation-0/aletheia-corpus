# Door 25 — World-Record Bilinear Tensor-Rank Hunt (`O_s < 22`, Fano `< 21 / < 24`, Compact `O <= 23`) + Exact Law-4 Prior-Art Audit

**Context & Ground Truth:**
Door 18 (`shtuka_legs_door/door18_tensor_complexity_fmm/DOOR18_TENSOR_COMPLEXITY_X_FMM_REPORT.md` + `schemes.json` + `verify_door18_tensor_fmm.py`) ALREADY verified R4 3/3 exact tensor schemes:
- **Split Octonions `O_s` (Zorn coordinates):** `Z22` = **22 pure-ternary (`{-1, 0, 1}`, division-free) bilinear products** (beating Cariow & Cariowa `arXiv:1503.01058` 28-product scheme; unrestricted lower bound `14`).
- **Compact 7D Fano Cross Product (`u x_O v`):** `F21` = **21 rational products** (`2.00x` vs `42` schoolbook) and `F24` = **24 pure-ternary products** (cyclic-symmetry class exact minima: `21` over `Q`, `29` ternary; unrestricted lower bound `15`).
- **Compact Octonions `O`:** `O26` = 26 rational, `O29` = 29 ternary (external reported bound: `24` over `Q`; unrestricted lower bound `18`).
- Door 18 ALSO proved a **98.5x lossless search pruning rule** (`1,188,864 -> 12,072` pair probes).

**STRICT RULES:**
1. **CPU ONLY (`CUDA_VISIBLE_DEVICES=""`), ZERO Lean, ZERO GPU.**
2. **EXACT ARITHMETIC ONLY for every claimed witness:** Every tensor decomposition `T_{ijk} = sum_{s=1}^r U_{is} V_{js} W_{ks} / d_s` MUST be verified with exact integers / `fractions.Fraction` across ALL `n^3` entries (`512` for octonions/split-octonions, `343` for 7D Fano) with **ZERO residual (`0/1` exact)**. Floats may NEVER be used to certify a rank witness!
3. **Honest Law-4 Novelty Accounting (`N0`/`N1`/`N2`):** Never claim a world record without checking prior art (both local scratch/portals AND any literature citations/bounds we know or can verify from local files; do NOT bypass any paywall or fabricate citations — clearly label what was checked directly vs. known literature gaps!).

## Mission — Push the Exact Rank Frontier & Certify Exact Bounds

Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door25_octonion_fano_record_hunt/`

### Objective 1 — Break Split Octonions `O_s` Below `22` (Target: `<= 21` or `<= 20` Exact Bilinear Products!)
- Start from Door 18's exact `Z22` scheme in `door18_tensor_complexity_fmm/schemes.json`.
- Notice the algebraic structure of Zorn's vector-matrix algebra `O_s = { [[a, u], [v, b]] : a,b in R, u,v in R^3 }`:
  - Product of `(a, b, u, v)` and `(c, d, x, y)` is:
    - `(ac + u.x, bd + v.y, a x + d u - v x y, c v + b y + u x x)`!
  - WAIT A SECOND! Look at the two `3D` cross products `v x y` and `u x x` PLUS two `3D` dot products `u.x` and `v.y` PLUS scalar-vector terms `ax, du, cv, by` PLUS `ac, bd`!
  - Use **exact flip-graph search (Kauers-Moosbauer / Heule-Kauers-Seidl style flips + reductions)** over `F_2`, `F_3`, `Z`, and `Q`, PLUS **change of basis in `GL_8(Q)` / `GL_8(Z)`** AND **algebraic structure decomposition** (combining Bilinear/Karatsuba/Strassen/Winograd tricks on `ac + u.x` with `v x y` and `u x x`!) to systematically search for an exact rank **`r <= 21`, `20`, `19`, or `18`** decomposition of `O_s` over `ZT ({-1,0,1})`, `Z`, and `Q`!
  - **CRITICAL CHECK:** If you find a scheme over `F_2` or `F_3`, lift it to exact `Z` or `Q` (Hensel / exact linear-system / rational reconstruction) and verify `T_{ijk}` holds **EXACTLY over `Q` (and `Z` / `ZT`)**, NOT merely mod 2!

### Objective 2 — Break Compact 7D Fano Cross Product Below `21` Rational OR Below `24` Ternary (Breaking Cyclic Symmetry!)
- Door 18 proved that WITHIN the cyclic-7 symmetry class, `21` over `Q` and `29` over `ZT` are exact minima.
- Door 18 ALREADY broke out of cyclic-7 symmetry to find `F24` (`24` ternary)!
- Now apply **unconstrained flip-graph + reduction search** (starting from `F21` over `Q` and `F24` over `ZT`, plus Zorn-to-compact complexification / Cayley-Dickson / `G_2`-orbit basis changes) to hunt for:
  - Compact Fano cross product over `Q` with **`r <= 20` (or `<= 19`)** products, AND/OR
  - Compact Fano cross product over `Z` / `ZT ({-1,0,1})` with **`r <= 23`, `22`, or `21`** products!

### Objective 3 — Compact Octonions `O`: Reproduce or Beat `24` Rational & Push Ternary Below `29`!
- Door 18 reached `O26` rational and `O29` ternary, citing external `24`-product rational bounds (Jain `arXiv:2608.16649`, [REDACTED_EXCLUDED:recon_ref] D16, `bochencs/opb-p7-tensor-rank`).
- Inspect whether any local portal files exist under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/` for `opb-p7`, `[REDACTED_EXCLUDED:recon_ref]`, `octonion`, `fmm-oblique`, or `local49` (bounded read-only grep).
- Run flip-graph search + Cayley-Dickson / Moufang / `Spin(7)` basis optimization on `O26` / `O29` (and from `F21`/best Fano scheme + quaternion `H` 8-product optimal de Groote scheme!) to:
  1. Construct an explicit, self-contained, exact-`Q` **`<= 24`** (and hunt hard for **`23`**!) compact octonion multiplication scheme, AND
  2. Push pure-ternary (`ZT`) compact octonion multiplication strictly below `29` (target **`<= 27` or `<= 26`**)!

### Objective 4 — Tighten Unrestricted Lower Bounds (Substitution / Koszul / Flattening)
- Check whether the substitution method, Alder-Strassen, Landsberg-Ottaviani Young flattenings, or exact matrix-pencil Kronecker-Weierstrass rank bounds can tighten any of the three unrestricted lower bounds (`14` for `O_s`, `15` for 7D Fano, `18` for `O`) over `Q` or `R`! (Only claim a tighter bound if you give an airtight, machine-verified exact proof!)

## Deliverables (in `door25_octonion_fano_record_hunt/`)
1. `schemes_door25.json` — every new exact winning scheme `(U, V, W, d)` with exact integer entries, additive complexity count (naive + CSE-reduced additions), and exact basis specification.
2. `verify_door25_tensor_records.py` — 100% exact `int`/`Fraction` standalone zero-shared-code verifier checking EVERY claimed scheme against the canonical multiplication tables of `O_s` (both Zorn and split-unit bases, proving exact `GL_8(Q)` isomorphism!), 7D Fano cross product, and compact `O` (plus any improved lower-bound certificates). ZERO floats, ZERO bare `assert`s!
3. `verify.sh` — AST lint + R4 3/3 byte-identical verification (`-I -B`, `-I -O -B`, `-I -B -W error`, `cmp`) -> `verify_stdout.txt`, `verify_receipt.txt`.
4. `SHA256SUMS` covering all artifacts.
5. `DOOR25_OCTONION_FANO_RECORD_HUNT_REPORT.md` — ruthless Law-4 scoreboard (`Before Door 18` -> `Door 18` -> `Door 25` -> `Published Literature`, explicit `N0`/`N1`/`N2` status, exact operation counts, and honest report of every target that broke a record AND every wall that held!).
