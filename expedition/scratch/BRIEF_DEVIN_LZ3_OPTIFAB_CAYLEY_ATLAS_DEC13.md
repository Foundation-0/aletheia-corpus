# Assignment: Exact Rational Two-Chart Hinged Cayley-Rodrigues SO(3) Atlas for Toolhead Metrology
Working repo: `/tmp/work_lz3_optifab` (`aska-physical/optifab`).
Create branch `feat/hinged-cayley-rodrigues-chart-switch` off `HEAD` and place all new files cleanly inside `studies/hinged-cayley-rodrigues-chart-switch/` (matching `studies/schur-metrology-closure/` and `studies/cycle-thermal-contraction-audit/`; do NOT modify root files or existing workflows).

## Scientific Core (Exact Rational SO(3) Orientation Control & Chart-Switch Guard)
Single-chart Cayley-Rodrigues coordinates `u in R^3` parameterizing `SO(3)` via `R(u) = ((1 - ||u||^2) I + 2 u u^T + 2 [u]_x) / (1 + ||u||^2)` eliminate transcendental trig calls in high-rate robotic/wafer-stage orientation loops, but blow up (`||u|| -> infinity`) as the rotation angle approaches `pi` (antipodal / gimbal-flip singularity).
Construct and formally verify a **two-chart hinged Cayley-Rodrigues atlas** with an exact rational handoff threshold:
1. **Exact Integer/Rational Quaternion-to-Cayley Equivalence (`SO(3)` Exact Orthogonality):**
   - Represent any orientation by a non-zero integer quaternion `q = (w, x, y, z) in Z^4` with squared norm `N(q) = w^2 + x^2 + y^2 + z^2 > 0`, giving the exact rational rotation matrix `R(q) = M(q) / N(q)` where every entry of `M(q)` is an explicit quadratic polynomial in `(w, x, y, z)`.
   - Prove universally over ALL `w, x, y, z : Int` (cleared-denominator exact integer algebra!):
     - `M(q) * M(q)^T = N(q)^2 * I_3` (exact orthogonality of EVERY rational rotation!),
     - `det(M(q)) = N(q)^3` (exact orientation-preserving `SO(3)`, never improper `O(3)` reflection!),
     - Exact composition homomorphism `M(q1 * q2) = M(q1) * M(q2)` (exact Lie-group closure in `Z`!).
2. **Chart-Switch Atlas & Antipodal Singularity Cure:**
   - Primary chart `Chart 0` (identity-centered): valid whenever `w^2 >= x^2 + y^2 + z^2` (rotation angle `<= pi/2`), giving exact rational Rodrigues vector `u_0 = (x/w, y/w, z/w)` with guaranteed bounded norm `||u_0||^2 <= 1` and condition number `1 + ||u_0||^2 <= 2`!
   - Secondary hinged chart `Chart 1` (rotated by exact `pi` around a chosen axis, e.g., `h = (0, 1, 0, 0)` giving `q' = h * q = (-x, w, -z, y)`, plus full 4-chart `I, i, j, k` quaternion cover proving `max(w^2, x^2, y^2, z^2) >= N(q)/4` so at least ONE chart ALWAYS satisfies `||u_c||^2 <= 3` and NEVER blows up for ANY `q != 0`!).
   - Construct explicit **Antipodal Blowup Negative Control**: a sequence approaching `pi` rotation (`w = 1, x = 2^k, y = 0, z = 0` for `k = 1..16`) showing single-chart `||u_0||^2 = 4^k -> infinity` (and `binary64` catastrophic loss of orthogonality at `k = 28`), whereas the hinged chart keeps `||u_1||^2 = 4^{-k} <= 1/4` with exact `0` orthogonality defect!
   - **Hysteresis Metrology Guard:** Verify a smooth multi-step 3D toolhead trajectory (`>= 256` exact rational steps sweeping through `theta = pi`) with exact hysteresis band `w^2 <= (1/2) N(q)` vs `w^2 >= (3/4) N(q)` proving `0` chattering switches, `0` singular steps, and exact rotation continuity `R_chart0(u_0) == R_chart1(u_1)` at every handoff step!

## Mandatory 4-Language Independent Verification (ZERO Tautologies!)
1. **Pure-`Init` Lean 4 Proofs (`studies/hinged-cayley-rodrigues-chart-switch/lean/`):**
   - Match installed Lean (`lean --version`, expect `4.36.0`). Pure `Init` ONLY (ZERO Mathlib, ZERO `sorry`, ZERO `axiom`, ZERO `native_decide`, ZERO `Classical.choice`).
   - **STRICT ANTI-VACUITY RULE:** ZERO hardcoded numeric `9 = 9` or `rfl`-on-literals tautologies! Prove `>= 32` **genuinely universally quantified** algebraic theorems over `Int`: quaternion norm multiplicativity `N(q1*q2) = N(q1)*N(q2)`, all 9 entries of `M(q) * M(q)^T = N(q)^2 * I_3`, `det(M(q)) = N(q)^3`, `M(q1*q2) = M(q1)*M(q2)` (or column-wise rotation action), 4-chart pigeonhole `4 * max(w^2,x^2,y^2,z^2) >= w^2+x^2+y^2+z^2`, exact chart equivalence `R(h * q) = R(h) * R(q)`, and bounded Rodrigues denominator `||u||^2 <= 3`.
   - Every single theorem MUST have `#print axioms <name>` reporting `[]` (no axioms).
   - Run `lake build` (`RC=0`) and `$HOME/.local/bin/leanchecker --fresh` (`RC=0`, record peak RSS `<200 MiB`).
2. **Exact Python Oracle (`studies/hinged-cayley-rodrigues-chart-switch/python/verify_cayley_atlas.py`):**
   - Pure stdlib (`int`, `fractions.Fraction`, `hashlib`, `json`, `sys`); ZERO bare `assert`s; deterministic `certificate.json` + SHA-256; kills `>= 72` forged certificates across `>= 6` tamper classes (`0` false accepts).
   - Byte-identical stdout across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`.
3. **Independent C11 Strict Verifier (`studies/hinged-cayley-rodrigues-chart-switch/src/cayley_atlas_cert.c`):**
   - Independently recomputes ALL quaternion matrices, orthogonality/determinant identities, chart handoffs, and mutant rejections from parsed inputs using overflow-checked `__int128` arithmetic (ZERO hardcoded summary literals!).
   - Compile & pass `-std=c11 -O3 -Wall -Wextra -Werror -pedantic` (report benchmark rotations/s) AND `-std=c11 -O1 -g -fsanitize=address,undefined -Wall -Wextra -Werror -pedantic`, byte-identical to Python.
4. **End-to-End Check, Hygiene & PR Ship:**
   - Include `check.sh` and concise technical `STUDY.md` (ZERO internal IDs like `LPI-*`/`EXP-*`/`SOP-*`/`LZ-*`/`B32`/`S131`, ZERO `[REDACTED_SECRET:unix_home_path]` paths, ZERO AI/model names, ZERO secrets).
   - Clean `.lake/`, binaries, and `__pycache__` before commit.
   - Run `$HOME/.local/bin/aletheia audit-check studies/hinged-cayley-rodrigues-chart-switch --safety-scan --include-host-hygiene --lean-audit --json` (`PASS`, `0` findings).
   - Commit cleanly on `feat/hinged-cayley-rodrigues-chart-switch`, push to `origin`, open PR on `aska-physical/optifab` via `gh pr create`, and check `gh pr checks` once.
   - Write a compact `<=25L` findings receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_DEVIN_LZ3_OPTIFAB_CAYLEY_ATLAS_DEC13.md` and remove `/tmp/work_lz3_optifab` ONLY after push + PR verified.
