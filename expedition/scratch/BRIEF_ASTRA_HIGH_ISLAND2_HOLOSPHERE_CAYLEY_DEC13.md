# Assignment: Exact Rational Cayley Geodesic Retraction & Stiefel Control-Frame Orthogonality Certificates
Working repo: `/tmp/work_island2_holosphere` (`Moissanite-Labs/holosphere`).
Create branch `feat/cayley-geodesic-retraction-vctrl` off `HEAD` and place all new files cleanly inside `studies/cayley-geodesic-retraction-vctrl/` (matching `studies/fourier-mux-holosphere-v5/`; do NOT modify root files or existing workflows).

## Scientific Core (Exact Rational Cayley Retraction vs Euclidean Drift on `SO(3)` and `SO(4)`)
Manifold-constrained neural steering, low-frequency control frames, and Stiefel/orthogonal parameter updates require stepping along the tangent space `W^T = -W` of `SO(n)` without drifting off the orthogonal manifold. Naive Euclidean updates `E(W) = I - 2W` break orthogonality at every step, whereas the rational Cayley retraction `Y(W) = (I - W)(I + W)^{-1}` stays algebraically exact on `SO(n)` using ONLY rational arithmetic (zero trig/SVD/matrix-exp!).
Build and formally verify four exact rational modules:
1. **Universal `SO(3)` Exact Rational Cayley Retraction (Cleared Denominator over `Int`):**
   - For ANY skew-symmetric `3x3` integer matrix `W(a,b,c)` (`w_12=-c, w_13=b, w_23=-a`, scale denominator `s > 0`), `det(sI + W) = s(s^2 + a^2 + b^2 + c^2) > 0` NEVER vanishes!
   - Define the exact numerator matrix `C_3(s,a,b,c)` and denominator `D_3 = s^2 + a^2 + b^2 + c^2` such that `Y_3 = C_3 / D_3 = (sI - W)(sI + W)^{-1}`.
   - Prove universally over ALL `s, a, b, c : Int`:
     - `C_3^T * C_3 = D_3^2 * I_3` (exact orthogonality of EVERY rational `3x3` Cayley retraction!),
     - `C_3 * C_3^T = D_3^2 * I_3`,
     - `det(C_3) = D_3^3` (exact `SO(3)` orientation preservation!),
     - Exact Cayley-axis invariance `C_3 * [a, b, c]^T = D_3 * [a, b, c]^T` (fixed axis!).
2. **Universal `SO(4)` Exact Rational Cayley Retraction (`6` Free Skew Variables over `Int`):**
   - For ANY `4x4` skew-symmetric integer matrix `W(w01,w02,w03,w12,w13,w23)`, `det(I + W) = 1 + S_2 + P^2 >= 1` where `S_2 = sum w_{ij}^2` and `P = w01*w23 - w02*w13 + w03*w12` is the Pfaffian (`det(I + W) >= 1` strictly positive ALWAYS!).
   - Define the exact cleared-denominator numerator matrix `C_4(W)` over `D_4 = 1 + S_2 + P^2` such that `Y_4 = C_4 / D_4 = (I - W)(I + W)^{-1}`.
   - Prove universally over ALL 6 integer variables:
     - `D_4 = 1 + S_2 + P^2 >= 1` (strict invertibility — NEVER singular!),
     - `(I + W) * C_4 = D_4 * (I - W)` (exact matrix inverse identity!),
     - `C_4^T * C_4 = D_4^2 * I_4` (exact orthogonality in `4D`!).
3. **Exact Euclidean-Drift vs Cayley-Preservation Separation & Quantized Retraction Stability:**
   - Prove universally that naive tangent-space Euclidean update `E(W) = I - 2W` (with `W^T = -W`) satisfies `E(W)^T E(W) - I = 4 W^T W`, whose exact Frobenius squared error `||E^T E - I||_F^2 = 16 ||W^T W||_F^2 > 0` for every `W != 0` — whereas Cayley `Y(W)` has **exact `0` orthogonality defect** and exact first-order agreement `Y(tW) - (I - 2tW) = 2 t^2 W^2 (I + tW)^{-1}` (`O(t^2)` tangent fidelity!).
   - Verify a deterministic `64`-step control-frame steering trajectory (`3D` and `4D`) comparing:
     (a) Exact rational Cayley composition (cumulative orthogonality error `= 0`, norm error `= 0`),
     (b) Unprojected Euclidean tangent steps (monotonic geometric norm/orthogonality blowup!),
     (c) Quantized rational Cayley (`q_step = round_even(B * Y) / B` at bit grids `B in {16, 64, 256}`) with an exact deterministic upper bound on post-quantization orthogonality defect `||Q^T Q - I||_F^2 <= eps(B)` (showing how low-frequency manifold control frames survive quantization without norm runaway!).
4. **Floating-Point Negative Control:**
   - Demonstrate a large-skew `binary64` negative control (`2^{27}`) where naive floating-point `(I-W)(I+W)^{-1}` loses orthogonality completely (`||Y_f^T Y_f - I|| > 0.5`), confined strictly to a volatile negative control, while exact integer Cayley preserves `0` defect.

## Mandatory 4-Language Independent Verification (ZERO Vacuity!)
1. **Pure-`Init` Lean 4.36.0 Proofs (`studies/cayley-geodesic-retraction-vctrl/lean/`):**
   - Pure `Init` ONLY (ZERO Mathlib, ZERO `sorry`, ZERO `axiom`, ZERO `native_decide`, ZERO `Classical.choice`).
   - Prove `>= 45` **genuinely universally quantified, non-tautological** theorems over `Int` (ZERO hardcoded `9=9` tautologies!): full `SO(3)` orthogonality (all 9 entries + `det = D_3^3` + fixed axis), full `SO(4)` `D_4 = 1 + S_2 + P^2 >= 1` + `(I+W)*C_4 = D_4*(I-W)` + orthogonality `C_4^T * C_4 = D_4^2 * I_4`, universal Euclidean drift `E^T E - I = 4 W^T W` and strict positivity for `W != 0`, and quantized perturbation norm bound!
   - Include `#print axioms <thm>` for EVERY theorem — every single one must report `[]` (no axioms).
   - Run `lake build` (`RC=0`) and `$HOME/.local/bin/leanchecker --fresh` (`RC=0`, record peak RSS `<200 MiB`).
2. **Exact Python Oracle (`studies/cayley-geodesic-retraction-vctrl/python/verify_cayley_retraction.py`):**
   - Pure stdlib (`int`, `fractions.Fraction`, `hashlib`, `json`, `sys`); ZERO bare `assert`s; deterministic `certificate.json` + SHA-256; kills `>= 80` forged certificates across `>= 8` tamper classes (`0` false accepts).
   - Byte-identical stdout across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`.
3. **Independent C11 Strict Verifier (`studies/cayley-geodesic-retraction-vctrl/src/cayley_retraction_cert.c`):**
   - Independently recomputes ALL `3x3` & `4x4` Cayley retractions, orthogonality/determinant identities, `64`-step trajectories, quantization error bounds, and all `>=80` mutant rejections from parsed inputs using overflow-checked `__int128` arithmetic (ZERO hardcoded summary literals!).
   - Compile & pass BOTH `-std=c11 -O3 -Wall -Wextra -Werror -pedantic` (report benchmark retractions/s) AND `-std=c11 -O1 -g -fsanitize=address,undefined -Wall -Wextra -Werror -pedantic`, byte-identical to Python.
4. **End-to-End Check, Hygiene & PR Ship:**
   - Include `check.sh` and concise technical `STUDY.md` (clean direct prose, ZERO internal IDs like `LPI-*`/`EXP-*`/`SOP-*`/`S132b`, ZERO `[REDACTED_SECRET:unix_home_path]` paths, ZERO AI/model names, ZERO secrets).
   - Remove `.lake/`, binaries, and `__pycache__` before commit.
   - Run `$HOME/.local/bin/aletheia audit-check studies/cayley-geodesic-retraction-vctrl --safety-scan --include-host-hygiene --lean-audit --json` (`PASS`, `0` findings).
   - Commit cleanly on `feat/cayley-geodesic-retraction-vctrl`, push to `origin` (`Moissanite-Labs/holosphere`), open PR via `gh pr create`, and check `gh pr checks`.
   - Write a compact `<=25L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_ISLAND2_HOLOSPHERE_CAYLEY_DEC13.md` and remove `/tmp/work_island2_holosphere` after verified push.
