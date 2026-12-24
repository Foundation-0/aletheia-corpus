# SOP-27 Why-Peel & Exact Boundary Audit: `Foundation-0/math0#323` Part A (`SchurEig`) & Part B (`S5Chirality`) (`LPI-323` x `LPI-322`)

## Plain-English Intuition (12 Lines, Zero Jargon)
1. **Why Part A (the measurement rule) works in any dimension:** Taking a noisy linear reading shrinks an uncertainty ellipsoid by a volume ratio that equals a simple determinant fraction. Because every Gaussian update just minimizes a quadratic energy, splitting ten measurements into ten single steps, reversing their order, or eliminating hidden wires inside a resistor network all reduce to the same block factorization, so the product of step ratios always equals the batch ratio with zero error.
2. **Where Part A breaks and why it helps chip design:** It breaks only when readings are redundant with zero noise (division by zero), when the energy landscape curves differently depending on the data you observe (like a double-well valley), or when you care about the single worst error direction rather than total volume. When a big passive chip holds a frozen bulk `A` and a small active layer adds a low-rank context update `U, V`, this exact rule avoids re-solving the whole chip and wins by over `2,700x` at rank `32` of `4096` until context rank crosses `39.5%` of chip width (`14.5%` digitally).
3. **Why Part B (the 4D symmetry wall) needs no geometry at all:** You do not need lengths, angles, or rotations to stop the 120-element shuffle group `S_5` from fitting inside 4D volume-preserving matrices (`det = 1`). Just two shuffles inside `S_5` (a 5-step cycle and a 4-step rescaler) force every 4D matrix representation to act as a 4-way cycle on four distinct directions, which automatically flips orientation (`det = -1`).
4. **The exact prime boundary of Part B:** That flip fails ONLY in arithmetic modulo `2` (where `-1` equals `+1`) or modulo `5` (where five equal ones sum to zero, shrinking the 4D space to a 3D space whose extra 4th slot cancels the sign flip). In arithmetic modulo `3` (and every prime except `2` and `5`) the wall still holds! Remarkably, the number `5` is also the determinant of the natural dot product `I + J` on `S_5`, which is the exact same reason turning rational `A_5` matrices into true 4D rotations minimally requires `sqrt(5)`.

---

## 1. Executive Synthesis & Exact-`Q` / Finite-Field Receipt
- **Audited Source:** `Foundation-0/math0#323@1cbf63bcd7129bdadbec89643e17689e2e0a4244` (`305` Zero-Mathlib Lean `4.37.1` theorems: `ExactMatrix` `99`, `SchurEig` `124` [`ChainRule.lean`], `S5Chirality` `82` [`Obstruction.lean`]).
- **New Boundary Oracle:** `scratch/sprint_dec24/whypeel_parta_partb/verify_generalization_boundaries.py` (`540 L`, `sha256=a6c8a36282af4362...`, `0` floats, `0` bare `assert`s, **`26/26` PASS**, **`8/8` planted faults caught**, 3-mode R4 bit-identical stdout `b4b98850664c4f10f7ab10c0e4fdf82aa797015ba306aa5df003ddd347581e3d`).
- **Turn-0 `portal_ingest_interpose.py` RAG Check (`epistemic_rag.sqlite`):** Hit 2/7 pillars (`Architecture & Silicon`: `recurrent_loop_state_transport(woodbury)` -> `HoloSphere-V5` / `S164` / `S189`; `Optimization & Quantization`: `low rank` -> `SiliQuant` `S77` / `S67` / `S175d`), plus direct links to `continuum#70` (`HWI-471.1`), `Moissanite-Labs/kernels#41` (packed `S_5` scan), and `Track S96` (`Inkling-2-Mini`).

---

## 2. Part A Peel: Arbitrary-Dim `SchurEig`, Thomson/DtN (`HWI-471.1`) & Passive-Bulk/MCP (`LPI-322`)

### 2.1 Why It Generalized Beyond 2 Sensors (`SchurEig/ChainRule.lean:15-165`)
- **T4 Bedrock (Block-LU Associativity & Matrix Determinant Lemma):** Every theorem in `ChainRule.lean` reduces to ONE basis-free algebraic identity in `GL_{n+k}(K)`:
  $$\det(A + U C^{-1} V^\top)\det(C) \;=\; \det(A)\det(C + V^\top A^{-1} U).$$
  Because Gaussian conditioning is exact quadratic minimization (`min_z 1/2 [x;z]^T Q [x;z]`), marginalization over arbitrary sensor count `m`, target count `p`, and reading count `k` commutes across orderings and batchings (`A1_dim_3_2_5`: `139191313951/69265907668`; `A1_dim_5_4_3`: `65359133593855/4012900053366`, `batch_Y == batch_O == seq_fwd == seq_rev`, plus non-symmetric `U != V` MDL `409043/1296` & `69380513/3072`).
- **Exact `0/1` Equivalence with `HWI-471.1` (Thomson / Dirichlet-to-Neumann Elimination, `continuum#70`):** On a grounded resistor network with Laplacian `L = [[L_BB, L_BI], [L_IB, L_II]]` (precision matrix `Lambda = Sigma^{-1}`), eliminating internal nodes `I` gives `Lambda_DtN = L_BB - L_BI L_II^{-1} L_IB == Sigma_BB^{-1}` to `0/1`, Thomson energy `E_full == E_DtN = 1191641/15132`, and adding a sensor `s^{-1} a a^T` to `L` equals `SchurEig.downdate(Sigma, a, s)` to `0/1` (`A2_thomson_dtn_eq_gaussian_marginal`; dropping Schur fails by `128963/15132`, `FAULT2`).

### 2.2 Exact `LPI-322` Bridge: Frozen Passive-Chip Bulk `A` + Active "MCP-Like" Context `U, V`
Let a frozen passive bulk encode `N x N` precision `A` (with pre-embedded `A^{-1}`) while a dynamic active context plane injects rank-`r` `A + U C^{-1} V^T`. Comparing dense symmetric Cholesky `F_dense(N) = (1/3) N^3` against Woodbury solves:
- **Digital Woodbury (`W = A^{-1} U` computed digitally):** `F_dig(N, r) = 2 N^2 r + 2 N r^2 + (1/3) r^3` crosses `F_dense` at the unique positive root of `x^3 + 6 x^2 + 6 x - 1 = 0` (`x* ~ 0.1449`): verified exact at `N = 1024`, **`r*_dig = 148`** (`148/1024 = 37/256`, `A3_crossover_digital_N1024`; `r = 200` loses, `FAULT8`).
- **Physically Embedded Passive Bulk (`HWI-472.1` analog/cached `A^{-1} U`, digital cost strictly `2 N r^2 + (1/3) r^3`):** Crosses `F_dense` at the unique positive root of `x^3 + 6 x^2 - 1 = 0` (`x* ~ 0.3955`): verified exact at `N = 1024`, **`r*_pas = 404`** (`101/256`, `A3_crossover_passive_N1024`). At `N = 4096, r = 32` (typical MCP/LoRA context rank), speedup is **`2097152/769 > 2,727x`** (`A3_passive_mcp_N4096_r32_speedup`) with ZERO `N^2` bulk weight rewrites!

### 2.3 Part A T1-T4 Failure Boundaries (Where the Product Rule Breaks)

| Boundary | Tier | Exact Witness (`verify_generalization_boundaries.py`) | Operational Consequence |
| :--- | :---: | :--- | :--- |
| Collinear / zero-noise sensors (`R = 0`) | **T1/T4** | `A4_T4a`: `a_2 = 2 a_1`, `R = 0` -> `det(S_OO) = 0`, inverse undefined. | Requires `R > 0` ridge floor (already enforced in `ChainRule.lean:33` `0 < s`). |
| Non-quadratic / multimodal posterior | **T4** | `A4_T4b`: `U(theta) = (theta^2 - 1)^2` -> `U''(0) = -4`, `U''(1) = 8`, `U''(2) = 44`. | Curvature depends on realized reading `y`, breaking data-independent Schur downdates. |
| Volume (`det`) vs `L_inf` minimax error | **T4** | `A4_T4c`: `diag(1/100, 1)` beats `diag(1/4, 1/4)` in `det` (`1/100 < 1/16`) yet loses `4x` in `lambda_max` (`1 > 1/4`). | Use `det` for bits/volume (`SEIG`), `lambda_max` / Direction-5 minimax (`SEIG-5`) for worst-case safety. |

---

## 3. Part B Peel: `S5Chirality` Over Arbitrary Fields (`Obstruction.lean`)

### 3.1 Deepest Bedrock: Why Orthogonality Is Irrelevant & Why `char K not in {2, 5}` Is the True Threshold
Inspecting `S5Chirality/Obstruction.lean:77-92` reveals that `s5_dim_four_dichotomy` NEVER uses inner products, norms, or even full `S_5` character tables! Its sole engine is `frobenius_det` on the **20-element Frobenius subgroup `F_20 = C_5 rtimes C_4 = <c_5, f_4>`** (`c_5^5 = 1`, `f_4^4 = 1`, `f_4 c_5 = c_5^2 f_4`):
1. Whenever **`char K != 5`**, `x^5 - 1` is separable, so `C = phi(c_5) != I` has a nontrivial 5th-root eigenvalue `zeta != 1` over `K_bar`.
2. Conjugation `F C F^{-1} = C^2` permutes the 4 primitive eigenspaces `E_zeta -> E_{zeta^2} -> E_{zeta^4} -> E_{zeta^3} -> E_zeta` cyclically, exhausting all `4` dimensions (`dim E_{zeta^k} = 1`, `E_1 = 0`).
3. On that eigenbasis, `F` is a monomial 4-cycle with `F^4 = I`, forcing **`det(F) = (-1)^3 * 1 = -1`** unconditionally, completely independent of any metric or orthogonality!
4. Since `det(phi(g)) = sgn(g)` on all `S_5` (`det_of_parity`, `Obstruction.lean:51-71`), `det = +1` creates a contradiction **if and only if `-1 != +1`, i.e., `char K != 2`**! Thus `math0#323`'s `[IsCharP K 0]` hypothesis can be sharpened all the way to **`char K not in {2, 5}` (`2 * 5` invertible in `K`)**!

### 3.2 Complete Exact T4 Relaxation Map (`verify_generalization_boundaries.py` `B1-B6` & `FAULT3-7`)

| Hypothesis Relaxed | Result | Exact Verified Witness (`120/120` or `60/60` Exhaustive) | Deep Reason |
| :--- | :---: | :--- | :--- |
| Drop `det = 1` (`SL_4 -> GL_4(Q)`) | **BREAKS** | `B1`: `V_4` (`e_i - e_4`) gives `120/120` faithful `S_5 -> GL_4(Q)` preserving `G = I_4 + J_4`, `det(g) = sgn(g)`. | `V_4` exists over `Z`; only the sign `det(tau) = -1` blocks `SL_4`. |
| Bump dim `4 -> 5` (`SL_5 / SO(5, Q)`) | **BREAKS** | `B2`: `V_4 (+) sgn` in `SL_5(Q)` AND `sgn(g) P(g)` in `SO(5, Q)` (`120/120`, all `det = +1`, exact `M^T M = I_5`). | Extra 1D `sgn` slot multiplies `det(tau)` by `-1 -> +1`. |
| Drop `S_5 -> A_5` (`SL_4(Q)` vs `SO(4, Q)`) | **SPLITS** | `B3`: `60/60` faithful `A_5 -> SL_4(Q)` preserving `G = I_4 + J_4`, yet `det(G) = 5` is non-square (`2^2 < 5 < 3^2`) -> `det(P^T G P) = 5 det(P)^2 != c^4` blocks `SO(4, Q)`! | `A_5` needs `det = +1` (rational in `SL_4(Q)`), but `Q`-orthonormalizing `G = I_4 + J_4` minimally requires `sqrt(5)` (`GoldenField.lean`). |
| Drop `char 0 -> GF(2)` | **BREAKS** | `B4`: `V_4 mod 2` gives `120/120` faithful `S_5 -> SL_4(GF(2))` (all `det = 1 mod 2`). | `-1 == +1 (mod 2)` collapses the orientation sign flip. |
| Drop `char 0 -> GF(5)` | **BREAKS** | `B5`: `V_3 (+) sgn` gives `120/120` faithful `S_5 -> SL_4(GF(5))`! (`C_5` unipotent `(C-I)^3 = 0 != (C-I)^2`; `det(V_3(tau)) = 4 = -1 mod 5`, `FAULT5`). | **Same prime `5 = det(I_4 + J_4)`!** Radical `w = (1,1,1,1)` enters `V_4` (`FAULT4`), dropping dim `4 -> 3` so `V_3 (+) sgn` cancels `det = (-1)(-1) = +1`! |
| Drop `char 0 -> GF(3)` | **SURVIVES!** | `B6`: `Phi_5(x)` irreducible/separable over `GF(3)`, `det(I_4 + J_4) = 2 != 0`, `|F_20| = 20` coprime to `3` -> `det(F) = 2 = -1 != 1 (mod 3)`. | `3 not in {2, 5}`: `F_20` stays semisimple and `-1 != +1`, so NO faithful `S_5 -> SL_4(GF(3))` exists! |

---

## 4. Portfolio Unlocks & Immediate Next Actions
1. **`Foundation-0/exact-obstructions` (upgrade of `math0#323`):** Sharpen `Obstruction.lean:77` from `[IsCharP K 0]` to `(2 : K) != 0` and `(5 : K) != 0` (proving `S_5 -/> SL_4(K)` over EVERY field of `char != 2, 5`, including `GF(3)`!), and pair with the `GF(2)` / `GF(5)` breaking witnesses + `det(I_4 + J_4) = 5` minimal `sqrt(5)` theorem!
2. **`LPI-322` Passive-Bulk / Active-MCP Architecture + `continuum#70` (`HWI-471.1`) + `siliquant`:** Use the exact Woodbury-DtN isomorphism (`A2/A3`) as the mathematical spec for freezing a quantized/analog bulk `A` (`siliquant` / `HWI-472.1`) while running active rank-`r <= 64` context updates (`> 2,727x` FLOP cut at `N = 4096`, crossover `r* = 0.3955 N` passive / `0.1449 N` digital), guarding against `T4a` collinearity via ridge `R > 0` and `T4c` worst-case spikes via Direction-5 minimax (`SEIG-5`).
3. **`Moissanite-Labs/kernels#41` (`S_5` packed scan, `19.6x` at `L=65536`) & `weft`:** Confirms why discrete packed `S_5` permutation tables (or `SO(5, Q)` signed permutations, `B2`, zero `sqrt(5)` overhead!) avoid BOTH the `SL_4` chirality wall AND the `det(I_4+J_4)=5` irrationality penalty, while `weft` fast-weight layers must keep `R > 0` (`T4a`) and nonlinear `phi(k)` (`Quad-Ridge`) for non-quadratic/XOR tasks (`T4b`).
4. **`aletheia` (`Schur-EIG` router):** When Opus 5.6's `schur_eig_router.py` ranks multi-step experiments, `A1` guarantees batch/order invariance on quadratic posteriors while `A4_T4b/c` defines the exact guard rail for switching from `det`-volume scoring to worst-case minimax (`SEIG-5`) on multimodal/safety-critical gates.
