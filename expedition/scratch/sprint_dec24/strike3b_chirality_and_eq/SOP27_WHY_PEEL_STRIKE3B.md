# SOP-25/27 Why-Peel & Exact-Q SOS-2SAT Bridge: Strike 3b (Chirality Obstruction & Monotone Equilibrium)

**Audited primary artifacts (read-only):** `strike3b_chirality_and_eq/{scan.py,hard.py,METHODS.md,SUMMARY_STRIKE3B_CHIRALITY.md,scan.json,chart.json,full.json,hard.json,precision.json}`, `strike3_orthogonal_primitives/equilibrium.py`, and `strike5_psd_corr_completion/PSD_CORR_COMPLETION_EXPLORATION.md`.
**New exact-`Q` oracle:** `strike3b_chirality_and_eq/verify_sos_2sat_bridge.py` (`432 L`, `sha256=afa7864d4f590243...`, `0` floats, `0` bare `assert`s, **`103/103` PASS**, **`6/6` planted faults caught**, 3-mode R4 bit-identical stdout `2c6bf2b88d9b1a57660e946a2838d4f1305412e2fded95b06642f9187f2b5d04`).

---

## 1. T1-T4 False-Bedrock Classification Summary

| Phenomenon | Layer | Exact Mechanism (`file:line`) & Measured Evidence | Fix / Bedrock Verdict |
| :--- | :---: | :--- | :--- |
| **Wall 1: `S_5 not subset SO(4)`** | **T4 (Bedrock)** | Exact rep-theoretic obstruction (`verify_chirality_obstruction.py`, `METHODS.md:5-9`): both faithful 4D irreps of `S_5` satisfy `det(tau) = -1`; oracle init caps at `44/2048` (`scan.json`) vs `2048/2048` on all 5 unobstructed arms. | Proven algebraic wall; cannot be bypassed in blockwise `SO(4)` (`Foundation-0/exact-obstructions` `Chirality/`). |
| **Wall 2a: Single Cayley `-I` singularity & `sigma=0.50` collapse** | **T1 + T2** | `scan.py:67-68,173-174`: single Cayley `C(A)=(I+A)^{-1}(I-A)` excludes eigenvalue `-1` (`15/60` involutions in `A_5`), capping `scan.json` `A_5 SO(4)` at `681/2048` L16 (`71/2048` L64). Squared Cayley `C(A)^2` (`chart.json`) covers `SO(d)` surjectively; at `sigma=0.12` `grad0=0.140-0.148` (`1.7x` `sigma=0.50` `0.077-0.092`), unlocking `A_5 SO(4)` seed 43 `2048/2048` L16 / `2043/2048` L64 (`law_rms=0.195`). | Use surjective chart (`C(A)^2` or `matrix_exp`), `sigma ~ 0.12`, and `>1600` steps (`chart.json` `A_5 O4/SO5` seed 29 hit `1765/1608` L16 mid-grok at step 1600!). |
| **Wall 2b: `SO(5)` lag vs `SO(4)` & `O(4)` STE parity trap** | **T2** | `scan.py:138,172,181`: `SO(5)` adds `4` extra Lie-algebra DOFs (`dim so(5)=10` vs `6`, rotating the 4D irrep into the 5th coord) AND masks `9/25` (`36%`) of the state via `r[..., :4, :4]` (`full.json` unmasking lifted `A_5 SO5` curriculum from `2004/305/469` -> `647/1169/2001`, L64 `40 -> 790`!). `O(4)` hard-sign STE (`scan.py:175-178`) traps `51/61/59` of `120` `S_5` signs at 50% chance. | Unmask full `5 x 5` readout (`full=True`) + continuous `SO(5)` embedding (drop discrete `O(4)` STE). |
| **Wall 2c: Cold `S_5` (`0/18`) vs `A_5` (`3/9` breakout)** | **T4 (Opt)** | `chart.json` `near` (`oracle + 0.25*z`) converges `3/3` to `2048/2048` by step 400 on ALL 5 unobstructed cells (`grad0~0.11`). Cold `S_5` has `4x` more pairs (`14,400` vs `3,600`) and a `Z_2` parity split (`law_rms0=2.73 -> 3.06`), leaving narrow non-convex conjugacy basins under word-only CE loss without explicit Cayley-table (`R(g)R(h)=R(gh)`) or length-2 pairwise supervision. | Real non-convex basin wall (`T4` opt): requires auxiliary pairwise associativity loss or generator-based parameterization. |
| **Eq FP32 `N=64` path strictness failure** | **T1 (Numeric)** | `hard.py:42,93`, `equilibrium.py:55-60,98`: `(I + alpha c_0 L)^{-1}` Green's function decays as `rho^d` (`alpha=0.05, c_0=1.463 -> rho=0.0643`). At `d=63`: `K=8,16,32` give `z_64[63]=1.81e-68, 2.73e-62, 7.14e-54 < 1.40e-45` (IEEE-754 FP32 min subnormal!), flushing `20/15/7` tail nodes to exact `0.0` (`hard.py:42` `logits > 0` maps `0 -> -1`, `corr=0/0/6`). At `K=64`, `z=1.93e-43 > 1.40e-45` (`0` zeros -> `512/512`). FP64 (`5e-324` floor) gets `512/512` at ALL `K`. | Per-step `L_inf` rescaling of `z` (exact for bias-free odd decoder `equilibrium.py:93`) OR FP64 `O(nd)` accumulator for `z` in `proximal()`. |
| **Eq repeated LU factorization** | **T3 (Compute)** | `equilibrium.py:46,51` calls `solve_ex(A,b)` in `forward` then re-factorizes `A.mT` from scratch in `backward` (`2` LUs = `(4/3)n^3 + 4n^2d` FLOPs); `equilibrium.py:57` calls dense `inv_ex` (`2n^3` FLOPs = `3x` LU!). | Cache `lu_factor_ex(A)` once + `lu_solve(..., adjoint=True)`: FLOP speedup `(n+3d)/(n/2+3d) -> 2.0x` (measured CPU `0.99x` at `n=12`, `1.27x` at `n=128`, `1.47x` at `n=2048`). |

---

## 2. Deep Peel Details: Wall 2 (`scan.py`) & Monotone Equilibrium (`hard.py` / `equilibrium.py`)

### 2.1 Wall 2 Quantitative Trace (`scan.py:130-220`)
- **Parameterization & LR Coupling (`scan.py:155-165`):** `Adam(lr=0.03)` runs on `[codes, W]`, then shrinks `codes` updates by `rate=0.01/0.03` (`scan`) or `0.003/0.03` (`chart`) while leaving readout `W` at `lr=0.03` (`10x` faster than `codes` in `chart`!). Because `R = C(A)^2 ~ I - 4A` has Jacobian `4` near `A=0` (`sigma=0.12`), initial gradients are `1.7x` stronger than at `sigma=0.50` (`0.140-0.148` vs `0.077-0.092`), where `||A||_F ~ 1.73` saturates `(I+A)^{-1}` and wraps `4 atan(||A||)` past `pi`, driving `law_rms0` to `2.75` and yielding `0/18` breakouts.
- **Mid-Grok Truncation & `SO(5)` Subspace Mixing (`chart.json` & `full.json`):** At step `400`, ALL cold `sd12` arms are still at chance (`22-41/2048`). Between steps `400` and `1600`, `A_5` breaks out on `1/3` seeds across ALL THREE groups (`SO4` seed 43: `2048/2048` L16, `2043/2048` L64; `O4` seed 29: `1765/2048` L16, `782/2048` L64, `law_rms=1.476`; `SO5` seed 29: `1608/2048` L16, `308/2048` L64, `law_rms=1.013`). `SO(5)` lags `SO(4)` solely by its `4` extra `so(5) \ so(4)` gauge angles (`scan.py:172`) plus the `4 x 4` readout crop (`scan.py:181`), confirmed when `full.json` unmasks all 25 coordinates and raises `A_5 SO(5)` curriculum L16 across all 3 seeds (`647 / 1169 / 2001`).

### 2.2 Equilibrium FP32 Subnormal Threshold & LU Caching (`hard.py:39-107`, `equilibrium.py:44-60`)
- **Subnormal Cliff (`hard.json` vs `precision.json`):** On `N=64` path at `alpha=0.05`, `hard.json` logs `zeros = [10240, 7680, 3584, 0]` (`20 / 15 / 7 / 0` tail nodes per path across `512` batches) matching our exact Green's-function calculation (`z_64[63] = 1.81e-68 -> 2.73e-62 -> 7.14e-54 -> 1.93e-43` crossing `2^{-149} = 1.40e-45` ONLY between `K=32` and `K=64`!). On `N=64` cycle (`alpha=0.05`), max distance halves (`d=32`), keeping `z > 1e-38 >> 1.40e-45` (`512/512` at all `K`).
- **Cached LU Speedup (`equilibrium.py:44-50`, CPU benchmark `d=64`, `max_err <= 3.34e-6`):** Replacing two `solve_ex` calls with one `lu_factor_ex(A)` + two `lu_solve(..., adjoint=False/True)` yields exact FLOP ratio `((4/3)n^3 + 4n^2d) / ((2/3)n^3 + 4n^2d) = (n+3d)/(n/2+3d)` (`n=12 B=128`: `0.59->0.60 ms` [`0.99x`, theo `1.03x`]; `n=64 B=512`: `18.47->17.35 ms` [`1.06x`, theo `1.14x`]; `n=128 B=512`: `47.83->37.72 ms` [`1.27x`, theo `1.25x`]; `n=2048 B=1`: `26.92->18.33 ms` [`1.47x`, theo `1.84x`]). Also replacing `inv_ex` (`2n^3`) in `proximal()` (`equilibrium.py:57`) with `lu_factor_ex` (`(2/3)n^3`) cuts factorization FLOPs `3x`.

---

## 3. Exact-`Q` Verification: Direction 5 SOS Duals -> Signed 2-SAT Frustration Bounds (`N1`)

### 3.1 Exact Theorems (Verified Over `fractions.Fraction` in `verify_sos_2sat_bridge.py`)
For signed graph `G=(V,E,s)` (`s_e in {+1,-1}`), `H_ij = s_e` on `E` (`0` off `E`), `M = I + H`, and ANY `Z >= 0` with `Z_ij = 0` off `E` and `<Z, I + H> < 0`:
1. **Algebraic Identity & Dual Bounds:** For every `x in {+1,-1}^n` with `k(x)` frustrated edges (`x_i x_j = -s_ij`),
   `0 <= <Z, x x^T> = <Z, I + H> + 2 * sum_{i<j in E} Z_ij (x_i x_j - s_ij)` and `||P_E(xx^T - I - H)||_F^2 = 8 k(x)`, yielding:
   $$k^*(G) \;\ge\; \frac{(-\langle Z, I + H \rangle)^2}{8 \, \|Z_{\mathrm{off}}\|_F^2} \quad (L_2\text{ CS bound}), \qquad k^*(G) \;\ge\; \frac{-\langle Z, I + H \rangle}{4 \, \max_{e \in E} |Z_e|} \quad (L_\infty\text{ refinement}).$$
   Matching `hard.py:58,69-73`, encoding each signed edge `x_i x_j = s` as two 2-CNF clauses satisfies `sum ((a x_i + c x_j - 1)^2 - 1)/8 == k(x)` identically on all `2^n` assignments!
2. **Sharpness of Constant `8` (`N1` Theorem, Refuting Naive Tightening Below `8`!):**
   - **Finite Strictness (`< 8`):** Equality `(-<Z, I+H>)^2 = 8 ||Z_off||_F^2 k^*` is IMPOSSIBLE on any finite graph: in the `x^* = 1` gauge (`E_+` sign `+1`, `E_-` sign `-1`), equality forces `Z 1 = 0` AND `Z_{E_+} = 0`, implying `sum_{E_-} Z_e = -(1/2) tr(Z) <= 0`, contradicting `-<Z, I+H> = 4 sum_{E_-} Z_e - 1^T Z 1 > 0`!
   - **Asymptotic Sharpness (`sup = 8`, ZERO tightening possible!):** On the **Book-of-`T`-Triangles family `B_T`** (`n = T + 2` vertices, spine `(0,1)` sign `-1`, `T` pages `(0, w_t), (1, w_t)` sign `+1`, `k^*(B_T) = 1`) with rank-`T` pure-`Q` SOS `Z_T = sum_{t=1}^T (e_0 + e_1 - 2 e_{w_t})(...)^T >= 0` (`supp(Z_T) subset E`):
     `<Z_T, I + H> = -4 T`, `||Z_{T,off}||_F^2 = 2 T (T + 8)`, so **`(-<Z_T, I+H>)^2 / (||Z_{T,off}||_F^2 * k^*) = 8 T / (T + 8) -> 8`** (`B_8 = 4`, `B_{10} = 40/9`, `B_{16} = 16/3`, `B_{64} = 64/9 > 7`, `B_{1000} = 500/63 > 7.93`, refuting ALL `C < 8`! Dense all-negative `K_{2m}` with `Z = J` reaches `4(2m-2)/(2m-1) -> 4`).
   - **Exact `L_infty` Tightness:** The `L_infty` refinement attains **EXACT equality** `k^* = RHS` on `D5_K33M` (`3 = 3`), `K_6` (`6 = 6`), `K_8` (`12 = 12`), and EVERY `B_T` (`T >= 2`, `1 = 1`)!

### 3.2 Exact-`Q` Verification Receipt (`verify_sos_2sat_bridge.py`, `103/103` PASS, `6/6` Faults Caught)

| Instance Family | `n` | Exact `<Z, I+H>` | Exact `k^*` | Exact `L_2` Bound (`ratio`) | Exact `L_inf` Bound | `hard.py:58` Clause Match |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| `D5_C4_PCC1` (`q=3/4`, unchanged) | `4` | `-7/4` | `1` | `49/576` (`49/72`) | `7/12` | `16/16` exact |
| `D5_C5_PCC2` (`r=5/6`, unchanged) | `5` | `-445/81` | `1` | `7921/175392` (`7921/21924`) | `89/192` | `32/32` exact |
| `D5_K33M` (`t=3/5` / `t=4/7`, unchanged) | `6` | `-12` / `-12` | `3` | `6075/5404` / `21168/18817` (`3.00`) | **`3` (EXACT!)** | `64/64` exact |
| `UNSAT1..4` (`C_3, K_4^-, 2C_3, hard.py` cycle) | `3..6` | `-3, -3, -6, -445/81` | `1, 1, 2, 1` | `3/16, 3/16, 3/8, 7921/175392` | `3/4, 3/4, 3/2, 89/192` | `100%` exact `(u+v-1)^2` |
| `SHARP_K6 / K8` (all `-1`, `Z=J`) | `6, 8` | `-24, -48` | `6, 12` | `12/5` (`16/5`), `36/7` (`24/7`) | **`6, 12` (EXACT!)** | Refutes `C=3` |
| `SHARP_BOOK` `B_8 / B_{10} / B_{16} / B_{64}` | `10..66` | `-32..-256` | `1` | `1/2, 5/9, 2/3, 8/9` (`4, 40/9, 16/3, 64/9`) | **`1` (EXACT!)** | Refutes `C=3, 4, 7` (`sup=8`) |

- **6/6 Planted Faults Caught:** (1) Indefinite `Z` on `C_4` violates `L_2` (`49/32 > 1`); (2) Balanced `C_4` (`k^*=0`) yields `<Z, I+H> = 5/4 >= 0` for valid `Z` vs fake `RHS > 0` for indefinite `Z`; (3) Smaller constants `C = 3, 4, 7` refuted by `B_8, B_{10}, B_{64}`; (4) Chord-leaking `Z = 1 1^T` breaks exact identity; (5) Corrupted clause sign breaks `hard.py:58` parity; (6) Asymmetric `Z` rejected by `is_psd_exact`.
