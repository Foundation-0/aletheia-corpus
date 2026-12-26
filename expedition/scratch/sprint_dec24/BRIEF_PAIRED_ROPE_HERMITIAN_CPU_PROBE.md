# CPU-Only Exact-Q + Factorial Verification: Paired-RoPE Hermitian Lift (U(1)-Invariant Bilinear Binding)

## Context & Goal
`scratch/sprint_dec24/strike_quad_ridge_xor/SOP27_WHY_PEEL_QUAD_RIDGE.md` proved that ~100% of the live `100% -> 14.44%` collapse of `Quad-Ridge` XOR came from applying RoPE (`SO(2)^{d/2}`) BEFORE the non-equivariant real lift `z * roll(z, 1)`, creating intermodulation frequencies `theta_i +/- theta_j` and absolute-position `(t + s)` beating.

Test the exact mathematical unlock that preserves **BOTH** RoPE relative position (for linear attention on the SAME `q, k` vectors) **AND** exact zero-frequency position invariance for quadratic associative memory:

**Paired-RoPE Hermitian Lift (`U(1) = SO(2)` Gauge-Invariant Bilinear Features):**
Partition `d` dimensions into `d/4` four-dimensional blocks `(u_r, v_r)` where `u_r, v_r in R^2` share the SAME RoPE frequency `theta_{2r} = theta_{2r+1} = omega_r` (so RoPE acts as `R(omega_r t)` simultaneously on `u_r` and `v_r`). Define the real quadratic features per block:
- Symmetric (`O(2)`-invariant): `s_r = u_r . v_r = u_{r,0} v_{r,0} + u_{r,1} v_{r,1}`
- Antisymmetric (`SO(2)`-invariant, `O(2)`-pseudoscalar): `a_r = u_r x v_r = u_{r,0} v_{r,1} - u_{r,1} v_{r,0}`
(Note: for `d=64`, there are `16` 4D blocks -> `32` Hermitian invariants `(s_r, a_r)`. Also test `4`-way cyclic or multi-pairing within frequency bands, e.g. `4` pairs sharing `omega_g` giving `C(4,2) = 6` pairs x 2 = `12` features per 8D band -> `64+` Hermitian invariants matching `d=64` without expanding input width!)

## Hard Constraints
- **ZERO GPU**, **pure stdlib Python only** (NO torch, NO numpy).
- Work strictly inside `scratch/sprint_dec24/paired_rope_hermitian_probe/`. Do NOT edit any files in `strike_quad_ridge_xor/` or any repo.
- Run every script across all 3 R4 modes: `CUDA_VISIBLE_DEVICES="" python3 -I -B`, `-I -O -B`, `-I -B -W error` (0 bare `assert`s; explicit `if ...: raise AssertionError(...)`).

## Deliverables inside `scratch/sprint_dec24/paired_rope_hermitian_probe/`
1. **`verify_paired_rope_hermitian.py`**:
   - **Part 1 — Exact `fractions.Fraction` algebraic proofs (`>=40` checks):**
     - Using rational unit-circle points `R(tau) = [[(1-tau^2)/(1+tau^2), -2*tau/(1+tau^2)], [2*tau/(1+tau^2), (1-tau^2)/(1+tau^2)]]`, verify exact `== 0` invariance of `s_r = u.v` and `a_r = u x v` under arbitrary `R(tau)` when `u, v` share `tau`, AND exact non-invariance (`!= 0`) when `tau_u != tau_v` OR when using naive `u_0 * v_0`.
     - Verify `O(2)` vs `SO(2)` chirality: under improper orthogonal reflection `J = diag(1, -1)` (`det = -1`), `s_r` is strictly invariant (`+1`) while `a_r` strictly flips sign (`-1`), yet `<phi(Jx), phi(Jy)>` is strictly `O(2)`-invariant!
     - Verify Additive-Key XOR Wall break: exact nonzero `2x2` mixed second difference `Delta_{A,B;a,b}(phi(r+c)) != 0` for `s_r`, `a_r`, and `(s_r, a_r)`, vs `== 0` for any linear map.
   - **Part 2 — Exact double-precision CPU factorial replica of `strike_quad_ridge_xor/strike.py`** (16 episodes, seed 17, `d=64`, original `GAMMA = (0.25, 0.70, 0.96)`, `t_write = 0..m-1`, `t_query = 2049..4095`, PLUS extreme distance `t_query = 1_000_000..1_000_000+m-1`!):
     Compare on `2x2`, `4x4`, and `8x8` XOR binding:
     - `linear_rope`
     - `naive_roll_rope` (reproduces collapse)
     - `naive_roll_nope` (`100%`)
     - `hermitian_pair4_rope` (`d/4=16` blocks -> `32` features `(s_r, a_r)` with **RoPE ON**)
     - `hermitian_group8_rope` (`8` blocks of `8D` = `4` complex pairs sharing `omega_g`, `C(4,2)=6` cross-pairs -> `96` features or `64` selected features with **RoPE ON**)
     - `hermitian_sym_only_rope` (`s_r` only, `O(2)`-invariant) vs `hermitian_anti_only_rope` (`a_r` only, `SO(2)`-pseudoscalar — test whether `a_r` alone breaks XOR or hits an algebraic obstruction!)
     - Measure exact max feature drift `max |phi(R(t)x) - phi(x)|` at `t = 4095` and `t = 1_000_000`.
   - **Part 3 — Valid Counterfactual Decoys (from `SOP27_WHY_PEEL_QUAD_RIDGE.md`):**
     - `shuffle` (expected `1/n`), `deranged` (expected `0%`), `cross_episode` (expected `1/256`),
     - **Marginal-matched non-XOR Latin square** at `n=4` (cyclic `Z_4` vs Klein `Z_2 x Z_2` — exact same row/col/value marginals, different `2x2` parity structure!) and `n=8` (`Z_8` vs `Z_2^3`!), evaluating a model trained/written on one square and queried on the other (and testing whether a write-table on `Z_4` / `Z_8` vs `Z_2^2` / `Z_2^3` is cleanly separated with 0 leakage!),
     - **`2x2` intercalate swap** (4 corrupted cells -> verify exact `1 - 4/m` ceiling!).
   - **Part 4 — Planted Fault Injection (`>=6` distinct faults, all MUST fail / trigger detection):**
     1. Untied frequencies (`theta_{2r} != theta_{2r+1}`) -> invariance check MUST fail and live accuracy collapses.
     2. Drop cross-terms / linear-only ablation -> `8x8` XOR MUST collapse to `~1/n`.
     3. Sign-corrupted `a_r` on query only (wrong chirality) -> `a_r`-channel accuracy MUST drop.
     4. Non-orthogonal RoPE scaling (`1.01 * R`) -> exact-Q invariance MUST fail.
     5. Wrong-episode key basis swap -> accuracy MUST collapse to `~1/256`.
     6. Corrupted intercalate count (2 swaps = 8 cells) -> ceiling check MUST detect deviation from `1 - 4/m`.
2. **`SUMMARY_PAIRED_ROPE_HERMITIAN.md`** (strictly `<=35` lines):
   - Exact verdict (`PASS` / `PARTIAL` / `FAIL`), exact numbers table (`2x2`, `4x4`, `8x8` at `t=4095` & `t=1e6`, max drift), `s_r` vs `a_r` comparison (report honestly if `a_r` alone hits an obstruction!), Latin-square & intercalate counterfactual numbers, exact-Q + planted-fault counts, and 3-mode R4 SHA-256 verification.
