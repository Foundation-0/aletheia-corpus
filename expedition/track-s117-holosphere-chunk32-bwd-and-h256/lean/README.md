# HoloSphere Convergence Theorems (`#41–#45`) — Pure-`Init` Lean 4.36.0 (`41 -> 46/46`)

Staged pure-`Init` `Lean 4.36.0` proofs for `Moissanite-Labs/holosphere` (`PR #2` candidate / `Track S117`), taking the machine-checked HoloSphere theorem library from `41` (`36` core + `5` `CellOp` `#37–#40b`) to **`46/46` public theorems** (`0` external imports, `0` Mathlib, `0` `Classical.choice`, `0` `Lean.ofReduceBool` / `native_decide`, `0` `sorryAx`, `0` warnings).

## Theorem Catalog (`HoloSphereConvergenceTheorems.lean`)

| # | Lean 4 Theorem | Axioms | Exact Algebraic Statement & Hardware Consequence |
|---|---|---|---|
| 41 | `p41_woodbury_zero_inv_chunked_adjoint` | `[propext, Quot.sound]` | Proves over exact ring algebra (including `γ = 0`, zero division by `γ`!) that for `S_{t+1} = γ S_t + η e_t x̃_tᵀ`, `(S_tᵀ v)_c = γ^t (S_0ᵀ v)_c + ∑_{k=0}^{t-1} γ^{t-1-k} η ⟨e_k, v⟩ x̃_{k,c}` holds identically for all `t ∈ ℕ` and dimensions `n`. |
| 42 | `p42_relational_macro_holonomy_left_gauge_invariance` | `[propext, Quot.sound]` | Proves over `QuatZ` that `(U_1 G) conj(U_0 G) = normSq(G) (U_1 conj(U_0))`; when `normSq(G) = 1`, `ΔU' = ΔU` is identically invariant; when `normSq(U_0) = 1`, `ΔU · U_0 = U_1` and `ΔU · (U_0 H) = U_1 H`; whereas raw storage fails (`U_1 G ≠ U_1`) for every unit `U_1` and `G ≠ 1`. |
| 43 | `p43_a16_hamming16_11_4_inline_secded` | `[propext, Quot.sound]` | Proves over `BitVec 16` / `Fin 16` for EVERY valid codeword `c` (`2,048` codewords): every 1-bit flip `c ⊕ e_j` (`j ∈ 0..15`) gives `s ≠ 0`, `p = 1`, `((s >>> 1) &&& 0xF) = j`, and exact inline recovery `(c ⊕ e_j) ⊕ e_{lane} = c` (`100%` SEC); every 2-bit flip `c ⊕ e_j ⊕ e_k` (`j < k`, all `120` pairs) gives `s ≠ 0` and `p = 0` (`100%` DED). |
| 44 | `p44_dyadic_23bit_gumbel_strict_unit_interval` | `[propext, Quot.sound]` | Proves for every `u ∈ [0, 2^32 - 1]` (and `u32 : UInt32`) with `m = ⌊u / 2^9⌋ ≤ 2^23 - 1` that `1 ≤ 2m + 1 ≤ 2^24 - 1` (`(2m+1)/2^24 ∈ [2^-24, 1 - 2^-24]` exact in `binary32`), and proves the sharp naive `32`-bit threshold `u = 2^32 - 128` (`0xFFFFFF80`) has gap `255 < 2^8` (`< 2^-25`, rounding to `1.0f` exact) vs `0xFFFFFF7F` (`257 > 2^8`). |
| 45 | `p45_su2_nonabelian_3line_adjoint_identity` | `[propext, Quot.sound]` | Proves `⟨a, b⟩ = Re(a b̄)`, exact directional inner-product adjointness of the 3-line `SU(2)` backward (`gU_cur = gU_next + x_t conj(gxt)`, `gq_t = gU_cur conj(U_{t-1})`, `gU_prev = conj(q_t) gU_cur`, `gx_in = U_t gxt`) AND its forward-rotation dual, plus refutation of `OBS-ORDA-18` order reversal `conj(i)(conj(j)·1) ≠ conj(ij)·1`. |

## Reproducible CPU-Only Verification

```bash
python3 -I -B lean/verify_s117_lean_r5.py --verify-lean
python3 -I -B lean/verify_s117_lean_r5.py -v
python3 -I -O -B lean/verify_s117_lean_r5.py -v
python3 -I -B -W error lean/verify_s117_lean_r5.py -v
```
