# Audit & Stage Receipt — `TuringZipAlgebraCore` (Phase-2 Closure Bundle)

## 1. Bundle Inventory

| File | Lines | SHA-256 | Role |
|---|---:|---|---|
| `TuringZipAlgebraCore.lean` | 3,733 | `07c3c352a5c3c1f6ced1498c606b26bd081caeec583e5b898cec36157b3525cd` | Standalone pure-`Init` Lean `4.37.1` formalization (`267` public theorems + `3` private helpers; `0` imports, `0` Mathlib, `0` `sorry`/`admit`/`native_decide`/`bv_decide`, `0` custom axioms) |
| `check_axioms.lean` | 270 | `f82cd56395e59efe36e612e5308b1ca11efd180dbe2abfbda56a7b458471c66f` | Prints `#print axioms` for all `267` public theorems (`50` zero-axiom `[]`, `217` standard `[propext, Classical.choice, Quot.sound]`, `0` non-standard) |
| `verify_turing_zip_algebra.py` | 745 | `d4d259fddbf7b5b2fe649d214ed101f16215615cbd2152bf56e4325184252f71` | Zero-shared-code exact stdlib verifier (`int`/`Fraction`/`zlib`/`gzip`, `0` bare asserts, 3-mode parity) |

## 2. Formalized Pillars (`TuringZipAlgebraCore.lean`)

1. **Section 0 — Constructive Finite Pigeonhole & Iteration Infrastructure:**
   - `fin_pigeonhole`, `fin_inj_le`, `fin_inj_surj`, `iterate_add`, `iterate_inj`, `natStrongInd`.
2. **Part I — $\mathbb{F}_2[X]/(P(X))$ (ISO 3309 / IEEE 802.3 CRC-32), Universal Cubic Non-Residue `Z`-CRC Theorem, Field Completeness & Sherman-Morrison Reduction:**
   - `crcPoly_hex_normal` (`0x104C11DB7`), `crcLow32_hex_reflected` (`0xEDB88320`), depth-5 binary-tree reducer `B32` + exact congruence `modP_iff_remP`.
   - `frobenius_32` (`p^(2^32) ≡ p (mod P)` for every `p : F2Poly`), `modP_X_pow_order` (`X^(2^32 - 1) ≡ 1`), `crc_X_primitive_order` (`X^k ≢ 1` for all `1 ≤ k < 2^32 - 1` via all 5 Fermat prime factors `3, 5, 17, 257, 65537`).
   - `remP_X64_cubic_val` (`(X^64)^((2^32-1)/3) = 0x4ad76ce3 ≠ 1`), `X64_mul_cube_ne_one` (`X^64 * w^3 ≢ 1` for all `w`), `crc_Z_not_one_universal` (`g_Z(L) ≢ 1` for every `L : Nat`).
   - `crc_field_exists_inv` (every nonzero element of $\mathbb{F}_2[X]/(P)$ is a power of `X` and invertible) and `crc_Z_unique_solution` (unconditional existence & uniqueness of `Z`'s `own_crc` fixed point for every `L : Nat` and `b : F2Poly`).
   - Universal `CommRing` Sherman-Morrison theorems (`smApply_smSolve`, `smSolve_smApply`, `smApply_kernel_of_delta_zero`, `smApply_kernel_nontrivial`) for `M = diag(a_i) + 1 * v^T`.
3. **Part II — Universal Affine-Mod-5 Bit-Atom Ceiling Theorem:**
   - `bitsVal_xor_sub`, `xor_addition_curvature`, `odd_mod_atom_dvd`, `affine_dim_le_half_odd` (`2 * d ≤ e` for every odd modulus `m ≥ 3`).
   - `mod5_pair_same_parity`, `affine_dim_le_mod5_sharp` (`d ≤ e / 2 - 1_{e ≡ 2 (mod 4)}` for ALL `e ≥ 1`).
   - Universal achievability construction `mod5_witness_linIndep` & `mod5_witness_invariant` for ALL `e : Nat`, explicit table `dMaxMod5_e1_to_8` (`[0, 0, 1, 2, 2, 2, 3, 4]`), and carryless linear CRC-32 floors `carryless_crc32_extra_bits_ge_64` (`≥ 64` extra bits) and `carryless_crc32_fixed_huffman_bits_ge_136` (`≥ 6` tokens, `≥ 136` fixed-Huffman token bits).
4. **Part III — Bicyclic Monoid $\langle C, E \mid E C = 1 \rangle$ (§11) & Injective-Orbit Pure-Cycle Theorem (`K = 0` Face):**
   - `bMul_assoc`, `bMul_E_C`, `bMul_C_E_ne_one` (erasure defect), `bicyclic_normal_form`, `bicyclic_pow_idempotent`, `bicyclic_pow_net_compress`, `bicyclic_pow_net_decompress`, `bicyclic_section11_collapse`.
   - `injective_orbit_pure_cycle` (`∀ x, ∃ p, 1 ≤ p ≤ N ∧ f^[p](x) = x`), `injective_no_transient_sink` (zero non-trivial halting transients), and `sameOrbit_refl`/`sameOrbit_symm`/`sameOrbit_trans` (disjoint pure-cycle decomposition on `Fin N`).

## 3. Verification Receipts

- **Lean 4.37.1 Compiler (`lean -M 2048 -j 1 -DwarningAsError=true`):** PASS (`RC=0`, `39.28s`, `0` warnings/errors).
- **Independent Kernel Checker (`leanchecker --fresh TuringZipAlgebraCore`):** PASS (`RC=0`, `48.43s`).
- **Standard Axiom Check (`check_axioms.lean`):** `267/267` PASS (`50` `[]`, `217` standard, `NON_STD=0`).
- **Uncached Transitive Axiom Audit (`uncached_axiom_audit.lean --all`):**
  - `uncached-safe-data-only`: `ROOTS_AUDITED 1216`, `EXACT_GRAPH_NODES 3208`, `HARDENED_GRAPH_NODES 3279`, `SUMMARY policy_violations=0 cache_underreports=0 kernel_closure_extras=0`.
  - `uncached+compare-lean-cache` (`--fail-on-cache-bug`): `ROOTS_AUDITED 1216`, `SUMMARY policy_violations=0 cache_underreports=0 kernel_closure_extras=0`.
  - `.olean` artifact removed after verification (`0` `.olean` files left).
- **Zero-Shared-Code Exact R4 Verifier (`verify_turing_zip_algebra.py`):**
  - `0` bare `assert` statements (AST verified).
  - 3-mode parity (`python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error`): byte-identical stdout SHA-256 `3bf29e3ab70cf9b5f02461603c6afd6ebdb950f8264bf9804a82ba7716ba9993`, canonical payload SHA-256 `ccf4b4457dccd3279ae8295eac320f163c83de0082ba49a174c85de6f1f3d60c`.
  - Covers: `GF(2)[X]/(P)` primitivity & live `zlib.crc32` `Z` fixed points; Pohlig-Hellman window certificate across `instr_size ∈ [40..1000]` (`0` singularities with `d_1 ≤ 65,535`, min singular `d_1 = 5,947,618 B` at `instr_size = 580`); Sherman-Morrison over `Q` (`k=1..6`) and `GF(2)[X]/(P)` (`k=2..4`, nonsingular `32k` & singular `32(k-1)` binary rank); exhaustive 5-bit curvature (`32,768` triples), `d_max(e; 5)` for `e=1..8`, universal witness `e=1..16`, carryless `64`/`136` DP floors, and rank-`32/32` deterministic neutral DEFLATE gadgets (`20B` framed dist-28 & `21B` raw / `23B` framed dist-20) live-solved to `0x12345678` and verified via real `zlib` raw inflate; bicyclic words (`511` words len `0..8`), exhaustive `Fin N` injective endomaps (`873` maps, `N=1..6`), and iterated `gzip` growth.

## 4. Stage Readiness

Status: **`READY_TO_STAGE_MATH0_PR`** (no `git push`, no `gh pr create`, no upstream issue/PR).
