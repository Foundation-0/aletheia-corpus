# Track S208 (`EXP-Q105c`) — `cmHC` Birkhoff, KM `eta=3/8`, Al-Kashi `1/625`, & `OS2-Xe` INT8 CRT Verification Report

- **Track / Experiment:** `S208` / `EXP-Q105c` (CPU-only, zero GPU / PyTorch / Claude; Smith `567/100 = 5.6700`)
- **Workspace:** `$HOME/Projects/expedition/track-s208-cmhc-kashi-crt/`
- **Oracle Class:** `exact` (pure-`Init` Lean `4.36.0` kernel proofs + independent pure-$\mathbb{Z}/\mathbb{Q}$ Python `Fraction` arithmetic)
- **Lean Verification Mode:** `live_lean_verified`
- **PREREG SHA-256:** `f99dda6bdad3a75e273968e61c672837135979282674c1ef8a2bdb2a33d29da8`
- **Verdict SHA-256:** `b16f2a9706a91d4439b3673d5d1f2f50f730bf9bbb29e8261d6182619edd85a3` (`payload_sha256 = 57c8c14a224a1ae44876503375172a0fc02d6c51733441b6ce0c2e94a0f5cd29`)
- **Verifier Script SHA-256:** `f4936a4b28020205186b73021f15b2d766ac3b7969c4d0e40315111af76c0c65`
- **Overall Pass:** `True` (`5/5` kill gates PASS; `pure_q_ast_and_r5_and_audit_pass` binds in-script AST/R5/Lean-hygiene checks, paired with external CLI `3x -I`, `aletheia mutate`, & `aletheia audit-check`)

---

## Part A: Pure-`Init` Lean `4.36.0` Zero-Axiom Formalization (`20/20` Theorems)

- **Toolchain & Packages:** `leanprover/lean4:v4.36.0`, `packages=[]` (`0` Mathlib, `0` Std, `0` external deps).
- **Source Files:** `ContractiveBirkhoffAndCRT.lean` (`6c8c3fb456bc0628a8c693a7210a92a05ae11f832b6be314c2a64c29a7bed406`), `VerifyAxioms.lean` (`4015b520e3089ad7ca5d82e77986f55f7d263120420de84be0b36947c24d79b6`), `axiom_audit.log` (`9d436fa0414a6bd979faac8a594eacffb1ccc290d10e779631ae208ed9378605`).
- **Zero-Axiom Kernel Audit (`live_lean_verified`):** `20/20` theorems print `does not depend on any axioms` (`Classical.choice=0`, `propext=0`, `Quot.sound=0`, `sorryAx=0`), live `lake build` + `leanchecker --fresh` + `VerifyAxioms.lean` `RC=0`.
- **Theorem Groups (`20`):**
  1. `cmHC` Birkhoff Mixing (`5`): `birkhoff_linf_nonexpansive`, `birkhoff_l1_conservation_and_nonexpansive`, `cmhc_barycenter_mixture_doubly_stochastic`, `cmhc_zero_mean_subspace_exact_contraction`, `cmhc_multi_step_geometric_decay`.
  2. KM `eta=3/8` (`S206`) & Al-Kashi `1/625` (`8`): `km_contractive_step_bound`, `s206_km_eta_3_8_contraction_spectrum`, `s206_quantized_loop_error_amplification`, `kashi_cubic_banach_contraction_pure`, `kashi_sin1_contraction_factor_625_pure`, `kashi_sin1_iterated_625_decay`, `kashi_cmhc_km_unified_isomorphism`, `kashi_cancellation_chord_wall_pure`.
  3. `OS2-Xe` Coprime INT8 CRT & Fault Detection (`7`): `crt2_general_bijection_and_hom`, `os2_crt3_251_253_255_bijection_and_hom`, `os2_crt4_251_253_255_256_bijection_and_hom`, `os2_alt_127_128_255_bijection_and_hom`, `os2_crt_int8_dot_exact_and_no_vpmaddubsw_sat`, `os2_rrns_251_253_255_256_fault_detection`, `os2_freivalds_gf2p61_clean_complete`.

---

## Part B: Zero-Shared-Code Pure-$\mathbb{Q}$ Verification & `BF16 ABFT` vs `CRT+Freivalds`

1. **`cmHC` Birkhoff Polytope & `1^perp` Contraction (`gamma = 97/100`):**
   - Exact `4x4` Sinkhorn-free convex permutation mixture (`0` `exp` calls): `max_linf_ratio = 1 <= 1`, exact `1^perp` contraction `= 97/100`, `gamma^4 = 88529281/100000000`, `gamma^6 = 832972004929/1000000000000` (`spectral_decay_6steps_verified = True`).
   - Un-normalized `Amax = 3000` (`P259a`) contrast: 4-step $\ell_\infty$ norm blows up to `81000000000000` vs `<= 1` under `cmHC`.
2. **Krasnosel'skii-Mann (`eta = 3/8`) & Al-Kashi `1/625` Isomorphism:**
   - Anti-dissipative mode `lambda = -1` contracts to `1/4` under `KM_{3/8}` (vs `1` undamped).
   - `S206` Quantized-Loop `K=1` vs `K=2`: with `eps_q = 1/80` and `margin = 1/100`, `K=1` error `3/640` stays below margin, whereas un-canonicalized `rho = 47/32` amplifies `K=2` error to `237/20480 > 1/100`, while `CLDC`-canonicalized `rho = 23/32` holds `K=2` at `33/4096 < 1/100` (`165/20480 = 33/4096`).
   - Al-Kashi `1427` `sin 1 deg` (`4` pure-`Q` iterations from `[0, 1/50]`): `L <= 1/625`, `KM_{3/8}` unified isomorphism factor `= 391/625` (and `791/800` for `KM_{3/8}` on `cmHC_{97/100}`), exact sexagesimal `60*sin(1 deg)` digits `[1, 2, 49, 43, 11, 14]` (`1; 2, 49, 43, 11, 14`).
3. **`OS2-Xe` INT8 CRT (`64x64` GEMM) & `BF16 ABFT` vs `CRT + Freivalds`:**
   - Pairwise-coprime CRT reconstruction on `8` seeded `64x64` `INT8` GEMMs (`32768` entries): `0` mismatches on `[251,253,255]` (`M3=16193265`), `[251,253,255,256]` (`M4=4145475840`), and `[127,128,255]` (`M_alt=4145280`), vs `VPMADDUBSW` `n=2` pairwise overflow `-65280` clamped to `-32768`.
   - **Clean BF16 ABFT Baseline:** `0/16` (`0%`) clean false positives under calibrated `tau_calibrated = 13/123` (uncalibrated FP32-scale `tau_gpd = 786133889/250000000000000` triggers `15/16` clean false alarms and is excluded from fault-catch claims).
   - **Random `1,200` Fault Injections (`600` single-bit + `600` burst):** Calibrated pure-integer IEEE-754 `BF16 ABFT` catches `557/1200` (`557/1200`, exact-sum masked `155`, pinned `assay-gpu` `KT-1` ref `304/400`), whereas **`OS2-Xe` RRNS `{251,253,255,256}` + `GF(2^61-1)` Freivalds catches `1200/1200` (`100%`)**.
   - **Targeted `200` ULP-Masked Attacks:** `BF16 ABFT` catches `0/200` (`0%`, `200/200` identical BF16 checksums), whereas **`CRT + Freivalds` catches `200/200` (`100%`)**.

---

## R5 Controls, AST Hygiene, `N0 / N1 / N2`, & `Law 5` Scope

- **AST Hygiene:** `float_nodes=0`, `div_nodes=0`, `pow_nodes=0`, `assert_nodes=0`.
- **R5 Must-Fail Controls:** `24/24` adversarial mutants killed with exact error codes.

| Epistemic Tag | Classification & Exact Grounding |
| :--- | :--- |
| **`N0` (Null / Baseline)** | `mHC` Sinkhorn/non-Birkhoff `Amax=3000`; `S206` un-canonicalized `K=2` quantized loop; `assay-gpu` `BF16` one-sided ABFT (`76%` catch / `24%` `KT-1` miss `304/400`); `VPMADDUBSW` `int16` saturation (`-65280 -> -32768`) |
| **`N1` (Verified Obstruction & Exact Bounds)** | Universal pure-`Init` Lean `4.36.0` (`20/20`, `0` axioms) + pure-`Q` proofs: non-Birkhoff blowup vs `cmHC` `l_inf`/`l_1`/`1^perp` contraction; `S206` `K=2` error breach (`237/20480 > 1/100`) vs `CLDC` (`33/4096`); `BF16` ULP-masking (`0/200` targeted, `<100%` random) vs `OS2-Xe` CRT + `GF(2^61-1)` (`100%`) |
| **`N2` (Constructive Cross-Domain Unification)** | Unified operator isomorphism `cmHC <-> KM eta=3/8 <-> Al-Kashi 1/625` (`791/800` & `391/625`) + deterministic RRNS `{251,253,255,256}` single-channel fault detection (`256 > 255 > 253 > 251`) + `GF(2^61-1)` Freivalds |

- **Law 5 Honest Negative Scope Boundaries:**
  1. Pure-`Init` `cmHC` and `Al-Kashi` theorems certify exact scaled integer/rational algebraic dynamics (`0` floating-point transcendental `exp`, `0` multi-layer transformer backprop).
  2. Single-channel RRNS parity `{251,253,255,256}` guarantees `100%` detection of single-modulus corruptions on unsigned `[0, 16193265)` (`psi3_os2`, `signed=False`) and on centered-signed `[-8096632, 8096632]` (`crt_signed_decode` / `rrnsSignedParity256`, `signed=True`, covering all `64x64` INT8 GEMMs `|C| <= 1,048,576`); multi-channel/word-level corruptions require the companion `GF(2^61-1)` Freivalds pass (row-wise completeness over `Int` and `Z/(2^61-1)Z` plus `<= 1/(2^61-1)` collision uniqueness on invertible discrepancy columns `d * inv = p * q + 1`).
  3. `BF16 ABFT` random catch rate depends on dynamic range and threshold choice; the invariant structural proof is ULP absorption (`0/200` on exact BF16 checksum collisions regardless of any zero-false-positive threshold `tau >= bf16_clean_max_rel_q` (`13/123`)).

---

## Promotion Plan (`Foundation-0` & `Moissanite-Labs`)

| Target Repository | Artifact / Theorem Group | Rationale |
| :--- | :--- | :--- |
| **`Foundation-0/math0`** | `ContractiveBirkhoffAndCRT.lean` (`birkhoff_*`, `cmhc_*`, `km_*`, `os2_crt*`, `os2_rrns*`, `os2_freivalds*`) | Zero-axiom (`0` Mathlib) pure-`Init` finite-sum & general algebraic CRT modules reusable across `math0` |
| **`Foundation-0/bayt-al-hikma`** | `kashi_cubic_banach_contraction_pure`, `kashi_sin1_contraction_factor_625_pure`, `kashi_sin1_iterated_625_decay`, `kashi_cmhc_km_unified_isomorphism`, `kashi_cancellation_chord_wall_pure`, `crt2_general_bijection_and_hom` | Upgrades `SOP-16` Al-Kashi & *Sunzi*/*Qin Jiushao* CRT proofs to `0`-`omega`, `0`-axiom pure-`Init` Lean `4.36.0` |
| **`Moissanite-Labs/silikernels`** | `os2_crt_int8_dot_exact_and_no_vpmaddubsw_sat`, `os2_rrns_251_253_255_256_fault_detection`, `os2_freivalds_gf2p61_clean_complete` | Extends `silikernels#19` `Exact16` + `GF(2^61-1)` Freivalds with coprime INT8 RNS/RRNS (`<= 256`) tiling-invariant exact GEMM |
