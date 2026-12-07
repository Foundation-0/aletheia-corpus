# Wave-2 Devin `fusion` Exact-Operator Sprint — Stage-1 Report (`astra-ws-wave2`)

- **Date (UTC):** `2026-12-06T03:02Z`
- **Tracks:** `W4` (`EXP-DEC05-MATH-2`, `EV=36/1`), `W5` (`EXP-DEC05-MATH-3`, `EV=34/1`), `W6` (`EXP-NOTEBANK-LAMBDA0-BM25-EKA1-AND-WEAVER`, `EV=24/1`)
- **Compliance & Budget:** `$0.00` GPU/API spend; CPU-only offline (`CUDA_VISIBLE_DEVICES=""`, `HF_HUB_OFFLINE=1`, `PYTHONDONTWRITEBYTECODE=1`); strict `H4` (`0` Claude/Anthropic calls); `0` PyTorch; `0` weight downloads; peak Python RSS `22.1 MiB` (`< 500 MiB`); `0` copied lines from `lic=null` portals (`lukehutch/gr-qc`, `NanboLi/NoteBank`).
- **Lean `4.36.0` Summary:** **`431 / 431` Pure-`Init` theorems (`100%` literal `[]` — zero axioms)** across `3` independent packages (`W4: 162`, `W5: 168`, `W6: 101`), `0` warnings, **`6 / 6` `leanchecker --fresh RC=0`**.

---

## 1. Stage-1 Verdict & Law-4 Honesty Matrix

| Track | Portal / Pillar Target | Verdict | Law-4 | Lean `4.36.0` (`[]` / `leanchecker`) | Python `3x -I` / R5 / Peak RSS |
|---|---|---|---|---|---|
| **W4** | `A(24,8,6) <= 92`; conditional `<= 88` (`ext <= 65` at `deg=23`) × `SiliQuant` (`w4_cwc_siliquant/`) | **`PARTIAL`** *(conditional `<= 88` & `SOP-22b` scoped)* | **`N0`** | `162/162 []`, `0w`, `LC RC=(0,0)` | `3/3` bit-exact, `10/10 x 3`, `6/6` R5, `22.1 MiB` |
| **W5** | Clean-Room `F_4`/`J_3(O)`/`J_4(O)` × `HoloSphere` (`w5_f4_holosphere/`) | **`STAGE1_PROMOTED`** | **`N0`** | `168/168 []`, `0w`, `LC RC=(0,0)` | `3/3` bit-exact, `9/9 x 3`, `6/6` R5, `20.0 MiB` |
| **W6** | Clean-Room `λ=0` SSM Reset × `EKA-1` (`w6_ssm_lambda0/`) | **`STAGE1_PROMOTED`** | **`N0`** | `101/101 []`, `0w`, `LC RC=(0,0)` | `3/3` bit-exact, `9/9 x 3`, `6/6` R5, `17.2 MiB` |

---

## 2. Track W4 — Constant-Weight `A(24,8,6) <= 92` (Conditional `<= 88` on `ext <= 65`) × `SiliQuant` Spherical Codebook Packing

### 2.1 Formal Algebra (`CWCSiliQuantCert.lean`, `162/162 []`)
- **Binary–Euclidean Bridge:** Proved `hammingDist u v + 2 * dotBin u v = weight u + weight v`, the weight-6 equivalence `d_H >= 8 <-> dotBin <= 2` (both on `List Bool` and `BitVec 24`), and exact signed-support lifting distances:
  - Cross-support lower bound: `euclidSq (liftSigned u s) (liftSigned v t) >= 12 - 2 * dotBin u v >= 8`.
  - Same-support formula: `euclidSq = 4 * signDiffCount` -> full `64`-sign lift drops to minimum `d_E^2 = 4` (`d_E^2 ∈ {4, 8, 10, 12, 14, 16, 20, 24}`, 1-flip witness), whereas the **`32`-sign even-parity lift** achieves **minimum `d_E^2 = 8`** across all pairs (same-support `d_E^2 ∈ {8, 16, 24}`, cross-support `d_E^2 ∈ {8, 10, 12, 14, 16}`) AND is optimal (`evenParityPacking32`: any 6-bit sign code with `d_H >= 2` has size `<= 32`).
- **Johnson & Conditional Clique-Cover Upper Bounds (`CWCSiliQuantCert.lean:1027-1034,1757-1838,1982-2005`):** Proved incidence double counting (`incidenceDoubleCount`), `A(22,8,4) <= 5` (`disjointWeight4_bound5`), `A(23,8,5) <= 23` (`johnson23_of_degree5`), Brouwer/Johnson `A(24,8,6) <= 92` under `colDegree <= 23` (`johnson92_of_degree23`), low-degree `max_deg <= 22 -> M <= 88` (`johnson88_of_degree22`), and exact `deg=23` leave saturation (`colDegree5_saturated23`: every vertex has degree exactly `5`, `253 - 23*10 = 23` uncovered pairs, `22 - 4*5 = 2` missing neighbors). **Conditional Law-4 Scope:** `cliqueCover_extension88` (`CWCSiliQuantCert.lean:1027-1034`) and `johnson88_conditional_extension` (`CWCSiliQuantCert.lean:1982-2005`) prove only the **conditional** upper bound `A(24,8,6) <= 88` (`23 + ext <= 88`) **assuming** the unproven `65`-clique cover premise (`ext <= 65 / cliques.length <= 65` at `deg=23`); the `colDegree = 23` `ext <= 65` clique-cover reduction and end-to-end composition from `hammingDist >= 8` are not formalized in Lean, so `CWCSiliQuantCert.lean` does **not** establish an unconditional proof of `A(24,8,6) <= 88` or an unconditional dichotomy.
- **Universal Fast Decoder & `SOP-22b` Ceiling:** Proved `optEvenSign6_even` and `optEvenSign6_optimal` **universally over all `Int^6`** (greedy sign flip at minimum `|x_i|` when odd parity), plus `flat24_hadamard_ceiling`: for any 24-vector with `|x_i| <= c` and any weight-6 signed ternary vector `v`, `4 * (dot x v)^2 <= (24 * c^2) * 6` (exact `1/4` Parseval ceiling, `<= 1.2494 dB` SQNR).

### 2.2 Constructive Codebook & `SiliQuant` Paired Benchmark (`w4_cwc_siliquant.py`)
- **Explicit Regular `(24, 8, 6)` Code (`M = 76`, uniform coordinate degree `19`):** `64` quadratic transversals over `GF(4)` plus `12` supports from `K_6` minus a matching; all `2,850` pairs exhaustively verified in `24 ms` (`d_H >= 8`, even-parity lift `2,432` directions with minimum `d_E^2 = 8` — pairwise `d_E^2 ∈ {8, 10, 12, 14, 16, 24}`, full-sign lift `4,864` with minimum `d_E^2 = 4`). Exact `Fraction` oracle verified all `2,850` pairs, `0/50` decoder mismatches, `max_flat_cos2 = 1/4` across all `24` Hadamard rows, and `6/6` R5 controls (`W4_WEIGHT_VIOLATION`, `W4_OVERLAP_VIOLATION`, `W4_SIGN_PARITY_VIOLATION`, `W4_MIN_EUCLID_VIOLATION`, `W4_CLIQUE_COVER_INVALID`, `W4_DECODER_SUBOPTIMAL`).
- **Paired Block-24 Benchmark (`8` seeds × `128` = `1,024` blocks/regime; mean SQNR dB; `12`-bit shape index + `64`-bit projection gain for matched-rate arms, `13`-bit for full CWC, `24`-bit for dense 1-bit RTN):**

| Regime (`1,024` blocks) | Even CWC (`2,432`) | Full CWC (`4,864`) | Sparse Null (`2,432`) | Dense Null (`2,432`) | Top-2 RTN (`2,208`) | Dense 1b RTN (`2^24`) |
|---|---:|---:|---:|---:|---:|---:|
| `sparse_6_heavy_outlier` | **`2.6360`** | `2.6612` | `2.4933` | `2.6000` | `2.3203` | `1.2569` |
| `heavy_tailed_pareto_laplace` | `2.4519` | `2.4973` | `2.3004` | `2.6000` | **`6.3364`** | `1.2830` |
| `isotropic_gaussian` | `2.4138` | `2.6456` | `2.3787` | `2.6265` | `1.8667` | **`4.6728`** |
| `hadamard_flattened_destructive` | `2.3962` | `2.6299` | `2.3682` | `2.6309` | `1.7267` | **`4.4903`** |

- **Honest Law-4 Scope & `SOP-22b` Ruling (`PARTIAL`):** Formally, `CWCSiliQuantCert.lean` proves unconditional `A(24,8,6) <= 92` (`colDegree <= 23`) and `M <= 88` (`max_deg <= 22`), whereas `A(24,8,6) <= 88` at `deg=23` (`CWCSiliQuantCert.lean:1027-1034,1982-2005`) is **conditional** on the unproven `65`-clique cover premise (`ext <= 65 / cliques.length <= 65`). Empirically, even CWC beats both matched nulls and matched-rate top-2 RTN on unrotated 6-sparse outliers, but loses to dense spherical null on cubed-Gaussian heavy tails and isotropic Gaussian, and degrades under Paley `H_24` rotation (`-0.2398 dB`, `cos^2 = 0.4214` vs dense 1-bit RTN `0.6375`), hitting the exact `1/4` (`1.2494 dB`) Parseval ceiling on flat rows. **Engineering conclusion:** do NOT stack weight-6 CWC on top of `SiliQuant` Hadamard whitening; confine it strictly to unrotated 6-sparse outlier residual channels.

---

## 3. Track W5 — Clean-Room `F_4` / `J_3(O)` / `J_4(O)` Degree Obstruction × `HoloSphere`

### 3.1 Law-3/4 Representation Disambiguation & Formal Algebra (`F4OctonionCert.lean`, `168/168 []`)
- **Zero-Bluff Representation Split:**

| Representation / Section | Section Group Order | Generator Degrees | Exact Molien Dims (`deg 1..8`) | Minimal Non-Isotropic Degree |
|---|---:|---|---|---:|
| Adjoint `f_4` (`52D`) -> Cartan `R^4` under `W(F_4)` | `1,152` | `2, 6, 8, 12` | `[0, 1, 0, 1, 0, 2, 0, 3]` | **`6`** (unconditional!) |
| Hyperoctahedral `W(B_4)` on `R^4` | `384` | `2, 4, 6, 8` | `[0, 1, 0, 2, 0, 3, 0, 5]` | **`4`** (`p_4 = sum x_i^4`) |
| Trace-zero Albert `J_3(O)_0` (`26D`) -> diagonal plane under `S_3` | `6` | `2, 3` | `[0, 1, 1, 1, 1, 2, 1, 2]` | **`3`** (`det X`; refutes unconditional deg-`<6` claim!) |
| Antipodal-even `J_3(O)_0` (`V(-X)=V(X)`) -> `S_3 × Z_2` | `12` | `2, 6` | `[0, 1, 0, 1, 0, 2, 0, 2]` | **`6`** (`det(X)^2`; restores deg-`<6` obstruction!) |

- **Formalized Clean-Room Theorems (`168/168 []`, Pure-`Init` with zero `import Lean`/`partial`/`elab`):**
  - Quaternions vs Cayley-Dickson Octonions: `quat_assoc`, `quat_left_right_comm`, universal `oct_left_alt`, `oct_right_alt`, `oct_norm_mul`, `oct_nonassoc_witness`, `oct_jacobi_defect` (`Jacobi(e2,e1,e4) = -12 e7`), `oct_right_nucleus_scalar`, and `oct_left_endo_scalar` (`End_{O_L}(O) = R I_8`).
  - Jordan Obstruction: `j4_jordanator_24` (`-2 e_6` in `4×` scaled arithmetic -> exact `-1/2 e_6` ordinary Jordanator at `(2,4)` and `+1/2 e_6` at `(4,2)`, all other 14 entries `0`), `j4_not_jordan`, plus `j3_diag_offdiag_jordan_zero` (universal over diagonal `×` arbitrary `Mat3Oct`).
  - Invariant Obstruction & Contrasts: full 10-coefficient quadratic & 35-coefficient quartic elimination (`quadratic4_coefficients`, `quartic4_coefficients`, `b4_quartic_reduction`, `f4_general_quartic_isotropic`), odd-degree antipodal vanishing (`f4_{linear,cubic,quintic}_antipodal_vanishes`), exact `W(F_4)` invariance & orbit separation of `J_6` (`J6_b4_invariant`, `J6_r4_2`, `J6_separates_orbits`, `sumShort4_isotropic`, `sumShort6_identity`), `b4_p4_invariant_and_separates`, `s3_j3o0_det3_invariant_odd_separates`, and full degree-`<=4` even plane theorem `s3_j3o0_even_deg2_deg4_isotropic`.

### 3.2 Exact `Fraction` Oracle & `HoloSphere` Equivariant Kernel Benchmark (`w5_f4_holosphere.py`)
- **Oracle:** Exact rational Gaussian elimination yields commutant ranks `12/16` (`dim 4`, `H`) and `63/64` (`dim 1`, `O`), `30/30` dense rational `J_3(O)` zero Jordanators vs `J_4(O)` `(-1/2, +1/2) e_6`, exact tangential spherical Hessian `rank = 0` (`3/3` zero modes) for all `W(F_4)` invariants of `deg < 6` vs `J_6` eigenvalues `(-2,-2,-2)` at short roots, `(+2,+2,+2)` at long roots, and full `rank = 3` at generic ray `(1,2,3,5)`. `6/6` R5 controls caught (`W5_J4_NON_JORDAN`, `W5_OCT_NON_ASSOC`, `W5_WF4_DEG4_NONINVARIANT`, `W5_HESSIAN_ZERO_MODE`, `W5_GROUP_CLOSURE_INCOMPLETE`, `W5_REP_CONFLATION`).
- **`HoloSphere` Orbit-Discrimination Phase Transition (`8` seeds, exact rational Reynolds-averaged polynomial ridge kernel; `feature_std = 0.0` in every chance cell):**
  - `W(F_4)` (`3` orbits of sizes `24, 24, 96`): `[1/3, 1/3, 1/3, 1/3, 1/3, 1]` (sharp jump at **`deg 6`**; unaveraged quartic null breaks equivariance on `362/576` Weyl rotations).
  - `W(B_4)` (`2` orbits of sizes `8, 16`): `[1/2, 1/2, 1/2, 1, 1, 1]` (jump at **`deg 4`**).
  - `J_3(O)_0` signed spectra (`S_3`): `[1/2, 1/2, 1, 1, 1, 1]` (jump at **`deg 3`**).
  - `J_3(O)_0` antipodal-even spectra (`S_3 × Z_2`): `[1/2, 1/2, 1/2, 1/2, 1/2, 1]` (jump at **`deg 6`**).

---

## 4. Track W6 — Clean-Room `λ=0` SSM Reset Algebra × `EKA-1` Mamba-2

### 4.1 Formal Algebra (`SSMLambda0Cert.lean`, `101/101 []`)
- **Affine Monoid & Zero Cross-Talk:** Proved `runDoc_affine`, `runDoc_append`, `runCorpus_append`, `corpus_difference`, `first_doc_correction`, `runCorpus_zero_last`, `zero_cross_talk_perturbation`, and pointwise `Fin n` diagonal-vector lifts (`runCorpusVec_zero_last`, `vec_zero_cross_talk`) without any spectral-radius bound on `a_t`.
- **Geometric Leakage & Explosion Contrast:** Proved `two_hop_correction`, `three_hop_correction`, `explosive_leakage_two_pow` (`2^m ≠ 0` at `lam = 1` vs `0` at `lam = 0`), and `concrete_leakage_witness` (`4096` vs `0` at `m = 12`).
- **Permutation Invariance & Law-4 2-Hop Boundary:** Proved `cleanSum_perm` over inductive `ListPerm`, `canonical_top_k_prefix_invariance`, `unreset_not_perm_invariant`, `reset_kills_cross_doc_chain` (NO readout after inter-doc `lam = 0` reset distinguishes `d1` from `d1'`), `bridgeNote_correct`, and `summary_bridge_restores_chain`.

### 4.2 Exact `Fraction` Oracle & Multi-Seed Bilinear SSM Benchmark (`w6_ssm_lambda0.py`)
- **Oracle:** `0` exact residual on scalar & `8×8` matrix affine monoid, `0` residual on geometric tails (`lam = 1, 1/2, 1/10`), `0` residual after `12` explosive distractors, `0` state drift across all `24` BM25 input permutations (`IDs = [2, 4]`), `0` 2-hop distinguishability under inter-doc reset vs `1` under pre-bundle bridge, and `6/6` R5 controls (`W6_NONZERO_LAMBDA_LEAK`, `W6_PERMUTATION_DRIFT`, `W6_STATE_OVERFLOW`, `W6_DIM_MISMATCH`, `W6_CHAIN_ERASURE_UNFLAGGED`, `W6_NEGATIVE_STEP_DECAY_OR_EMPTY`).
- **Single-Doc Associative Recall (`480` trials/cell = `12` seeds × `40` episodes, `d=16` orthonormal Walsh basis, `8` steps/doc):**

| Setting | `Unreset λ=1` | `Random + λ=0` | `BM25 Unreset λ=1` | `BM25 Clean λ=0` | `Permuted BM25 λ=0` (Max Logit Drift) |
|---|---:|---:|---:|---:|---|
| `K=4, a=0.985` | `282/480` | `114/480` | `478/480` | **`480/480`** | **`480/480`** (`0.0` vs `0.873` unreset) |
| `K=16, a=1.015` | `104/480` | `68/480` | `135/480` | **`480/480`** | **`480/480`** (`0.0` vs `13.362` unreset) |
| `K=64, a=0.985` | `38/480` | `32/480` | `370/480` | **`480/480`** | **`480/480`** (`0.0` vs `2.959` unreset) |
| `K=64, a=1.015` | `60/480` | `29/480` | `60/480` | **`480/480`** | **`480/480`** (`0.0` vs `5,873.97` / `6,616.99`) |

- **Honest Law-4 2-Hop Chained Reasoning Boundary (`480` trials/cell, `a=1.015`):**
  - `K=16`: `single_doc_bm25_lambda0` **`41/480`** (`480/480` null reads), `per_doc_reset_lambda0_oracle_docs` **`41/480`** (`480/480` null reads), `unreset_lambda1_full` `49/480` (norm `54.12`), **`summary_bridge_lambda0` `480/480` (`100%`, norm `1.51`)**.
  - `K=64`: `single_doc_bm25_lambda0` **`34/480`** (`480/480` null reads), `per_doc_reset_lambda0_oracle_docs` **`34/480`** (`480/480` null reads), `unreset_lambda1_full` `29/480` (norm `18,059.55`), **`summary_bridge_lambda0` `480/480` (`100%`, norm `1.51`)**.
  - **Architectural transfer to `EKA-1` (`23` Mamba-2 + `6` MLA):** Confirms the exact mechanism behind `NoteBank` `Table 3`/`Table 6` — resetting Mamba-2 recurrent states (`λ=0`) before replaying BM25-retrieved snippets eliminates explosive state blow-up and corpus-order drift, **provided** multi-hop chains are bridged into a single post-reset replay window or summary note rather than separated by inter-note resets.
