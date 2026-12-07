# Wave-2 Devin `fusion` Exact-Operator Sprint Receipt (`astra-ws-wave2`, `#6947`)

- **Date (UTC):** `2026-12-06T03:02Z`
- **Worker:** `astra-ws-wave2` (driven via Devin `fusion` = `fusion-gpt-6-2-astra-high-sidekick-swe-2-1-medium` + independent host verification)
- **Spend & Compliance:** **`$0.00`** GPU/API spend; **CPU-only offline** (`CUDA_VISIBLE_DEVICES=""`, `HF_HUB_OFFLINE=1`, `PYTHONDONTWRITEBYTECODE=1`); **`H4` 100% compliant** (`0` Claude/Anthropic calls); `0` PyTorch; `0` weight downloads; **100% clean-room** (`0` copied lines from `lic=null` repos `lukehutch/gr-qc` and `NanboLi/NoteBank`); peak Python RSS **`22.1 MiB`** (`<< 500 MiB` cap); `PYCACHE=0`, `0` `.lake/` dirs, `0` bare `assert`s, `0` host-path literals, `0` CRLF, `0` symlinks.
- **Study Root:** `$HOME/Projects/expedition/studies/astra-ws-wave2/` (`29` verified files = `9` each in `w4_cwc_siliquant/`, `w5_f4_holosphere/`, `w6_ssm_lambda0/` + `STAGE1_VERDICT.json` + `STAGE1_REPORT.md`).

---

## 1. Mission Verdicts & Lean `4.36.0` Kernel Summary

| Track | Scope & Study Subdir | Verdict (`Law-4`) | Pure-`Init` Lean `4.36.0` | `leanchecker --fresh` | Python `3x -I` / R5 / Peak RSS |
|---|---|---|---|---|---:|
| **W4** (`EXP-DEC05-MATH-2`) | Constant-Weight `A(24,8,6) <= 92`; conditional `<= 88` (`ext <= 65` at `deg=23`) × `SiliQuant` (`w4_cwc_siliquant/`) | **`PARTIAL`** (`N0`; conditional `<= 88` & `SOP-22b` scoped) | `CWCSiliQuantCert.lean`: **`162/162 []`** (`0`w, `missing=0, extra=0`) | **`RC=(0, 0)`** (`50.5s`/`46.5s`) | `3/3` bit-exact, `10/10 x 3`, `6/6` R5, `22.1 MiB` |
| **W5** (`EXP-DEC05-MATH-3`) | Clean-Room `F_4`/`J_3(O)`/`J_4(O)` × `HoloSphere` (`w5_f4_holosphere/`) | **`STAGE1_PROMOTED`** (`N0`) | `F4OctonionCert.lean`: **`168/168 []`** (`0`w, `missing=0, extra=0`) | **`RC=(0, 0)`** (`75.8s`/`76.9s`) | `3/3` bit-exact, `9/9 x 3`, `6/6` R5, `20.0 MiB` |
| **W6** (`EXP-NOTEBANK-LAMBDA0`) | Clean-Room `λ=0` SSM Reset × `EKA-1` (`w6_ssm_lambda0/`) | **`STAGE1_PROMOTED`** (`N0`) | `SSMLambda0Cert.lean`: **`101/101 []`** (`0`w, `missing=0, extra=0`) | **`RC=(0, 0)`** (`54.6s`/`53.6s`) | `3/3` bit-exact, `9/9 x 3`, `6/6` R5, `17.2 MiB` |
| **TOTAL** | `studies/astra-ws-wave2/` | `2 PROMOTED + 1 PARTIAL` | **`431 / 431` literal `[]`**, `0` warnings | **`6 / 6` `RC=0`** | `9/9` bit-exact, `84/84` UT, `18/18` R5, max `22.1 MiB` |

---

## 2. Key Verified Numbers & Honest Boundaries (`Laws 2–5`, `SOP-22b`)

### W4 (`A(24,8,6) <= 92`, Conditional `<= 88` on `ext <= 65` × `SiliQuant`)
- **Constructive Regular Packing (`M=76`, uniform degree `19`):** `64` `GF(4)` quadratic transversals + `12` `K_6 \ M` supports (`2,850/2,850` pairs checked, `d_H >= 8`); even-parity sign lift gives **`2,432` directions with minimum `d_E^2 = 8`** (same-support `d_E^2 ∈ {8, 16, 24}`, cross-support `d_E^2 ∈ {8, 10, 12, 14, 16}`, optimal `<= 32` signs/support), vs full-sign lift **`4,864` with minimum `d_E^2 = 4`** (`d_E^2 ∈ {4, 8, 10, 12, 14, 16, 20, 24}`).
- **Lean `162/162 []`:** Binary/Euclidean identities (`BitVec 24` + `List Bool`), Johnson chain (`5 -> 23 -> 92`; `johnson92_of_degree23` at `colDegree <= 23`), `max_deg <= 22 -> M <= 88` (`johnson88_of_degree22`), exact `deg=23` leave saturation (`colDegree5_saturated23`, `253 - 230 = 23`, `22 - 20 = 2`), **conditional** upper bound `A(24,8,6) <= 88` (`23 + ext <= 88`) in `CWCSiliQuantCert.lean:1027-1034,1982-2005` (`cliqueCover_extension88`, `johnson88_conditional_extension`) **assuming** the unproven `65`-clique cover premise (`ext <= 65 / cliques.length <= 65` at `deg=23`; neither the `deg=23` `ext <= 65` clique-cover reduction nor end-to-end composition from `hammingDist >= 8` is formalized, so this is **not** an unconditional proof of `A(24,8,6) <= 88` or an unconditional dichotomy), **universal `Int^6` even-parity optimal decoder** (`optEvenSign6_optimal`), and exact `1/4` flat-vector Parseval ceiling (`flat24_hadamard_ceiling`).
- **Paired Block-24 Benchmark (`1,024` blocks/regime) & Honest `SOP-22b` Boundary:** Even CWC (`2.6360 dB`) beats sparse null (`2.4933`), dense null (`2.6000`), top-2 RTN (`2.3203`), and 1b RTN (`1.2569`) on 6-sparse outliers, **but** loses to dense null on cubed-Gaussian (`2.4519` vs `2.6000`, top-2 RTN `6.3364`) and Gaussian (`2.4138` vs `2.6265`), and suffers **destructive interference** under Paley `H_24` rotation (`-0.2398 dB`, `2.3962` vs dense 1b RTN `4.4903 dB`) and hits the proved `1/4` (`1.2494 dB`) ceiling on equal-magnitude flat rows. **Verdict `PARTIAL`:** `A(24,8,6) <= 88` at `deg=23` is **conditional** on the unproven `ext <= 65 / cliques.length <= 65` premise (`CWCSiliQuantCert.lean:1027-1034,1982-2005`), and the codebook is incompatible with Hadamard whitening (`SOP-22b`), scoped strictly to unrotated sparse-outlier residuals.

### W5 (Clean-Room `F_4` / `J_3(O)` / `J_4(O)` × `HoloSphere`)
- **Honest Law-3/4 Representation Split (Exact Molien Dims `deg 1..8`):**
  - Adjoint `52D` / Cartan `W(F_4)` (`|W(F_4)| = 1,152`, gens `2,6,8,12`): **`[0, 1, 0, 1, 0, 2, 0, 3]`** -> **unconditional** degree-`<6` isotropic obstruction (`rank = 0`, `3/3` spherical Hessian zero modes; `J_6` lifts to eigenvalues `-2/-2/-2` at short roots, `+2/+2/+2` at long roots, generic ray `(1,2,3,5)` rank `3`).
  - `W(B_4)` (`384`, gens `2,4,6,8`): **`[0, 1, 0, 2, 0, 3, 0, 5]`** -> breaks isotropy at **`deg 4`**.
  - Trace-zero Albert `J_3(O)_0` (`26D`, `S_3` order `6`, gens `2,3`): **`[0, 1, 1, 1, 1, 2, 1, 2]`** -> breaks isotropy at **`deg 3`** via `det X` (refuting unconditional deg-`<6` transfer!).
  - Antipodal-even `J_3(O)_0` (`S_3 × Z_2` order `12`, gens `2,6`): **`[0, 1, 0, 1, 0, 2, 0, 2]`** -> restores exact **degree-`<6`** obstruction!
- **Octonions & Jordanator (`168/168 []`):** `End_{H_L}(H)` dim `4` (`rank 12/16`) vs `End_{O_L}(O)` dim `1` (`rank 63/64`), `Jacobi(e2,e1,e4) = -12 e7`, `J_3(O)` zero Jordanator (`30/30` dense rational pairs + universal diagonal theorem `j3_diag_offdiag_jordan_zero`) vs `J_4(O)` exact `(2,4)` defect **`-1/2 e_6`** (`-2 e_6` at `4×` integer scale).
- **`HoloSphere` Phase Transitions (`8` seeds, exact rational Reynolds ridge kernel; `feature_std = 0.0` in every chance cell):** `W(F_4)` `[1/3..1/3, 1]` (jump `deg 6`; unaveraged quartic breaks equivariance on `362/576` rotations), `W(B_4)` `[1/2,1/2,1/2,1,1,1]` (`deg 4`), `J_3(O)_0` signed `[1/2,1/2,1,1,1,1]` (`deg 3`), `J_3(O)_0` even `[1/2..1/2, 1]` (`deg 6`).

### W6 (Clean-Room `λ=0` SSM Reset × `EKA-1` Mamba-2)
- **Lean `101/101 []` + Exact `Fraction` Oracle:** Affine monoid decomposition, scalar + `Fin n` diagonal-vector `λ=0` zero-cross-talk regardless of explosive `a_t`, geometric tail `λ^(K-j) ∏ Π(D_r)` (`0` residuals at `λ ∈ {1, 1/2, 1/10}`), `2^m` explosion contrast (`4096` vs `0` at `m=12`), `cleanSum_perm` (`ListPerm`) + canonical top-`k` replay prefix invariance (`0` drift across all `24` BM25 orders) vs unreset order-sensitivity, and exact 2-hop erasure (`reset_kills_cross_doc_chain`) + `bridgeNote_correct` / `summary_bridge_restores_chain`.
- **Multi-Seed Bilinear `d=16` SSM Benchmark (`480` trials/cell):**
  - Single-doc `K=64, a=1.015`: `BM25 + λ=0` **`480/480` (`100%`, max logit drift `0.0`, norm `1.0`)** vs `unreset λ=1` `60/480` (`12.5%`, drift `5,874.0`, norm `14,334.6`), `BM25 unreset λ=1` `60/480` (`12.5%`, drift `6,617.0`, norm `16,147.9`), and `random + λ=0` null `29/480` (`6.0%`).
  - Honest Law-4 2-hop boundary (`K=64, a=1.015`): `single_doc_bm25_lambda0` and `per_doc_reset_lambda0_oracle_docs` both produce **`480/480` null reads** (`34/480` tie-rule chance), `unreset_lambda1_full` `29/480` (norm `18,059.6`), while `summary_bridge_lambda0` restores **`480/480` (`100%`, norm `1.51`)**.

---

## 3. Devin `fusion` Execution Tally (`H4` 0-Claude)

| Pass | Model (`ext_worker_run.py --cli devin`) | Target | Outcome & Wall Time |
|---|---|---|---|
| 1 | `fusion` (`gpt-6-2-astra-high + swe-2-1-medium`) | W4 primary build | `rc=124` (`1860s`; all Python + `92/92 []` Lean built) |
| 2 | `fusion` | W5 primary build | `rc=124` (`1860s`; all Python + `53` Lean foundation built) |
| 3 | `fusion` | W6 primary build | `rc=124` (`1860s`; all Python + `63` Lean foundation built) |
| 4 | `fusion` | W4 Lean upgrade | `rc=124` (`1260s`; `144` thms built, structural `sign6` speed-up) |
| 5 | `fusion` | W5 Lean build | `rc=124` (`1260s`; `96/96 []` reflective ring + octonions) |
| 6 | `fusion` | W6 Lean completion | **`rc=0`** (`631.0s`; `101/101 []`, `leanchecker RC=(0,0)`) |
| 7 | `fusion` | W4 final Lean polish | **`rc=0`** (`624.1s`; `162/162 []`, `leanchecker RC=(0,0)`) |
| 8 | `fusion` | W5 final Lean completion | `rc=124` (`1260s`; `168` thms + `VerifyAxioms`; host expanded `139` `cert_sound` terms to remove `import Lean`/`partial`/`elab` -> `168/168 []`, `audit-check PASS`, `leanchecker RC=(0,0)`) |

- **Totals:** **`8` Devin `fusion` invocations**, **`0` Claude/Anthropic calls (`H4 PASS`)**, **`$0.00` GPU/API spend**.

---

## 4. Verification & Artifact SHA-256 Manifest

- **Independent `3x -I` Python Matrix (`-I -B`, `-I -O -B`, `-I -B -W error`):**
  - `w4_cwc_siliquant.py --check`: `3/3 RC=0`, `0 B` stderr, bit-exact `7af0dbc3721d`, `10/10 x 3 = 30/30 OK`, peak `22.1 MiB`.
  - `w5_f4_holosphere.py --check`: `3/3 RC=0`, `0 B` stderr, bit-exact `904acce99bc8`, `9/9 x 3 = 27/27 OK`, peak `20.0 MiB`.
  - `w6_ssm_lambda0.py --check`: `3/3 RC=0`, `0 B` stderr, bit-exact `3402e4fdf732`, `9/9 x 3 = 27/27 OK`, peak `17.2 MiB`.
- **Audit-Check:** `aletheia audit-check $HOME/Projects/expedition/studies/astra-ws-wave2 --lean-audit --allow-project-import CWCSiliQuantCert --allow-project-import F4OctonionCert --allow-project-import SSMLambda0Cert --safety-scan --include-host-hygiene --strict-ancestors` -> **`PASS`** (`29` files, `0` findings; re-verified post `P1-1` Law-4 fix from `AUDIT_ASTRA_WS_WAVE2_DEC05.md`, with `3x -I` `--check` & `84/84` UT bit-exact across `W4/W5/W6`, `0` `.lake/`, `PYCACHE=0`).

| File (`studies/astra-ws-wave2/...`) | Bytes | SHA-256 |
|---|---:|---|
| `STAGE1_REPORT.md` | `13,883` | `2c07e0fc2a46e44a2fb8fdc21a08c0269fc9f597fdb62e71ca757b9abec0132a` |
| `STAGE1_VERDICT.json` | `9,952` | `6bd022b3451f6f137ed2fb35eba02158fe12ad89f7aab463e031ece06af524f6` |
| `w4_cwc_siliquant/CWCSiliQuantCert.lean` | `77,961` | `8e5d485378a95466c6725b45b4162e03e9c6e12a013134084063d4e1aed6dea8` |
| `w4_cwc_siliquant/VerifyAxioms.lean` | `6,099` | `48b62192c6becbb9e59433d8e1af6dc6cb32a7a0c0fcfc12c03a7233574c2a82` |
| `w4_cwc_siliquant/W4_DEVIN_RECEIPT.md` | `3,937` | `c107e8b51d5b4d7266dd85b5d2ba357376d5654bed470b64e040ed444a534279` |
| `w4_cwc_siliquant/lake-manifest.json` | `148` | `6ecb83c21ba34f544b2aa35c119d9201102426f84b860d8a42afbe8e46f8ccb2` |
| `w4_cwc_siliquant/lakefile.toml` | `156` | `6ba52b9f48fe83422ac91390afd1b80c7b4c09e8bd42270fcd881ba5dc5b4026` |
| `w4_cwc_siliquant/lean-toolchain` | `25` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `w4_cwc_siliquant/test_w4_cwc_siliquant.py` | `5,818` | `4aa6487d2dd4dd9ab7d64913fc3228d30f0004aef79b44daade5121af4ec98a6` |
| `w4_cwc_siliquant/w4_cwc_siliquant.py` | `15,476` | `aa8827c714f4fa2f98fb2a9bf4ad806e8e6d1632ad6369303b23cd659bc89c1c` |
| `w4_cwc_siliquant/w4_results.json` | `13,872` | `7af0dbc3721db44363505eb6b587d8b5972108462147a207059bc478dda6422b` |
| `w5_f4_holosphere/F4OctonionCert.lean` | `485,340` | `837c28f1c5722f6b2a32ef27b8cf9fe87388fabfe2c56eb5ecc2ad089c0cdb71` |
| `w5_f4_holosphere/VerifyAxioms.lean` | `5,305` | `a6478b023cce5fd062e9629b8e92eaa1bd782a46231a7b6088e68ce20e3b4240` |
| `w5_f4_holosphere/W5_DEVIN_RECEIPT.md` | `5,033` | `139ad7965dfa364e29f27bda683220aedd25734944e5753fa369654259a711ac` |
| `w5_f4_holosphere/lake-manifest.json` | `146` | `7efa572f146c7f5268853a824968169caf7bb5fbad2e335d848c4d107b684d54` |
| `w5_f4_holosphere/lakefile.toml` | `148` | `25697b2bb02345c0ed921e7a2e0b2d3d6ba3429b076206a15d928cb102e835b1` |
| `w5_f4_holosphere/lean-toolchain` | `25` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `w5_f4_holosphere/test_w5_f4_holosphere.py` | `5,813` | `46bf377b4993649539ba7a3a9ff83c598b4f3f53e464401c6968c0e1a0dec280` |
| `w5_f4_holosphere/w5_f4_holosphere.py` | `23,624` | `1e48ca80619e40feb47d170ff25225e5855573e7de37a7abb2b5a96a9b705605` |
| `w5_f4_holosphere/w5_results.json` | `17,724` | `904acce99bc89133d087649d9d294e2bc520b5c469c2b0d0e2e5a06bf00720db` |
| `w6_ssm_lambda0/SSMLambda0Cert.lean` | `35,008` | `47686e197e44a4597eb1148cd27ebb16986d360b0c8238ee26c63e195e1f735e` |
| `w6_ssm_lambda0/VerifyAxioms.lean` | `3,169` | `263e8ed731bf997ed5fa1745bc06188db87a71f2a1b49cb93ac7cd95d45eece2` |
| `w6_ssm_lambda0/W6_DEVIN_RECEIPT.md` | `4,925` | `5a06923bd910a369ae45aaea3efb2e22357d9e05715a0bdc4b6bbacaad8e00cd` |
| `w6_ssm_lambda0/lake-manifest.json` | `146` | `201127398c9286adacfb94495f7c9bc22a1d2fbe710e4370c4207a75b4690d59` |
| `w6_ssm_lambda0/lakefile.toml` | `148` | `e573e7ec65d2edf2f7b20720d499154fa38a787f2682bc861e9959509c1e2ad2` |
| `w6_ssm_lambda0/lean-toolchain` | `25` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `w6_ssm_lambda0/test_w6_ssm_lambda0.py` | `5,858` | `5967faeb34a03f4e3baee8a64c22c05bfc2b3ebcd12a1690ee7238606a824628` |
| `w6_ssm_lambda0/w6_results.json` | `12,277` | `3402e4fdf732a71a6691421da4308ea90cc46571a72ee12f21c86c9d772e2274` |
| `w6_ssm_lambda0/w6_ssm_lambda0.py` | `18,294` | `fa23947084b8de1340bd45c93142fdcde368119e09d05a85a54d647626d5fe62` |
