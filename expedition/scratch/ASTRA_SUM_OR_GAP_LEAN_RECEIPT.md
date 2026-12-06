# Receipt: `EXP-DEC05-MATH-1` (`EV=42/1`) — Clean-Room Pure-`Init` Lean `4.36.0` Certificates (`SumOrGap.lean` & `UlasStern18.lean`)

- **Worker / Board Ref:** `astra-sumorgap-lean` (`#6949`)
- **Date (UTC):** `2026-12-06`
- **Verdict:** **`STAGE1_VERIFIED_CLEANROOM`** (`KG-1` PASS, `KG-2` PASS, `aletheia audit-check` PASS)
- **Regime:** Strict `H4` (0-Claude), `$0.00` spend, CPU-only, peak Python RSS `16.75 MiB` (`< 500 MiB`), `PYCACHE=0`, `0 .lake/`, zero external Lean deps, zero reads from `license: null` repos (`kolinhuang0427/open-math-results`).
- **Devin `fusion` Usage (`fusion-gpt-6-2-astra-high-sidekick-swe-2-1-medium`, `0` Claude):** Authored `UlasStern18.lean` Part 1 (lines 1–433), `SumOrGap.lean` Section 1 (`Mat`, `kron`, `IsK22Free`, `Rect`, `IsRectPartition`, `HasSumRankLe`, `rank_sum_id_kron_{upper,lower}`), and `SumOrGap.lean` Section 5.1 (`SumCircuit`, `pathCount`, `pathCount_unfold`, `pathCount_ge_mul`, `pathCount_ge_edge`, `ComputesSum`). Remaining sections, WalkSAT 24-rectangle witness discovery (`|P|+|Q|=154`), axiom purification, exhaustive `VerifyAxioms.lean` + coverage gate, and independent pure-Python checkers authored clean-room and verified on host.

## 1. Pure-`Init` Lean `4.36.0` & `leanchecker --fresh` Gate (`KG-1` PASS)
- **Toolchain:** `leanprover/lean4:v4.36.0` (`0` Mathlib / external imports; `lake build` `10` jobs `RC=0`, `0` warnings).
- **Theorems Audited (`331/331` public, `0` private, `100%` covered in `VerifyAxioms.lean` & `axioms.log`):**
  - `SumOrGap.lean` (`4,797` L): **`204/204`** (`20 []`, `62 [propext]`, `122 [propext, Quot.sound]`, **`0` `Classical.choice` / `sorryAx` / `Lean.ofReduceBool`**) — **`leanchecker --fresh SumOrGap RC=0`**.
  - `UlasStern18.lean` (`1,300` L): **`127/127`** (`7 []`, `56 [propext]`, `64 [propext, Quot.sound]`, **`0` `Classical.choice` / `sorryAx` / `Lean.ofReduceBool`**) — **`leanchecker --fresh UlasStern18 RC=0`**.
  - `VerifyAxioms.lean` (`339` L, `331` `#print axioms`) — **`leanchecker --fresh VerifyAxioms RC=0`**.

## 2. Key Certified Mathematical Bounds (Law-4 Tagged)
- **Target A (`SumOrGap.lean` — `N0` clean-room disproof of Find et al. `arXiv:1304.0513` Q1 + `N1` sharper `|P|+|Q|=154` 24-rect witness):**
  - Watson `5 x 5` `watsonB` (`15` ones, `det4 watsonTLeft4 = 2`, `IsK22Free watsonT`): exact `rank_SUM(B) = 5` (`watsonB_rank_sum_ge_5`, `watsonB_rank_sum_le_5`) via universal fraction-free Gaussian elimination.
  - Clean-room 24-rectangle disjoint partition of `B ⊗ B` (`225` ones): **`|P| = 89`, `|Q| = 65`, `|P|+|Q| = 154 < 157`** (`watsonBB_partition24`, `watsonBB_PQ_sum`, `watsonBB_rank_sum_le_24`).
  - Universal `PG(2, q)` (`pg2Mat_k22_free`, `pg2Mat_weight = (q+1)(q^2+q+1)`) + constructive `cylinder_cut_lower_bound` + `threeLayerDAG` + `blockDiagCircuit` certify strict separation for **all primes `q >= 154`** (smallest prime `q = 157`, `N = 24,807`, `5N = 124,035`, `|H_157| = 3,919,506`, ratio `1973/1975 -> 24/25`):
    - **Unequal `(B, A_157)` (`find_q1_q157_unequal_certified`):** `UB = 97,888,422 < 97,962,843 (ref 157) < LB = 97,987,650`, exact gap **`99,228` (`4N`)** (strictly implying `24,807 = 1N`).
    - **Equal `(I_N ⊗ B, A_157)` (`find_q1_q157_equal_certified`):** `rank_SUM = 124,035`, `UB = 2,428,318,084,554 < 2,430,164,246,301 (ref 157) < LB = 2,430,779,633,550`, exact gap **`2,461,548,996` (`4N^2`)** (strictly implying `615,387,249 = 1N^2`).
  - Sharpness & squeeze: `crossover_sharp_154`, `crossover_sharp_157`, `asymptotic_squeeze_24_25`. Scope: strict cancellation-free `SUM` DAGs, prime `q`; main `gap_{SUM/OR}(n) = n^{1-o(1)}` remains open.
- **Target B (`UlasStern18.lean` — `N0` clean-room refutation of Ulas `arXiv:1909.10844` Conj. 4.2 monotonicity at `k = 18`):**
  - Exact 2x2 bit-run transfer matrices + 7-stage closed form (`sternB_ulasIdx_closed`) + exact rational quadratics at `tA = -4/5 < tB = -2/3` + constructive tail dominance (`n >= 12`, limiting gap `27859681043284508/6568408355712890625`) + 8 finite checks (`n = 4..11`) prove `ulas_k18_nonmonotone_all_ge_4` (`∀ n >= 4, B_{p_{18,n}}(-2/3) < B_{p_{18,n}}(-4/5)`), `ulas_k18_not_eventually_increasing`, `ulas_k18_n2_witness`, and sharp onset `ulas_k18_n3_sharp_threshold` (`B(-4/5) < B(-2/3)` at `n = 3`). Scope: monotonicity refutation; real-root counting part 1 out of scope.

## 3. Independent Pure-Python `3x -I` Parity, `18/18` R5, & `audit-check` PASS (`KG-2`)
- `verify_sum_or_gap.py`: `3x -I` bit-exact (`sha256:67c3220b3cdd1fe875c283039965d1a98c3e725d13dcce89d6f421697b85d71f`), `0` bare asserts, `0 B` stderr, `16.45 MiB` RSS, **`8/8` R5 caught**.
- `verify_ulas_stern18.py`: `3x -I` bit-exact (`sha256:c308347da0cb3183e1aba5ef02f3409a8131c525ddcb53225443a51ed4e00be7`), `0` bare asserts, `0 B` stderr, `16.75 MiB` RSS, **`6/6` R5 caught**.
- `verify_lean_axioms_coverage.py`: `3x -I` bit-exact (`sha256:7ed375922d914d0d77bdb82bcc354863544a1ad19372be29c064f85f8aedab54`), `0` bare asserts, `0 B` stderr, `15.28 MiB` RSS, **`4/4` R5 caught** (`331/331` coverage, `0` disallowed axioms).
- `aletheia audit-check` (`--scripts` 3/3, `--lean-audit --allow-project-import SumOrGap --allow-project-import UlasStern18`, `--safety-scan --include-host-hygiene --strict-ancestors`): **`PASS`** (`12/12` files, `0` leaks, `0` safety/path/lean findings, `PYCACHE=0`).

## 4. Study Artifact Manifest (`$HOME/Projects/expedition/studies/dec05-sum-or-gap-lean/`)
| File | SHA-256 |
|---|---|
| `lean-toolchain` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `lakefile.toml` | `3cfd8933275e1783f5d2effb0f31e8aa7a8616ea6aeb2f8705079ea3aeaccae8` |
| `lake-manifest.json` | `bba5bf67ce7cd51f8bf4450509066fff4c8f9815518eaf96e2ba2b0956e252d2` |
| `SumOrGap.lean` | `73d7acb0900a07a6705ca22de03c0250df44a5236099530d479a3377377ec070` |
| `UlasStern18.lean` | `842baba3ceaf32b8d6b85536129adb27ee71366dcd8ff18bd1d0caf416bb1b81` |
| `VerifyAxioms.lean` | `a9bd8ab8f7153f0f032fbc64014c3551111bcc8a895f773a82aa68462b4a9359` |
| `axioms.log` | `c3eeee6e2d0d5c2395136a3c385ed19ddbfa3b0b14288a1d2d606cc1e6359a8b` |
| `verify_sum_or_gap.py` | `365b8353ffc28446b68bac27180b79763d0f1315ea233dba17dc751e02a7305f` |
| `verify_ulas_stern18.py` | `bb9b2bb9ec9bf653d7f3fd5889fd14ed9a84934a0b044bbaa5b4bee7c3052642` |
| `verify_lean_axioms_coverage.py` | `19ec68d7df3c3463faef3b7735923e863f090fced8fb3c7ff006c8794a32ca6a` |
| `STAGE1_VERDICT.json` | `d3d28219e5c40920ea7d8f706a5622a4f0e61cc4c05f4f989e7a718a23fd0d1c` |
| `STAGE1_REPORT.md` | `6451bb9e0ef11ac3c8cc8428bc4f8e8778a45e73f716d71cbf57af28f67ede10` |
