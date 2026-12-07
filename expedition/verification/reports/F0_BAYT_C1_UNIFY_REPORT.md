# Foundation-0 Exact-Operator Science (`C1` + `C2`) & `bayt-al-hikma` Pure-`Init` Resonance Dossier

- **Date:** `2026-12-03`
- **Mission:** `f0-bayt-c1-unify` (CPU / Pure-`Init` Lean `4.36.0` / Exact-$\mathbb{Q}$ only; `CUDA_VISIBLE_DEVICES=""`; `0` GPU loads; `0` public `Foundation-0/*` writes under strict `SOP-11` / `SOP-14` public-repo gate)
- **Law-4 Novelty Tier:** **`N1`** (formal exact-operator unification, sharp algebraic obstructions, and live full-environment axiom tomography; zero fabricated breakthroughs)
- **Source Weave Grounded:** `$HOME/Projects/expedition/scratch/GLOBAL_CROSS_REPO_WEAVE_HY4.md` (`Seed Bridge 3`, `Convergence C1`, `Convergence C2`, `Section 3.1 / 3.3 / 3.4`)
- **Verified Study Bundle:** `$HOME/Projects/expedition/studies/f0_bayt_c1_unify/` (`15` artifacts + `SHA256SUMS`, `audit-check` `0` findings)
- **Canonical Verdict:** `PASS` (`STAGE1_VERDICT.json` `sha256: 4b3c4cc1209f94acd67a1c49791d06a6b34b7554cb9d491eeea3fdee0cb7e380`, `payload_sha256: 27f93434b50fda9cc9659c00b6ff93ebed5154310d0e2bddaec77816a5cc15c5`)

---

## 1. Audited Local Anchor Commit Pins (Read-Only)

| Repository | Local `HEAD` | Public Gate (`isPrivate`) | Role in Study |
|---|---:|---|---|
| `Foundation-0/bayt-al-hikma` | `a66b43d1f897` | Public (`false`, RO) | Live 4-package Pure-`Init` tomography (`94` public / `1,138` full-env constants) + C1/C2 anchors (`Topic1FrickeCayley.lean`, `Topic2ValveKhipu.lean`, `HeritageExactOperators.lean`, `ClassicalHeritageAtlas.lean`) |
| `Foundation-0/continuum` | `1c9a9efa068b` | Public (`false`, RO) | `PTKrein.lean` & `ShiftSequenceOperator.lean` anchors + Section 3.4 `RatQ` audit |
| `Foundation-0/incentre-lattices` | `33ff6da0c52b` | Public (`false`, RO) | Public-repo privacy gate & exact-operator context |
| `Foundation-0/fractals` | `f6cb822d9ac5` | Public (`false`, RO) | Public-repo privacy gate & C2 operator context |
| `Moissanite-Labs/holosphere` | `7d5ab7fd6ae7` | Public (`false`, RO) | `HoloSphereSpinorBarrington.lean` (`p47`/`p48`) & `HoloSphereCrossSpineBridges.lean` (`BRIDGE_12` `G_3 = diag(3,1,1)`) |
| `Moissanite-Labs/transverse-interp` | `e8dc896e54bd` | Public (`false`, RO) | `KroneckerWalshSpectral.lean` & `FieldQ.lean` Section 3.4 anchor |
| `Foundation-0/wc-spec` | `b16cec8223d5` | Private (`true`, RO) | Lean `4.36.0` `grind`/`omega` Choice-contagion reference |
| `Foundation-0/wc-opti` | `179ae598875e` | Private (`true`, RO) | Pure-`Init` `U_64` / `H_16` spectral reference |

---

## 2. Formally Verified Zero-Axiom (`[]`) Pure-`Init` Lean `4.36.0` Library (`F0BaytC1Unify`)

Built with `leanprover/lean4:v4.36.0`, `packages = []`, zero `leanOptions`, and zero forbidden tokens:

- **Kernel Verification:** `lake build` (`RC=0`), `lake env lean -DwarningAsError=true VerifyAxioms.lean` (`RC=0`), `lake env leanchecker --fresh F0BaytC1Unify` (`RC=0`), and `lake env leanchecker --fresh VerifyAxioms` (`RC=0`).
- **Axiom Footprint:** **`107 / 107`** public theorems report **`does not depend on any axioms`** (`[]` — literally `0` `Classical.choice`, `0` `propext`, `0` `Quot.sound`, `0` `sorryAx`, `0` `native_decide`/`Lean.ofReduceBool`):
  1. `IntRingNorm.lean` (**`45`** theorems): Clean-room `0`-axiom `Int` commutative ring, order, and sparse multivariate polynomial reflection normalizer (`zNorm`, `zEvalPoly_zNorm`, `zpoly_eq_of_znorm_eq`) bypassing Lean `4.36.0` `Init.Int.*` `[propext]` leaks.
  2. `C1Bridge.lean` (**`26`** theorems): Typed bijection $\Phi : \mathrm{Quat4Z} \leftrightarrow \mathrm{QuatZ}$ (`c1_phi_*`), universal commutator defect `c1_comm_w_universal` ($\mathrm{comm}_w(A,B) = \|A\|^2\|B\|^2 - 2\|\vec{a}\times\vec{b}\|^2$), Hurwitz norm composition, Fricke-Cayley Lagrange bridge, unit `SU(2)` reduction, 4-term associative holonomy scan, `SO(3)` trace & Frobenius bridges, `2x2` Gaussian-integer Krein inner-product conservation / eigen-pairing / broken-PT null-norm, `3x3` non-scalar `G_3 = diag(3,1,1)` vs. `I_3` `UL`/`LU` split (`n_- = 1` vs `2`), tetrahedral $\mathbb{Z}_2$ Bianchi (`64/64`), plus 4 sharp obstructions (`c1_nonunit_scale_obstruction`, `c1_split_gl2_nonpos_obstruction` + minimal witness `-1156 < 0`, `c1_obtuse_cayley_sign_flip`, `c1_abelian_commutator_vanishes`).
  3. `C2Bridge.lean` (**`24`** theorems): Arbitrary-length `List Int` unilateral shift adjointness / right-shift isometry / left-shift contraction / left-inverse + non-unitarity obstruction (`R(L[1,2,3]) = [0,2,3] ≠ [1,2,3]`), Al-Tusi spherical rotation norm invariance & adjointness + spherical hippopede curvature obstruction, 4-point real DFT Parseval, 4D & 16D Walsh-Hadamard self-adjoint involution & Parseval, universal 6×6 Flux-Helicity projector algebra (`P_0 + P_+ + P_- = I_6`, self-adjoint, idempotent, pairwise orthogonal, weighted Parseval via BAC-CAB) over all Pythagorean quadruples $k_x^2 + k_y^2 + k_z^2 = d^2$, plus sharp non-symmetric skew-Hadamard ($U^\top U = 4I,\, U \neq U^\top,\, (U^2)_{00} = -2 \neq 4$) and non-Pythagorean $k=(1,1,1)$ obstructions.
  4. `BaytResonance.lean` (**`12`** theorems): Zero-axiom `TAU`-ladder (`s3_tau_cliff_gap` $\ge 600$, `s3_tau_score_antitone`, `s3_statement_invariance_soundness`, `s3_zero_elevation_gain`), zero-axiom elevations of 7 flagship `bayt-al-hikma` theorems (including `bayt_totalVariation_nonneg_zero` eliminating the upstream `Classical.choice` leak), and `bayt_corpus_tomography_accounting`.

---

## 3. Seed Bridge 3 — Live Axiom Tomography & Staged Remediation for `Foundation-0/bayt-al-hikma`

### 3.1 Live 4-Package Census (`a66b43d1f897`, Lean `4.36.0`)

| Package (`Root Module`) | Build / `leanchecker` | Public (`[]` / `[p]` / `[p,Q]` / Choice) | Private | Full-Env Constants | Live Choice Leaks | Patched Full-Env (`CHOICE_LEAKS`) |
|---|---:|---|---:|---:|---:|---|
| `heritage-corpus-atlas` (`ClassicalHeritageAtlas`) | `0 / 0` | `17` (`3 / 0 / 14 / 0`) | `1` | `114` | `0` (missing `VerifyAxioms.lean`) | `114` (`0`, `VerifyAxioms.lean` added) |
| `heritage-exact-operators` (`HeritageExactOperators`) | `0 / 0` | `20` (`1 / 0 / 19 / 0`) | `3` | `169` | `0` (missing `VerifyAxioms.lean`) | `169` (`0`, `VerifyAxioms.lean` added) |
| `raw-arabic-scientific-mesh` (`RawArabicHigherOrderMesh`) | `0 / 0` | `21` (`5 / 5 / 11 / 0`) | `0` | `44` | `0` (missing `VerifyAxioms.lean`) | `44` (`0`, `VerifyAxioms.lean` added) |
| `socratic-operator-seminar` (`S150Pilot1Theorems`) | `0 / 0` | `36` (`4 / 11 / 21 / 0`) | `23` | `811` | **`2` LIVE LEAKS** (`Topic2ValveKhipu.lean:132`) | **`810` (`0`, leaks eliminated `2 -> 0`)** |
| **Total** | **4/4** | **`94` (`13 / 16 / 65 / 0`)** | **`27`** | **`1,138`** | **`2` live private leaks + `3/4` missing harness** | **`1,137` (`0` Choice, `4/4` `VerifyAxioms`)** |

- **Honest Law-4 Disclosure:** Upstream `bayt-al-hikma` had **`0/94` public** `Classical.choice` leaks (`61/65` `[propext, Quot.sound]` stem from `omega`; `7` `[propext]` from `poly_eq_of_norm_eq`, `5` from `Init.Int.*`, `2` from `simp`). The **2 live `Classical.choice` leaks** (`totalVariation_nonneg` and `totalVariation_nonneg._f` at `Topic2ValveKhipu.lean:132`) were hidden inside a `private theorem` unreached by upstream `AxiomAudit.lean`.
- **Staged Patch (`patches/bayt_al_hikma_pure_init_upgrade.patch`, held locally for blinded R1 audit — `0` remote pushes):** Replaces the 2-element lookahead recursion + `simp [totalVariation]` with structural `induction xs` + `cases rest` + `change ...; omega` and adds `VerifyAxioms.lean` to all 3 uncovered packages. Verified `git apply --check` clean against `a66b43d1f897` and live-built across all 4 packages (`build=0, leanchecker --fresh=0, VerifyAxioms -DwarningAsError=0, full-env CHOICE_LEAKS=0, BAD_OTHER=0`).
- **6 Live Choice-Contagion Stress Probes & 4 Lean `4.36.0` Discoveries:** Live-verified on `bayt-al-hikma` targets: `grind` (`[p,C,Q]`), unsplit `omega` on `∧` (`[p,C,Q]`), `constructor <;> omega` (`[]`), `BEq Int` with `rfl` (`[p,C,Q]` statement-level leak!), `Int.decEq` (`[]`), and `native_decide` (`._native.native_decide.ax_1_1`). Also documented `Init.Int.*` `[propext]` contagion, multi-column lookahead `WellFounded.fix`, wildcard matcher `[propext]`, and Section 3.4's **`15+`** duplicated `RatQ`/`FieldQ`/`QRat` files across `expedition/` (sidestepped via cleared-denominator `IntRingNorm.lean`).

---

## 4. Exact-$\mathbb{Q}$ Oracle, R5 Controls, Mutation & Hygiene Verification

- **Exact-$\mathbb{Q}$ Oracle (`oracle.py` & `test_oracle.py`):** AST-verified `floats=0`, `float_names=0`, `ast.Div=0`, `asserts=0`. Verifies **`390,625 / 390,625`** C1 pairs (`[-2, 2]^8`, `0` mismatches), `SU(2)` rational witness (`97/225`, `so3 = 329728/50625`), `64/64` $\mathbb{Z}_2$ Bianchi, `2x2` & `3x3` Krein, `4` shift identities, `3` Tusi triples, `200/200` DFT4 vectors, `16/16` Walsh characters, and `8/8` Pythagorean `6x6` Flux-Helicity wavevectors.
- **Deterministic `3x -I` Parity:** Bit-identical across `-I -B`, `-I -O -B`, and `-I -B -W error`:
  - `test_oracle.py`: `9/9` tests OK (`0.103s`).
  - `oracle.py --test` (`12/12` real R5 falsification controls caught, `0` self-throws): `sha256: ae1bd55daf7fcbe00a1bb97aba23d704245a5bf85ac86ccb6f72a708c74aaa32`.
  - `oracle.py` (static): `sha256: 1988171531504c39b1b9d9d9a4f1c055ffddc0de6ad326704209e322002fb852`.
  - `oracle.py --live-lean --check` (isolated live Lean `4.36.0` build + `VerifyAxioms` + `leanchecker --fresh` parity): exact bit-identical match to `STAGE1_VERDICT.json` (`4b3c4cc1209f94acd67a1c49791d06a6b34b7554cb9d491eeea3fdee0cb7e380`).
- **Mutation Testing (`aletheia mutate`):** **`157 / 157` (`100.0%` kill rate, `0` survivors, `truncated: False`)** on both default and `--guards require`.
- **Aletheia `audit-check`:** `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/studies/f0_bayt_c1_unify --scripts oracle.py test_oracle.py --lean-audit --allow-project-import F0BaytC1Unify --safety-scan --include-host-hygiene --strict-ancestors` -> **`status=PASS` (`0` findings**, `16` files scanned, `r4=2/2`, `lean=6/6`, `PYCACHE=0`, `CRLF=0`, `ELF=0`, `leak_count=0`).

---

## 5. Study Artifact SHA-256 Manifest (`studies/f0_bayt_c1_unify/SHA256SUMS`)

- **`SHA256SUMS` self SHA-256:** `9c34a460929ab35811ad77a7fdd8217dbb5e33586dac8c77921c02adbed27994` (`15/15 OK`)

| File | SHA-256 |
|---|---|
| `README.md` | `3c28983f42affe4d05ef280803f7bc642c93172af92628b6b3e4027ee7000bf6` |
| `STAGE1_REPORT.md` | `5ab4640f39d8861432b886be1c9d38c926e6c39bc66a14ede994f0d3808da467` |
| `STAGE1_VERDICT.json` | `4b3c4cc1209f94acd67a1c49791d06a6b34b7554cb9d491eeea3fdee0cb7e380` |
| `lean/F0BaytC1Unify.lean` | `51f7e63ec45cec630510d4a8a8263d174febc93ddf02383e8e4e6ba0316c3cec` |
| `lean/F0BaytC1Unify/BaytResonance.lean` | `215080166beb156736b59495583e246abf4a3d739229c6bdde32a594b8febcde` |
| `lean/F0BaytC1Unify/C1Bridge.lean` | `84ac9e339fe38ded11fab82bc86d82c5217651f042399d0d01adb3ed294c804c` |
| `lean/F0BaytC1Unify/C2Bridge.lean` | `db6b1b71e1b0c968a813babf4e7309530d9bd5814400df7c5454bf6bfdb40fa3` |
| `lean/F0BaytC1Unify/IntRingNorm.lean` | `69b03f0d16020c709f11fab7e10501ed87b729acca6e752c9972ca7229325b4d` |
| `lean/VerifyAxioms.lean` | `075acff62d64714e882573124c451b42e407439d7b833640e2bc714ebf94b3b1` |
| `lean/lake-manifest.json` | `bba5bf67ce7cd51f8bf4450509066fff4c8f9815518eaf96e2ba2b0956e252d2` |
| `lean/lakefile.toml` | `cc9d569ee7f05a21c99a08a9ab732f00f7d860c92a89c5737d8edd5c71977e70` |
| `lean/lean-toolchain` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `oracle.py` | `d8046963ddaac1cd4e2dbbb7a2ae99d51896c74f643997d64bbefe72d793742c` |
| `patches/bayt_al_hikma_pure_init_upgrade.patch` | `c48bec3556cc0fdca9baafce3b50994b4e71db2883312f2dca19967e5fe47ad0` |
| `test_oracle.py` | `c74e98b416a7c8e5a4e249cdde7cc9d1f315d9999701553118579ff719809e9d` |
