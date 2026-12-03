# Track S260 / EXP-Q128 — Arm 1 Stage 1 Report (`arm1_niven_engine`)

- **Overall Verdict:** `PASS`
- **Verification Scope:** `full_live_lean_and_oracle` (`axiom_verification_mode=live_lean`)
- **Lean Toolchain:** `leanprover/lean4:v4.36.0` (pure `Init`, `0` Mathlib, `packages: []`, `0` `[[require]]`)
- **Live Audited Public Declarations:** `702` / `702` (`100%` coverage across `8` modules)
- **Unique Axioms Observed:** `Quot.sound, propext` (`0` `Classical.choice`, `0` `sorryAx`, `0` `Lean.ofReduceBool`, `0` `Lean.ofReduceNat`, `0` `Lean.trustCompiler`; `52` zero-axiom decls)
- **Peer API Handoff:** Board `#5613` (frozen `arm1_niven_engine/Lean/` published to peer arms)

## 1. Kill-Gate Verdicts (`KG_1_1 .. KG_1_6`)

| Kill Gate | Status |
| --- | --- |
| `KG_1_1_pure_init_build_and_live_axioms` | `PASS` |
| `KG_1_2_universal_arccos_and_niven` | `PASS` |
| `KG_1_3_sqrt_ring_embeddings_quad_criterion_archimedes` | `PASS` |
| `KG_1_4_r5_eleven_rational_controls_and_negative_controls` | `PASS` |
| `KG_1_5_anchor_integrity_and_exact_oracle_rederivation` | `PASS` |
| `KG_1_6_hygiene_zero_bloat_and_api_handoff` | `PASS` |

## 2. Locked Read-Only Anchor Integrity

- `PREREG_Q128.md`: `sha256:7245a56504751509faf072ede9d0a05e3dc3f26168ab9fa6e1cf0c63dea0aedf`
- `SOURCE_ANCHOR_MANIFEST.json`: `sha256:42967a52d68f819d8090f57747740a7943a60c5944f6dedeb3b8a92df3afb369`
- Read-only Lean anchors verified on disk: `6` (`S259_ArmC`) + `6` (`S250`) + `2` manifests = `14` total (`mismatches=0`).

## 3. Pure-`Init` `TrigCReal` Library Manifest (`arm1_niven_engine/Lean/`)

| File | Lines | Bytes | Public Decls | SHA-256 |
| --- | ---: | ---: | ---: | --- |
| `lakefile.toml` | 7 | 138 | - | `cdfdc9e39acf38ae54567021d36e544a3f3a0abe82ecad3b9728de7900ff27cd` |
| `lake-manifest.json` | 6 | 141 | - | `c6de79659af436799de0dd841864572f7cb404aae2ace14eaf09d4ef16c55361` |
| `lean-toolchain` | 1 | 25 | - | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |
| `TrigCReal.lean` | 8 | 243 | - | `55fcf3d58945df4c1ab0a81813083ffa61b86a6e7eef4bf507e5ee6d51a55e19` |
| `VerifyAxioms.lean` | 730 | 30150 | - | `5d5c68a64a6222a8dca4c794fc89794cb00d757fd8fb620b2e6ce45992036366` |
| `TrigCReal/RatQ.lean` | 1369 | 55227 | 169 | `90dc7fead921178a0b87864f2cccff413428cd3e8efbd13cb36f80bbfd204fac` |
| `TrigCReal/ConstructiveReal.lean` | 1203 | 58396 | 103 | `f7ae32c2e3e298cd98e94fd2b64d88c677932e1eb3ecaa77006adf0ccbcb82d3` |
| `TrigCReal/TrigSeries.lean` | 2881 | 163532 | 100 | `b3e88281ab2e22e32c899634b2ae1a20773e391d1dea586f3815c5fd3b8182c4` |
| `TrigCReal/ChebyshevNiven.lean` | 1617 | 87365 | 44 | `e0ec1131aa64949166734e1ba558f9d037479c7420f72dae39c0e5039b6efc9e` |
| `TrigCReal/SqrtCReal.lean` | 1500 | 79994 | 78 | `76d409a88950c33dc4187642e181af124a9e05c538a25b61b95e67dbefc85037` |
| `TrigCReal/UniversalArccos.lean` | 2220 | 126033 | 61 | `fd76abc7aed9da2171cd4380044d17e2f8490624f75456e6b28f19a4efea899f` |
| `TrigCReal/AlgebraicBridge.lean` | 2144 | 114435 | 112 | `11c3d6223d22e9e77692147bfd62b6fe7dec30a4fe2ed40f4c78e8cd8ddb8e5a` |
| `TrigCReal/RationalControls.lean` | 579 | 28718 | 35 | `44905345e70b71859a30e8916a4c50a5ec165ba2fbbbaca71323f37b5ffa230c` |

## 4. Independent Exact `Fraction` & 80-Digit `Decimal` Cross-Checks

- **Archimedes Bracket (`223/71 < pi < 22/7`):** `passed=True` (`pi ≈ 3.141592653589793238462643383280`, `cosPartialQ(223/142, 12) > 0`: `True`, `cosPartialQ(11/7, 10) < 0`: `True`).
- **Universal Rational Cosine Samples (`6` tested):**

| `p/q` | Classification | `arccos(p/q)/pi` (20d) | `|cos(theta) - p/q| < 1e-65` |
| --- | --- | --- | --- |
| `1/3` | `IRRATIONAL_OVER_PI` | `0.39182655203060727017` | `True` |
| `3/5` | `IRRATIONAL_OVER_PI` | `0.29516723530086654835` | `True` |
| `-2/7` | `IRRATIONAL_OVER_PI` | `0.59223083110566796655` | `True` |
| `5/11` | `IRRATIONAL_OVER_PI` | `0.34980171228104284005` | `True` |
| `-3/4` | `IRRATIONAL_OVER_PI` | `0.76994654383738411479` | `True` |
| `7/13` | `IRRATIONAL_OVER_PI` | `0.31900572003997710870` | `True` |

- **Squared Rational Cosine Samples (`5` tested):**

| `4 cos^2(theta)` | Classification | `theta/pi` (20d) | Residual `< 1e-65` |
| --- | --- | --- | --- |
| `8/3` | `IRRATIONAL_OVER_PI` | `0.19591327601530363509` | `True` |
| `8/5` | `IRRATIONAL_OVER_PI` | `0.28204710842448746581` | `True` |
| `8/7` | `IRRATIONAL_OVER_PI` | `0.32049148201431195143` | `True` |
| `1/3` | `IRRATIONAL_OVER_PI` | `0.40678525066133134641` | `True` |
| `5/4` | `IRRATIONAL_OVER_PI` | `0.31117864676956156267` | `True` |

- **Quadratic-Algebraic Cosine Samples (`5` tested):**

| Target | Ring | `(d, a, b, q)` | Mode | Norm | Galois Conj (12d) | `psi/pi` (20d) | Residual `< 1e-65` |
| --- | --- | --- | --- | ---: | --- | --- | --- |
| `F4_double_angle` | `ZSqrtD` | `(2, -1, 2, 2)` | `norm_obstruction` | `-7` | `-1.914213562373` | `0.34888572011021158011` | `True` |
| `H3_double_angle` | `ZSqrtD` | `(5, 0, 2, 3)` | `norm_obstruction` | `-20` | `-1.490711985000` | `0.23227952719876998925` | `True` |
| `V120_double_angle` | `ZPhi` | `(5, -2, 3, 2)` | `zphi_norm_obstruction` | `-11` | `-1.927050983125` | `0.24709728992183291044` | `True` |
| `V600_double_angle` | `ZPhi` | `(5, -1, 3, 2)` | `zphi_norm_obstruction` | `-11` | `-1.427050983125` | `0.08623604341150042290` | `True` |
| `monicDeg2Witness_galois_escape` | `ZSqrtD` | `(2, -1, 1, 1)` | `galois_escape` | `-1` | `-2.414213562373` | `0.43359524505165580059` | `True` |

## 5. Domain-Valid R5 Controls & Hygiene

- **11 Constructive `CReal` Exact Rational Controls (`all_eleven_rational_controls`):** all `11/11` machine-proved on `CReal` with explicit `IsRealPiRational` witnesses and verified to `< 1e-65` in 80-digit `Decimal`.
- **Control A (Out-of-Range `p/q` Rejection):** `passed=True` (`5/5` invalid inputs `(1,1), (-1,1), (3,2), (-5,3), (1,0)` rejected; `(1,3)` accepted).
- **Control B (Rational-Angle Zero False Positives):** `passed=True` (`16` rational cases tested, `false_positives=0`).
- **Control C (Tampered Source Anchor Rejection):** `passed=True` (`detected_mismatches=1`).
- **Control D (Tampered Axiom Audit Rejection):** `passed=True` (`4/4` synthetic injections rejected by live parser).
- **Hygiene Counters:** `weights=0`, `elf=0`, `pyc=0`, `crlf=0`, `symlinks=0`, `lake_dirs=0`, `home_leaks=0`, `bare_asserts=0`.

## 6. Key Architecture Note (`CReal.le` Kernel Normalization)

- `TrigCReal/ConstructiveReal.lean` wraps `CReal.le` in a 1-field `structure le (x y : CReal) : Prop where raw : leRaw x y` (preserving `x ≤ y` syntax and `{propext, Quot.sound}` axioms) so Lean kernel `whnf` never unfolds `CReal.le` into deep `RegReal` approximation towers on inequalities involving `piCReal`, `sqrtCReal`, or `phiCReal`.
