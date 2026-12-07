# Track S260 / EXP-Q128 — Arm 3 Stage-1 Report (`S249` Unconditional `TrigCReal` Upgrade & Complete Non-ADE Coxeter Classification)

- **Overall Verdict:** `PASS`
- **Verification Mode:** `live_lean` (`axiom_verification_mode`: `live_lean`)
- **Novelty Accounting (`Law 4`):** `N0`
- **Toolchain:** `leanprover/lean4:v4.36.0` (pure-`Init`, `packages: []`, `0` `[[require]]`, `0` `.lake/` in `expedition/`)

## 1. Kill-Gate Matrix (`KG_3_1 .. KG_3_6`)

| Gate | Verdict | Scope | Summary |
|---|---|---|---|
| `KG_3_1` | **PASS** | `in_script` | Isolated pure-Init build + live VerifyAxioms (255 decls, axioms=['Quot.sound', 'propext'], disallowed=0) |
| `KG_3_2` | **PASS** | `in_script` | All 59 unconditional + 1 explicit-geom-hyp S249 theorems upgraded 1-to-1 to CReal |
| `KG_3_3` | **PASS** | `in_script` | Complete non-ADE Coxeter classification (I_2(m)/G_2, B_n/C_n, F_4, H_3, H_4; 102 new Lean theorems + 80-digit oracle) |
| `KG_3_4` | **PASS** | `in_script` | 100% 1-to-1 ledger over all 203 S249 audited public declarations (strict Law-4 partition) |
| `KG_3_5` | **PASS** | `in_script` | All on-disk anchor SHAs verified; R5 controls 7/7 PASS |
| `KG_3_6` | **PASS** | `in_script` | Hygiene PASS (ELF=0, pyc/weights=0, CRLF=0, leaks=0, .lake=0) |

## 2. Law-4 Honest Partition of `S249` (`203` Audited Public Declarations)

- `DIRECTLY_UPGRADED_TO_UNCONDITIONAL_CREAL`: **59**
- `PARTIALLY_UPGRADED_EXPLICIT_GEOM_HYP`: **1** (`PiDichotomy.Leech.leech_conditional_spherical_pi_defect` — Niven interval upgraded unconditionally to `CReal`; spherical 11-design & facet-rationality hypotheses preserved explicitly)
- `ALREADY_UNCONDITIONAL_ALGEBRAIC`: **143** (pure algebra/combinatorics/Cartan-inverse certificates with no angle-bridge gap, never mislabeled as upgraded)
- `NEW_UNIVERSAL_OR_NONADE_THEOREM`: **102** (tracked separately; zero count conflation)

## 3. Complete Non-ADE Finite Coxeter Classification & Law-4 `H_3` Correction

- **`I_2(m)` (`m >= 3`) & `G_2 = I_2(6)`:** Class I (`alpha_nn = pi/m`, `theta_cov = pi/(2m)`; `G_2` `4 cos^2(pi/12) = 2 + sqrt 3`, 80-digit err `1.00e-79`).
- **`B_n = C_n` (`n >= 2`, `2 n^2` normalized roots):** Packing `pi/4`; exact Weyl-chamber global Voronoi optimality proved constructively (`n = 2 -> 4 cos^2 = 2 + sqrt 2`, `n >= 3 -> 4 cos^2 = 8/n`, strictly beating the short-long bisector via `7 n^2 - 24 n + 16 > 0`) => **Class I iff `n in {2, 4, 8}`**, **Class II** for all other `n >= 3`.
- **`F_4` (`48` normalized roots = `D_4 U D_4^*`):** Packing `pi/4`; exact Weyl-chamber global Voronoi optimality proved constructively at `y = (1, sqrt 2 - 1, sqrt 2 - 1, 3 - 2 sqrt 2)` (4 touching roots, `cos(theta_cov) = (2 + sqrt 2)/4`, `4 cos^2 = (3 + 2 sqrt 2)/2`, `2 cos(2 theta_cov) = (-1 + 2 sqrt 2)/2`, minpoly `4 y^2 + 4 y - 7 = 0`, norm `-7` coprime to `2`, err `3.00e-80`) => **Unconditional Class II** (Class I union Class I -> Class II!).
- **`H_3` (`30` normalized roots = icosidodecahedron, Law-4 Preregistration Correction):** Exact 30-root enumeration and fundamental Schwarz-cone optimality prove **Unconditional Class II** (`alpha_nn = pi/5`), AND correct the preregistration's swapped hole identification:
  - **True global deep hole (12 pentagonal faces, 5 touching roots):** `cos(theta_pent) = phi / sqrt(2 + phi)` (`31.717 deg`), `4 cos^2 = (8 + 4 phi) / 5`, `4 cos^2(2 theta_pent) = 4 / 5`, minpoly `5 u^2 - 20 u + 16 = 0` (err `2.00e-79`) => **unconditionally pi-irrational**.
  - **Shallow hole (20 triangular faces, 3 touching roots):** `cos(theta_tri) = phi / sqrt 3` (`20.905 deg`), `4 cos^2 = (4 + 4 phi) / 3`, minpoly `9 u^2 - 36 u + 16 = 0`, norm `+16` coprime to `3` (err `1.00e-79`) => **also unconditionally pi-irrational**.
  - **Edge midpoint saddle (60 edges, 2 touching roots):** `theta_edge = pi / 10` (`18.000 deg`, `4 cos^2 = 2 + phi`, rational). Strict ordering: `theta_edge < theta_tri < theta_pent = theta_cov(H_3)`.
- **`H_4` (`120` normalized roots = 600-cell `V_120`):** Packing `alpha_nn = pi/5` (half-angle `theta_pack = pi/10`), covering `4 cos^2 = (2 + 3 phi) / 2` (`4 u^2 - 14 u + 1 = 0`, err `2.00e-78`) => **Unconditional Class II**, completing 100% of irreducible finite Coxeter groups.

## 4. Pinned Read-Only & Cross-Arm SHA-256 Anchors

- `PREREG_Q128.md`: `7245a56504751509faf072ede9d0a05e3dc3f26168ab9fa6e1cf0c63dea0aedf`
- `SOURCE_ANCHOR_MANIFEST.json`: `42967a52d68f819d8090f57747740a7943a60c5944f6dedeb3b8a92df3afb369`
- `THEOREM_UPGRADE_LEDGER_S249.json`: `364b3530cebabc3f48943c90c0d0f75a83c455d9346a47fe41cb84d9a7136afc`
- Sealed read-only `S249` `.lean` files verified: `7/7`
- Pinned `arm1_niven_engine/Lean/` `.lean` files verified: `10`

## 5. R5 Controls Summary

- `classI_positive_witnesses_10`: `PASS`
- `perturbed_f4_minpoly_rejected`: `PASS`
- `perturbed_h3_minpoly_rejected`: `PASS`
- `tampered_ledger_sha_rejected`: `PASS`
- `missing_ledger_row_rejected`: `PASS`
- `inflated_ledger_status_rejected`: `PASS`
- `disallowed_axiom_injection_rejected`: `PASS`
