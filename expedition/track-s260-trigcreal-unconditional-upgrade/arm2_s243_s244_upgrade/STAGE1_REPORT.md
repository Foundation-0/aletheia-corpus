# Track S260 / EXP-Q128 — Arm 2 Stage-1 Verification Report

## 1. Executive Verdict & Law-4 Scope

- **Track / Experiment / Arm:** `Track S260` / `EXP-Q128` / `arm2_s243_s244_upgrade`
- **Overall Stage-1 Verdict:** `PASS` (`KG_2_1..KG_2_6` all PASS)
- **Novelty Classification:** `N0` (Stage-1 unconditional pure-Init constructive formalization upgrade; zero novelty inflation)
- **Axiom Verification Mode:** `LIVE_LEAN_PRINT_AXIOMS`
- **Gate Verification Scope:** `FULL_LIVE_ISOLATED_BUILD_AND_AXIOMS`

### Honest Law-4 Theorem Upgrade Partition (`467` Audited Source Declarations)

| Source Track | Audited Public Decls | `DIRECTLY_UPGRADED_TO_UNCONDITIONAL_CREAL` | `ALREADY_UNCONDITIONAL_ALGEBRAIC` |
| :--- | ---: | ---: | ---: |
| `S243` (`SchurSteklov`) | 230 | 28 | 202 |
| `S244` (`LatticeIsotropy`) | 237 | 16 | 221 |
| **Total** | **467** | **44** | **423** |

Every purely algebraic/combinatorial/ring-order theorem in `S243` (`PolyIdentity`, `AquariusA2`, `TaylorJet7A12`, and algebraic lemmas in `GaloisDescent`/`ConcreteRings`/`SteklovEnvelope`) and `S244` (`ZPhi`, `FourDesignIsotropy`, and algebraic lemmas in `ChebyshevObstruction`/`V120Geometry`/`V720Covering`) is classified honestly as `ALREADY_UNCONDITIONAL_ALGEBRAIC` (`423` total). The `44` theorems that previously relied on rational-angle proxies or Archimedes `pi` parameters (`28` in `S243` + `16` in `S244`) are upgraded 1-to-1 to unconditional pure-`Init` `CReal` theorems importing frozen Arm 1 `TrigCReal`.

## 2. Kill-Gate Scorecard (`KG_2_1 .. KG_2_6`)

| Kill Gate | Status | Key Live Evidence |
| :--- | :--- | :--- |
| `KG_2_1` (Isolated Pure-`Init` Build, Zero Duplication & Live Axioms) | **PASS** | Lean `leanprover/lean4:v4.36.0`, `packages: []`, `0` `[[require]]`, `0` copied upstream `.lean`, `0` `.lake/`, live `VerifyAxioms`: `190/190` (`0` `Classical.choice`, `0` `sorryAx`, `0` `ofReduceBool`) |
| `KG_2_2` (Unconditional `S243` `CReal` Upgrade) | **PASS** | `28/28` live-verified `S243` upgrades: `GaloisDescent` (`10`), `ConcreteRings` (`10`, incl. 6D `S_12` eigenbasis & `¬ IsRationalCReal (S_10(0,1))`), `SteklovEnvelope` (`8`, discharging Taylor + Archimedes `piCReal` bounds unconditionally) |
| `KG_2_3` (Unconditional `S244` `CReal` Upgrade) | **PASS** | `16/16` live-verified `S244` upgrades: `thetaPackV120 = pi/10` rational, `¬ IsRealPiRational` for `thetaCovV120`, `thetaPackV600`, `thetaCovV720`, and exact `CReal` complementarity `thetaCovV120 + thetaPackV600 = pi/6` |
| `KG_2_4` (Exact 1-to-1 Ledger) | **PASS** | `THEOREM_UPGRADE_LEDGER_S243_S244.json` (`sha256:2fc77656418cd456...`) exact bijection with `467` source decls (`44` upgraded + `423` algebraic) |
| `KG_2_5` (Anchor SHAs & Domain-Valid R5 Controls) | **PASS** | PREREG + MANIFEST + `15/15` read-only `S243`/`S244` + `13/13` frozen Arm 1 SHAs verified; `6/6` real-validator R5 controls PASS |
| `KG_2_6` (Hygiene, `3x -I` Parity & Cross-Arm Alignment) | **PASS** | `0` hygiene violations, `Decimal(80)` max error `< 1e-70`, frozen Arm 1 pinned, `V120`/`V600`/`V720` angle conventions aligned with Arm 3 |

## 3. Live Lean 4.36.0 Build & Exhaustive Axiom Audit

- **Toolchain:** `leanprover/lean4:v4.36.0`
- **Total Public Declarations Audited Live:** `190` (`CRealComplexCore.lean`: `64`, `S243Upgrade.lean`: `70`, `S244Upgrade.lean`: `56`)
- **Axiom Breakdown:** `0` zero-axiom, `1` `[propext]`-only, `0` `[Quot.sound]`-only, `189` `[propext, Quot.sound]`
- **Forbidden Axioms (`Classical.choice`, `sorryAx`, `Lean.ofReduceBool`, `Lean.ofReduceNat`, `Lean.trustCompiler`):** `0`
- **Arm 2 Build Warnings:** `0`

### Arm 2 Lean Package File SHA-256s

| File (`arm2_s243_s244_upgrade/Lean/`) | SHA-256 |
| :--- | :--- |
| `S243S244Upgrade.lean` | `469cb5dfca3c9a45b2704843c51745a70f6821c3c29cd7ea3920bf916ed47bc9` |
| `S243S244Upgrade/CRealComplexCore.lean` | `f62d8ec03562703dfe2ff904c3c6733e63ebdb8ab525b44401c46e93cd087014` |
| `S243S244Upgrade/S243Upgrade.lean` | `ac7886d2adc476dee1217d26bfb5e90599a63a10ffb4226c4d1713c68750b0c7` |
| `S243S244Upgrade/S244Upgrade.lean` | `114e30ea167b4a6f391f1d4f76c4f37008860a402b617d01896b7e6b9035da0d` |
| `VerifyAxioms.lean` | `2edc632945aedbc40366026db1222de0828a298c3dbedd49b58020b723268813` |
| `lake-manifest.json` | `7ad43c54c297132f5804383d7e45c6b8c8a45c64648565dbc663afbfc8ff4eb1` |
| `lakefile.toml` | `dcb4790c87b786df6807f0d8e10688df3cdd1f3a46a938a3693ca532aae31b24` |
| `lean-toolchain` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` |

## 4. Pinned Read-Only Anchors & Frozen Arm 1 `TrigCReal` SHAs

- `PREREG_Q128.md`: `7245a56504751509faf072ede9d0a05e3dc3f26168ab9fa6e1cf0c63dea0aedf`
- `SOURCE_ANCHOR_MANIFEST.json`: `42967a52d68f819d8090f57747740a7943a60c5944f6dedeb3b8a92df3afb369`
- Read-only `S243` `.lean` files verified: `8/8`
- Read-only `S244` `.lean` files verified: `7/7`
- Frozen Arm 1 `arm1_niven_engine/Lean/` files verified: `13/13`
- `THEOREM_UPGRADE_LEDGER_S243_S244.json`: `2fc77656418cd456db7f234da55e4dcc91d7fa7dc728edbdb27d4a378bf09add`

## 5. Independent Exact `Fraction` & 80-Digit `Decimal` Cross-Checks

- Exact `Fraction` 6D `S_12` cleared Schur eigenbasis check (`12 * {39, 99, 99, 135, 135, 147}`): `True`
- Exact `Fraction` odd Basel sum `B_450` inside `(49729/40328, 121/98)` and `[pi^2/8 - 1/900, pi^2/8]`: `True`
- All `Decimal(80)` residual checks (`S_10(0,1)`, `S_12` sum rule, `V120`/`V600` quadratics, `V120+V600=pi/6`, `V720` quartic) `< 1e-70`: `True`
- `theta_pack(V120) = pi/10`: `0.31415926535897932385`
- `theta_cov(V120)`: `0.38813951537018876328`
- `theta_pack(V600)`: `0.13545926022811010980`
- `theta_cov(V120) + theta_pack(V600)`: `0.52359877559829887308` vs `pi/6 = 0.52359877559829887308`
- `theta_cov(V720)`: `0.24246599930616896605`

## 6. Domain-Valid R5 Controls (`6/6` Real-Validator Checks)

| Control | Result |
| :--- | :--- |
| `positive_rational_controls_witnessed_live` | `PASS` |
| `negative_tampered_source_sha_rejected` | `PASS` |
| `negative_missing_source_row_rejected` | `PASS` |
| `negative_downgraded_status_rejected` | `PASS` |
| `negative_classical_choice_injection_rejected` | `PASS` |
| `negative_lean_hygiene_tampers_rejected` | `PASS` |
