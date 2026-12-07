# Receipt: `f0-ground0-sync` — Sync of All Blinded-PASS (`0|0`) Dec 5–6 Pure-`Init` Lean `4.36.0` Libraries into `Foundation-0/ground0` + `math0#79/#80` Live Check

- **Date (UTC):** `2026-12-06`
- **Worker:** `f0-ground0-sync`
- **Target Repo (`isPrivate = false`):** `Foundation-0/ground0` (`defaultBranch = main`, CodeQL default setup = `configured`, zero duplicate `codeql.yml`)
- **Branch & Commit:** `feat/dec05-06-pure-init-wave` @ `0729090e14f4fda7bccd0a507f3615488e9c9ce4` (branched cleanly off `main` `c689829`, `git merge-tree --write-tree origin/main HEAD` clean `fcfc937ab358a53294f3437a975b7d6a6b7493ed`)
- **PR URL:** https://github.com/Foundation-0/ground0/pull/12 (`OPEN`, `MERGEABLE`, `CLEAN`, **`21/21` CI `SUCCESS`** incl. `verify`, `Static Pure-Init & 3-Mode Parity`, all `16` `Lean 4.36.0 Kernel Replay` matrix jobs, & `CodeQL`, `[BLINDED PASS]`)
- **Breakthrough Tracker Issue URL:** https://github.com/Foundation-0/ground0/issues/13 (highlighting `N1` `SumOrGap154Tighten` `|P|+|Q| = 148 < 154 < 157`, `q = 149`)
- **Guardrails Honored:** `0` `HOLD_PRIVATE_TOS` Meta raw API files, `0` un-audited `pc-wsc-v1`/`pc-wsc-seq` files, `0` `studies/` mutations, mandatory `apros` (`SOP-24`) on all public prose, `0` internal IDs/host paths/secrets, `0` `.lake/`, `PYCACHE=0`, `ELF=0`, `WEIGHTS=0`.

---

## 1. Live `Foundation-0/math0#79` and `Foundation-0/math0#80` Status

`Foundation-0/math0` branch protection on `main` enforces `required_approving_review_count: 1`, `enforce_admins: true`, and `required_conversation_resolution: true`.

| PR | Title / Scope | `state` / `mergeable` / `mergeStateStatus` | `reviewDecision` | Live `statusCheckRollup` |
|---|---|---|---|---|
| [`Foundation-0/math0#79`](https://github.com/Foundation-0/math0/pull/79) | `SumOrGap/Ulas18`, `OpenMathLifts`, `F4OctonionCert` (`776` thms) | `OPEN` / `MERGEABLE` / `BLOCKED` | `REVIEW_REQUIRED` | **`19/19` `SUCCESS`** (`SumOrGap & UlasStern18`, `OpenMathLifts`, `F4OctonionCert`, `Lean verification`, `CI` `3.11-3.13`, `CodeQL`, etc.) |
| [`Foundation-0/math0#80`](https://github.com/Foundation-0/math0/pull/80) | `N1` `SumOrGap154Tighten` (`306/306 []`, `|P|+|Q|=148`, `q=149`) | `OPEN` / `MERGEABLE` / `BLOCKED` | `REVIEW_REQUIRED` | **`18/19` `SUCCESS`** (incl. `SumOrGap 148 q=149 Pure-Init CI` `3.11/3.12/3.13`, `CodeQL`); **`1/19` `FAILURE`** (`Lean verification / Build and audit every result`, run `47624542903` timed out in repo-wide step 6 `Rebuild every result from scratch` `07:48:49Z -> 08:51:52Z`) |

---

## 2. Ported Pure-`Init` Lean `4.36.0` Package Matrix (`16` Packages / `19` Modules / `3,517` Public Theorems)

All `16` standalone packages (`lean-toolchain = leanprover/lean4:v4.36.0`, `lake-manifest.json` `"packages": []`) preserve all `92` existing provenance-ledger entries (`6,043` externally anchored declarations across `01-*`–`11-*`) untouched and were verified inside `$HOME/Projects/ground0` via isolated `lake build` (`RC=0`, `0` warnings), live `VerifyAxioms.lean` (`0 B` stderr, exact `axioms_manifest.txt` parity), and `leanchecker --fresh` (`35/35` compiled `.olean` modules `RC=0`):

| Package (`packages/<slug>/`) | Module(s) | Public Thms (`+Priv`) | Axioms (`<= [propext, Quot.sound]`) | `axioms_manifest.txt` SHA-256 | `leanchecker --fresh` |
|---|---|---:|---|---|---:|
| `sum-or-gap-148-q149-lean` | `SumOrGap154Tighten` | `306` | `306 []` | `79d842aab19045fc00111efdbbd44c77911295ab3a78ba07a320301d2703851d` | `2/2 RC=0` |
| `sum-or-gap-ulas18-lean` | `SumOrGap`, `UlasStern18` | `331` | `27 []`, `118 [propext]`, `186 [propext, Quot.sound]` | `c3eeee6e2d0d5c2395136a3c385ed19ddbfa3b0b14288a1d2d606cc1e6359a8b` | `3/3 RC=0` |
| `alkashi-iterative-cert-lean` | `AlKashiIterativeCert` | `295` | `295 []` | `d2beb9697a8764ffb7e7c835ada4fcbd064470df22126a7647734f5ec0ea8b66` | `2/2 RC=0` |
| `incentre-cwc-bridge-lean` | `IncentreCWCBridge` | `243` | `243 []` | `cb2b2720ff4456791ced026c7b41e80d166af7e3e9e61c65efb620d10afcd76b` | `2/2 RC=0` |
| `open-math-probformer-holonomy-lean` | `OpenMathLifts`, `ProbFormerShift`, `WeightSpaceHolonomy` | `703` | `703 []` | `44eef0901c8b9d22654aea13c10e27223113d8155971fcd29562bae068c55cd3` | `4/4 RC=0` |
| `ws-compiler-cert-lean` | `WSCompilerCert` | `119` | `119 []` | `182237fd188b38137fb53304da3a3b8f21ddbe56a412f9cdaceb6a1aaac94fda` | `2/2 RC=0` |
| `cwc-siliquant-cert-lean` | `CWCSiliQuantCert` | `162` | `162 []` | `150ff48382f464be40a4f9b434e22fb50480c43b5937617785319bd032b83ead` | `2/2 RC=0` |
| `f4-octonion-cert-lean` | `F4OctonionCert` | `168` | `168 []` | `f0bfdab6a30b071c28934429f956706a390ba65b91cd81914f6597cd5c9a0c5b` | `2/2 RC=0` |
| `ssm-lambda0-cert-lean` | `SSMLambda0Cert` | `101` | `101 []` | `caa696ea93e0fe387ffba5975f2c030203a3b98f711842b983683aa323899e39` | `2/2 RC=0` |
| `bf16-bitpack-feistel-lean` | `BF16BitPack` | `47` (`+30 priv`) | `8 []`, `7 [propext]`, `32 [propext, Quot.sound]` | `7338df76757129ddcdf6f94471fa8c537b03ae03daf415afa6ff67132c1c6e90` | `2/2 RC=0` |
| `chantless-feistel-cert-lean` | `ChantlessFeistelCert` | `142` | `42 []`, `35 [propext]`, `2 [Quot.sound]`, `63 [propext, Quot.sound]` | `a5a211edeeba9bd29fad734d254a429c947c389f234799f4a8c2bf6324c52dcc` | `2/2 RC=0` |
| `orth-gate-white-cert-lean` | `OrthGateWhiteCert` | `148` | `12 []`, `21 [propext]`, `2 [Quot.sound]`, `113 [propext, Quot.sound]` | `03a0f0bf177ffdeef24ae54b3de431faf8583a1cea7d20ab19858a30f105bda6` | `2/2 RC=0` |
| `mla-spec-obstruction-cert-lean` | `MLASpecObstructionCert` | `190` | `175 []`, `5 [propext]`, `10 [propext, Quot.sound]` | `8a319ad3123c630f1d5bc6947df7d1cbac7122d7cda80a2019bbdb9960361563` | `2/2 RC=0` |
| `pr-collapse-whitening-cert-lean` | `PRCollapseWhiteningCert` | `264` | `122 []`, `11 [propext]`, `131 [propext, Quot.sound]` | `07b98a7c2b6e39018963bd470fb6c0b4e507121a3e357270a2024b86aed0288e` | `2/2 RC=0` |
| `dag-guard-cert-lean` | `DAGGuardCert` | `118` | `118 []` | `9664d7f2ca220e4deef47f989214a4a9b1f371c9c43d1466704ae876174dc22c` | `2/2 RC=0` |
| `swa-yarn-qknorm-cert-lean` | `SWAYaRNQKNormCert` | `180` | `132 []`, `15 [propext]`, `1 [Quot.sound]`, `32 [propext, Quot.sound]` | `a8c564e6d2a9f64b40c05b8b666db7cf70f76cc983b7324d99c12acee9b43bb5` | `2/2 RC=0` |
| **Total (`16` Packages)** | **`19` Proof Modules** | **`3,517`** (`+30 priv`) | **`2,733 []`, `212 [propext]`, `5 [Quot.sound]`, `567 [propext, Quot.sound]`, `0` disallowed** | — | **`35/35 RC=0`** |

*(Note: `bf16-bitpack-feistel-lean` and `chantless-feistel-cert-lean` incorporate the already-scrubbed clean-room SPDX/comment editions from `Moissanite-Labs/siliquant#141` `f6515d78d21c` so zero internal IDs appear inside `.lean` files.)*

---

## 3. Verifiers, Hygiene & Audit-Check Evidence

- **`scripts/verify_ground0.py` (`3x -I` bit-exact, `0 B` stderr):** `PASS` (`checks_run: 8923`, `entries: 92`, `topics: 11`, `theorems_indexed: 6043`, `findings: 0`).
- **`scripts/verify_lean_packages.py` (`3x -I` bit-exact, `0 B` stderr):** `PASS` (`packages_checked: 16`, `public_theorems: 3517`, `private_theorems: 30`, `disallowed: 0`); `--write-manifests` / `--build` verified `16/16` isolated `lake build` (`0` warnings, `RC=0`), `16/16` live `VerifyAxioms.lean` parity, and `35/35` `leanchecker --fresh` replays (`RC=0`).
- **`sha256sum -c SHA256SUMS`:** `163/163` tracked files `OK` (`0 B` stderr).
- **Repo cleanliness:** `LAKE=0`, `PYCACHE=0`, `PYC=0`, `SYMLINKS=0`, `ELF=0`, `WEIGHTS=0`, `CRLF=0`.
- **`aletheia audit-check`:**
  - `$HOME/Projects/ground0 --safety-scan --include-host-hygiene --scripts ...verify_ground0.py ...verify_lean_packages.py`: **`PASS`** (`files_scanned: 164`, `r4_scripts_passed: 2/2`, `0` findings).
  - `15/15` non-`local infix` packages (`33/35` `.lean` files) with `--lean-audit --allow-project-import ... --safety-scan --include-host-hygiene`: **`PASS`** (`0` findings); `ProbFormerShift.lean` (`1`) and `WeightSpaceHolonomy.lean` (`7`) retain benign Unicode `local infix` operator notation matching their blinded `PASS` baseline.
  - `PR` body, `Issue #13` body, `.github/` (`verify.yml`, `verify-lean.yml`), and this receipt: **`PASS`** (`0` findings).
