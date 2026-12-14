# Blinded Adversarial RO Audit Report — `aska-physical/optifab#38` (`VIBE-E32`)

- **Target PR:** [`aska-physical/optifab#38`](https://github.com/aska-physical/optifab/pull/38) (`feat/biruni-morse-exact-cert` -> `main@b37bbdf08a37410ccdd55a9893ff83791b58c6a7`, `1` commit, `19` changed/added files: `17` added under `studies/biruni-morse-exact-cert/` + `2` modified [`.github/workflows/verify.yml`, `README.md`], `+37,802` additions / `0` deletions, `869,246 B` total)
- **Audited PR Commit:** `c3c98603a548911a90bd30cbec062bb3615d3621` (`state=OPEN`, `isDraft=false`, `mergeable=MERGEABLE`, `WEIGHTS=0`, `WC_PRIV=0`; all `19/19` PR files git-blob-SHA verified bit-exact against GitHub PR files API; `optifab/q/inertia.py` mapping verified live on `main`)
- **Audit Date (UTC):** `2026-12-14`
- **Blinded Reviewer:** `vibe/mistral-large-4-0` (`vibe 3.2.1`, `--model mistral-large-4-0 --thinking low --enabled-tools read_file --auto-approve --trust --max-turns 35 --time-limit 360 --output text`, `CUDA_VISIBLE_DEVICES=""`, `HF_HUB_OFFLINE=1`, `PYTHONDONTWRITEBYTECODE=1`, `0` bash/shell/write calls executed [1 `file_system.bash` attempt blocked by approval policy], 100% blinded `5,167 B` / `60L` prompt mechanically verified `0` model/vendor/tier/CLI/internal-ID/host-path leaks; `VIBE_RC=0`, `outcome=finished`, `1m55s` [`05:08:01.100Z`–`05:09:56.062Z`], `steps=21`, `2,149,325` input / `1,969,152` cached / `5,078` output tokens [`2,154,403` total], `cost_usd=0.0`)
- **Snapshot Lifecycle:** Exported exact `c3c98603a548911a90bd30cbec062bb3615d3621` study tree (`17` added files + `.github/workflows/verify.yml` + `PR_38_ROOT_DIFF.patch` + `PR_38_BODY.md`, `20` files total; pre-existing root `README.md` excluded so blinded tree had `0` vendor-name hits) into `$HOME/.cache/aletheia-snaps/optifab_38_audit/` (`chmod -R a-w`); post-verdict unlocked (`chmod -R u+w`) and purged (`rm -rf`, verified absent; sibling `$HOME/.cache/aletheia-snaps/funi_schur_audit` left untouched; `/tmp` scratch files purged). Zero edits to local `optifab-biruni-morse` checkout (`git status --porcelain` empty, `HEAD=c3c98603a548911a90bd30cbec062bb3615d3621`).
- **Live GitHub CI (`gh pr checks 38 --repo aska-physical/optifab`):** **12/12 GREEN** (`0` failing, `0` pending, `0` cancelled, `0` skipped) — `verified bar/bar / bar` (x2) + `verify/verify (3.10..3.14)` (x2 = 10).

---

## 1. Verdict & Blockers

- **OVERALL VERDICT:** **`PASS_WITH_NITS`** (**`0` blockers**, **`0` majors**, **`4` minors** [`3` blinded + `1` mech], **`6` info** [`4` blinded + `2` mech]; PR `#38` is mathematically sound across exact Lagrange congruence + unimodular `P^T H P = D` verification, 2x2 hyperbolic lift, interval Gershgorin box certification with honest `UNDECIDED`, 60-case Sylvester invariance nulls, 1D/2D/3D al-Biruni involution/stereographic/quaternion identities, and optics cavity breaking; achieves 5-way bit-exact parity across Python 3x `-I` and C11 `-O3` / ASan+UBSan, kills `28/28` mutants + `10/10` API guards under all 5 modes, passes static zero-axiom audit across `339/339` pure-`Init` Lean 4.36.0 theorems, passes `12/12` live CI checks, and is merge-safe as-is with four non-blocking polish items).
- **Blinded Reviewer (`vibe/mistral-large-4-0`) Verdict:** **`PASS_WITH_NITS`** (`0` blockers, `0` majors, `3` minors, `5` info; `1` of the `5` info items — external `optifab/q/inertia.py` — was independently verified on live `main` and reclassified under `I6`).
- **BLOCKERS:** `None`

---

## 2. Live PR & Git-Blob-SHA Verification (`19/19` Exact Match)

Every changed/added file in `c3c98603a548911a90bd30cbec062bb3615d3621` matched GitHub's PR files API `sha` bit-for-bit (`BLOB_SHA_MISMATCHES=0`):

| Status | Lines | Bytes | Git Blob SHA-1 | File SHA-256 | Path |
| :--- | ---: | ---: | :--- | :--- | :--- |
| `modified` | `46` | `1,718` | `4157961b95ca0ebf0e6383254f57755c3332ad60` | `0bd00b46735e90df58819f7e2e6a4fe4dabbb29dea13d9a06b5d943dec491903` | `.github/workflows/verify.yml` |
| `modified` | `181` | `17,949` | `a61461314fe046a2f2b154aa52401c9b18d2ee4f` | `ff320b80582029eca4581b685e94c9140f6e925675960f038f5c8ec00fc40a5b` | `README.md` |
| `added` | `9` | `89` | `ebccc8088037846ba575ad87aaeafc65fec03a4a` | `dc0502b4eef33e00a3a22fd0c1d02e4940edcead1cd8bbe86f4731a26d26fffe` | `studies/biruni-morse-exact-cert/.gitignore` |
| `added` | `119` | `15,756` | `97a51b25236ab94cbd7b38ab68920269b162d4a4` | `ecb29a9de104878aca255ba13509c0cd422e1a9c201cae9416f372bafd8f70e6` | `studies/biruni-morse-exact-cert/README.md` |
| `added` | `16` | `1,410` | `409850e9327601e99211f35febae48081f393d0e` | `f63ac0662c2771d3351af41115d1ccb1185b649644d314ab5548827926f1aa40` | `studies/biruni-morse-exact-cert/SHA256SUMS` |
| `added` | `29,121` | `442,319` | `a33042f04687d995276a836572d103b1fbc0b98f` | `f0744a384e8b4fba802a3b67840564c5d7771ef60e9fadeb8ba3b4c9483edaae` | `studies/biruni-morse-exact-cert/certificate.json` |
| `added` | `216` | `7,756` | `0cbf6260c92a75e159f7a074f0f071c733d0da87` | `6b51cb5c2c21523f8ad35ad76ffc5304a9ee4d1654ae53f5354eb2622456e8e2` | `studies/biruni-morse-exact-cert/check.sh` |
| `added` | `3` | `80` | `cd7051e9b8e644e330447b975152d4855f7bc110` | `b1db6ba98bc6a994fd4fdaeccd71ef79d5e727dfe6acfa40b69124c557a0c193` | `studies/biruni-morse-exact-cert/lean/BiruniMorse.lean` |
| `added` | `2,280` | `111,291` | `8f3d9af63f72bc8080f13196f037210d0dd77034` | `24f1ae5657093182bcc6a0b3830904c8ba354a163977c8c84ccc82f4c414094f` | `studies/biruni-morse-exact-cert/lean/BiruniMorse/Arith.lean` |
| `added` | `702` | `43,109` | `396a88b2c5d65a6405c035b538400e0f83129f9a` | `38a7e5f4847a1b7823aaeee697cd3cece8dc8433d74de1ff2788b772845f5000` | `studies/biruni-morse-exact-cert/lean/BiruniMorse/Biruni.lean` |
| `added` | `1,742` | `94,753` | `dbf279d6e5d2d7d701817aa70006c3cb23a01f5e` | `51c99d1d31546262f676bf06948123d34f3f502344a0f107e0cdd3460928466b` | `studies/biruni-morse-exact-cert/lean/BiruniMorse/Sylvester.lean` |
| `added` | `6` | `144` | `45f7623fcecdbc7a7867d3c9fe499eba8420bb10` | `99851a5fea066a76f37588512a3e8ec56d627702b693d7a448c2334cd4099d46` | `studies/biruni-morse-exact-cert/lean/lake-manifest.json` |
| `added` | `6` | `108` | `d157b2379a11d3dd37837577018d5d538a97ca74` | `62579734aa79960a6d0a220d31ce2645cc417ac63e9c87fe85e93f623a8211a1` | `studies/biruni-morse-exact-cert/lean/lakefile.toml` |
| `added` | `1` | `25` | `00f848359b1cdaf7c12cd6b7acc5b4364752e154` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` | `studies/biruni-morse-exact-cert/lean/lean-toolchain` |
| `added` | `1,080` | `42,593` | `77ca8d190045a91f46383c9f01b7efb276d7c6b3` | `3bf14529834112b4330087caec0395f13d0d33f84608714ba22f74773af2af05` | `studies/biruni-morse-exact-cert/python/morse_biruni_cert.py` |
| `added` | `367` | `13,873` | `4fc9e5ba8452acbde7cadf68b14b82088e020223` | `538b4904a061e47a17c11e917e7a046615a0921d516939d64982117df5d4d8d1` | `studies/biruni-morse-exact-cert/python/test_mutations.py` |
| `added` | `460` | `19,449` | `dbbaff032bc1a7518ba09355e33432ba20f02cf1` | `7654e921cec020adb013eed6957c602afe78f6c4e7a6d164d6c70fa68130eb26` | `studies/biruni-morse-exact-cert/python/verify_biruni_morse.py` |
| `added` | `1,606` | `54,864` | `44e5b1f0778be4e9d5f0573068dda43d73fa9f25` | `786126f907adbf02ce771590946fe41f5dee6b68a0fcf5d0e181c0cdbabe2757` | `studies/biruni-morse-exact-cert/src/biruni_morse_cert.c` |
| `added` | `61` | `1,960` | `8cee49e32c337b9831925aa6d7aba4f8f7af8267` | `d0f1e9120c05ad309318a75e1bc9c064307b76bb37c8418619e22f470e4e63d8` | `studies/biruni-morse-exact-cert/verification_receipt.json` |

---

## 3. Independent Offline Mechanical Reproduction (CPU-Only, `<250 MiB` RAM)

Executed on an isolated temporary copy from the blinded snapshot (`CUDA_VISIBLE_DEVICES=""`, `HF_HUB_OFFLINE=1`, `PYTHONDONTWRITEBYTECODE=1`, peak self RSS **`25.98 MiB`**, peak child RSS **`117.64 MiB`** — well under the `<250 MiB` cap):

- **`SHA256SUMS` Manifest:** `sha256sum -c SHA256SUMS` returned **`16/16 OK`** (`RC=0`, `0 B` stderr).
- **5-Way Exact Parity (`Python -I -B`, `Python -I -O -B`, `Python -I -B -W error`, `C11 -O3`, `C11 ASan/UBSan`):**
  - Compiler flags: `-std=c11 -Wall -Wextra -Werror -pedantic` (`-O3` and `-O1 -g -fsanitize=address,undefined -fno-omit-frame-pointer`); **`0` warnings**, **`0` ASan/UBSan findings**, **`0 B` stderr** across all 5 runs.
  - All 5 runs produced byte-identical `1,602 B` / `27L` stdout (`identical=True`):
    - Full stdout `SHA-256`: `0269b9d935d464007e6eaea2c4fa1acbd4b7c407c5fec0d9a4f359d2b673c322`
    - Embedded `VERIFICATION_SHA256`: `c1ee51cf7db05fc308c999a5eaf36a68677fa8a535f2363c27ebc01cf9a19099` (exact match to `verification_receipt.json` and `README.md`)
    - Timings: `py_ib=0.249s`, `py_iob=0.272s`, `py_ibw=0.255s`, `c_o3=3.702s`, `c_asan=19.984s`
    - Summary tail: `NULL_SUMMARY COUNT 60 SUM_INERTIA 206,30,124 SYLVESTER_OK 60`, `BIRUNI_1D COUNT 100 FIXED 1 SHORT 33 LONG 66`, `BIRUNI_2D COUNT 100 NORTH 31 EQUATOR 15 SOUTH 54 POLE_GUARD 1`, `BIRUNI_3D COUNT 40 CHART_SWITCH_OK 40`, `OPTICS_CAVITY_BREAK 1`
- **Mutation Suite & API Guards (`28/28` + `10/10`, `0 B` stderr across all 5 runs):**
  - `python3 -I -B python/test_mutations.py`: `RC=0` (`2.916s`) — `MUTATION_SUITE PASS PYTHON 28/28 API_GUARDS 10/10`
  - `python3 -I -O -B python/test_mutations.py`: `RC=0` (`3.087s`) — `MUTATION_SUITE PASS PYTHON 28/28 API_GUARDS 10/10`
  - `python3 -I -B -W error python/test_mutations.py`: `RC=0` (`2.930s`) — `MUTATION_SUITE PASS PYTHON 28/28 API_GUARDS 10/10`
  - C11 `-O3` cross-oracle mutations: `RC=0` (`46.768s`) — `MUTATION_SUITE PASS PYTHON 28/28 C11 28/28 API_GUARDS 10/10`
  - C11 ASan/UBSan cross-oracle mutations: `RC=0` (`298.503s`) — `MUTATION_SUITE PASS PYTHON 28/28 C11 28/28 API_GUARDS 10/10`
- **Static Lean 4.36.0 Axiom & Structure Audit (`4,724` lines across 3 modules):**
  - `lean-toolchain`: `leanprover/lean4:v4.36.0`; `lake-manifest.json`: `"packages": []` (pure `Init`, zero external packages).
  - Public theorem counts: `BiruniMorse/Arith.lean` (`208`, `imports=[]`), `BiruniMorse/Biruni.lean` (`46`, `imports=[Arith]`), `BiruniMorse/Sylvester.lean` (`85`, `imports=[Arith, Biruni]`) — **`339/339` public theorems** (`0` private/protected/lemma).
  - Forbidden-token scan across all Lean files (comment-stripped and raw): **`0` hits** for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `partial`, `opaque`, `Classical.*`, `ofReduceBool`, `trustCompiler`, `propext`, `Quot.sound`, `Quot.lift`, `Quot.ind`, `funext`, `choice`, `set_option`.
  - Line-by-line review confirmed constructive Grothendieck `Z` + positive-denominator `Q`, reflective `NExpr`/`ZExpr`/`QExpr` normalizers, constructive Gaussian-elimination kernel (`exists_nonzero_kernel`), arbitrary-dimension Sylvester inertia (`sylvester_inertia_eq`), 2x2 hyperbolic lift, and mixed-sign Gershgorin disc separation (`gershgorin_mixed_sign_inertia`).
- **Hygiene, AST & Data Integrity Scan:**
  - `WEIGHTS=0`, `WC_PRIV=0`, `symlinks=0`, `crlf=0`, `PYCACHE_ARTIFACTS=0`.
  - Python AST: **`0` bare `assert`s** (`ast.Assert == 0`) and stdlib-only imports across all 3 Python scripts.
  - `0` secrets, `0` `/home/<user>` or `/Users/<user>` paths, `0` internal IDs (`EXP-*`, `SOP-*`, `LPI-*`, `W01`, `T3`, `WEAVE-*`, `AUDIT-*`, `#7xxx`), `0` AI model names across all `17` added study files, `.github/workflows/verify.yml`, PR `#38` diff, and PR `#38` body. *(Pre-existing `main` root `README.md:180` disclosure mentions `Claude, Anthropic` — untouched by PR `#38`.)*
  - `certificate.json` structural checks: `0` duplicate JSON keys across the entire file; unique names verified for `15/15` pose cases, `5/5` box cases, and `60/60` null cases; all counts, witnesses (`7881/2197`, `-4137/2197`, `119/156250000`, `-315359738557/549250000`), and timings (`218629 us` exact / `17628 us` float64) match `verification_receipt.json` and `README.md` 100%.

---

## 4. Merged Findings & Nits (Blinded Reviewer + Independent Verification)

| # | Severity | Source | Verified Location | Finding & Concrete Evidence |
| :---: | :---: | :---: | :--- | :--- |
| **M1** | **minor** | Mech | `studies/biruni-morse-exact-cert/README.md:15`, `PR_38_BODY.md:10`, `python/morse_biruni_cert.py:845-846,913-914` | **Float64 tolerance norm wording (`\|\|H\|\|_F` vs `max(\|\|H\|\|_2, 1.0)`):** Prose states the float64 tolerance baseline uses `10^{-12} \|\|H\|\|_F` (Frobenius norm), whereas the implementation computes `1e-12 * max(max(abs(e) for e in eigs), 1.0)` (spectral norm floored at `1.0`). Independently verified across all `15` pose and `60` null cases: **`0` per-case discrepancy changes** (`7/15` pose and `14/60` null discrepancies under both norms). |
| **M2** | **minor** | Blinded + Mech | `studies/biruni-morse-exact-cert/check.sh:90-98` | **Swapped/ambiguous C11 mutation log labels:** Under `--fast` (`RUN_C_MUTATIONS=0`, used by CI), `check.sh` verifies `cert_asan` parity on `certificate.json` and runs the 28-mutant C11 suite against `cert_o3`, yet logs `C11_ASAN_AND_O3_MUTATIONS PASS`. Conversely, full mode (`RUN_C_MUTATIONS=1`) runs mutations against `cert_asan`, yet logs `C11_ASAN_PARITY PASS`. (Full `28/28` ASan/UBSan mutation pass was independently confirmed offline in `298.503s`.) |
| **M3** | **minor** | Blinded + Mech | `.github/workflows/verify.yml:42`, `studies/biruni-morse-exact-cert/check.sh:100-104` | **Lean verification skipped in GitHub Actions CI:** CI executes `./studies/biruni-morse-exact-cert/check.sh --no-lean --fast` (no Lean toolchain installed on the Python runner), so the `lake build`, `#print axioms` audit, and `leanchecker --fresh` checks rely on local verification runs rather than CI enforcement. |
| **M4** | **minor** | Blinded + Mech | `studies/biruni-morse-exact-cert/python/test_mutations.py:62,67,185,192` | **Duplicate comment numbering in mutant builder:** Comments `# 4.` (lines `62` & `67`) and `# 21.` (lines `185` & `192`) are duplicated, so inline comment labels end at `# 26.` despite constructing `28` genuinely distinct mutants. Cosmetic only. |
| **I1** | **info** | Blinded + Mech | `src/biruni_morse_cert.c:777-784`, `python/verify_biruni_morse.py` | **Duplicate JSON key & non-pose unique-name scope:** `j_get` returns the first match on duplicate object keys while Python `json.loads` keeps the last (no duplicate-key mutant in suite; `certificate.json` verified `0` duplicate keys). Unique-`name` guard enforces `pose_cases` only (`5/5` box and `60/60` null names verified unique). |
| **I2** | **info** | Blinded + Mech | `src/biruni_morse_cert.c:1534-1554` | **Meridian-specialized cavity incidence in C11 oracle:** C11 computes optics incidence dot products using `x` and `z` components only (omitting `y`). Exact parity holds because the witness lies on the `v = 0` meridian (`n_y = 0`), making this a witness-specialized check rather than a general 3D reimplementation. |
| **I3** | **info** | Mech | `src/biruni_morse_cert.c:835,881-917` | **Section comment vs determinant routine:** Line `835` banner reads `Bareiss Det`, while `det6_exact` (`lines 881-917`) implements exact Gaussian elimination over `BigQ` (matching the accurate file-header description at line `7`). |
| **I4** | **info** | Blinded + Mech | `certificate.json:29110-29111`, `verification_receipt.json:56-57` | **Informational telemetry not re-verified by oracles:** Neither verifier re-validates `float64_*` diagnostic strings or `empirical_telemetry` timings (`218629 us` exact / `17628 us` float64); independently cross-checked 100% consistent across `certificate.json`, `verification_receipt.json`, and `README.md`. |
| **I5** | **info** | Blinded + Mech | `studies/biruni-morse-exact-cert/check.sh:199` | **Fixed `/tmp/lean_build.lock` path:** `flock /tmp/lean_build.lock` uses a fixed shared temp path; harmless on single-user hosts, worth scoping per-user (`$TMPDIR`) on shared multi-user machines. |
| **I6** | **info** | Mech (resolves Blinded #4) | `optifab/q/inertia.py:20-45`, `studies/biruni-morse-exact-cert/README.md:9`, root `README.md:180` | **External `Inertia` mapping confirmed + root README pre-existing line:** Blinded reviewer could not inspect `optifab/q/inertia.py` from the PR snapshot; independent inspection of live `main` (`optifab/q/inertia.py:20-45`) confirmed `Inertia(pos: int, neg: int, zero: int)` and `of_s99(a, b, c) -> Inertia(pos=a, neg=c, zero=b)`, validating `README.md:9`. Pre-existing root `README.md:180` (`Claude, Anthropic`) is untouched by PR `#38`. |

---

## 5. Component-by-Component Claim vs Oracle Matrix

| Component | Exact Scope & Witnesses Verified | 5-Way Parity | Mutants / Guards | Status |
| :--- | :--- | :---: | :---: | :---: |
| **Lagrange Congruence & Unimodular `P`** | Zero-trust `P^T H P = D`, `det(P) = +-1`, `2x2` hyperbolic lift `[[0,b],[b,0]]`, exact `det` cross-check across `15` hexapod pose cases (`pose_float64_raw=4/15`, `tol1e12=7/15`) | Exact | Covered (`28/28`) | EXACT |
| **Interval Gershgorin Box Certifier** | Exact-`Q` pushforward of `[H_lo, H_hi]` via `P^T H P`; `5` box cases (`3` certified, `2` honest `UNDECIDED`) | Exact | Covered (`28/28`) | EXACT |
| **60-Case Sylvester Null Suite** | `60` unimodular congruences (`SYLVESTER_OK 60`, `SUM_INERTIA 206,30,124`, `null_float64_raw=16/60`, `tol1e12=14/60`) | Exact | Covered (`28/28`) | EXACT |
| **Al-Biruni 1D / 2D / 3D & Optics Witness** | `100` 1D (`FIXED 1`, `SHORT 33`, `LONG 66`, `s*s'=h^2`), `100` 2D (`NORTH 31`, `EQUATOR 15`, `SOUTH 54`, `POLE_GUARD 1`), `40` 3D (`CHART_SWITCH_OK 40`), `OPTICS_CAVITY_BREAK 1` (`7881/2197`, `-4137/2197`, `119/156250000`, `-315359738557/549250000`) | Exact (`I2`) | Covered (`28/28` + `10/10`) | EXACT |
| **Lean 4.36.0 Formalization** | Pure `Init` (`packages: []`), `339/339` public theorems (`208` `Arith` + `46` `Biruni` + `85` `Sylvester`), `0` forbidden tokens/axioms `[]` | Static audit (`M3`) | Non-vacuous hypotheses | VERIFIED (static) |
| **CI, Manifest & Public Hygiene** | `12/12` live GitHub CI GREEN, `16/16` `SHA256SUMS` OK, `19/19` git-blob-SHA exact match, `WEIGHTS=0`, `WC_PRIV=0`, `0` leaks | Exact | `0` bare `assert`s | PASS_WITH_NITS |

---

## 6. Blinded Reviewer Telemetry & Verdict Summary

- **Invocation:** `vibe 3.2.1`, model `mistral-large-4-0`, `--thinking low --enabled-tools read_file --auto-approve --trust --max-turns 35 --time-limit 360 --output text`.
- **Execution:** `VIBE_RC=0`, `outcome=finished`, `started_at=2026-12-14T05:08:01.099930Z`, `ended_at=2026-12-14T05:09:56.062406Z` (`1m55s`), `steps=21`, `input_tokens=2,149,325` (`cached_input_tokens=1,969,152`), `output_tokens=5,078`, `total_tokens=2,154,403`, `cost_usd=0.0`, `0` bash/write calls executed (`1` denied `file_system.bash` attempt blocked cleanly by approval policy).
- **Dimension Scorecard (Blinded Reviewer):**
  1. *Mathematical & physical soundness:* `PASS` — congruence/Sylvester/Gershgorin/involution constructions verified line-by-line and spot-recomputed; `UNDECIDED` semantics honest.
  2. *Cross-oracle parity & C11 safety:* `PASS_WITH_NITS` — strict JSON, depth guard, fail-closed bignum sound; duplicate-key semantics (`I1`) and meridian incidence shortcut (`I2`) noted.
  3. *Python verifier & mutation suite:* `PASS` — stdlib-only, zero bare asserts, `28` distinct mutants, `10/10` guards, CI step present.
  4. *Lean formalization:* `PASS` — pure `Init`, zero forbidden tokens across all `4,724` lines read; non-vacuous theorem statements; `208+46+85=339` counts consistent across README and receipt.
  5. *Claim-vs-evidence & hygiene:* `PASS_WITH_NITS` — quantitative claims mutually consistent; zero secrets, local paths, or internal tags; minor CI/labeling nits (`M2`, `M3`, `M4`) only.
