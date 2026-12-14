# Blinded Adversarial RO Audit Report — `aska-physical/funi-floors#15` (`VIBE-E33`)

- **Target PR:** [`aska-physical/funi-floors#15`](https://github.com/aska-physical/funi-floors/pull/15) (`feat/schur-box-checkerboard-inertia` -> `main@c1c1c4cd404528b66f3c6c5e02c551178ae4c221`, `1` commit, `10` added files: `.github/workflows/schur-box-checkerboard-inertia.yml` + `9` files under `studies/schur-box-checkerboard-inertia/`, `+7,209` additions / `0` deletions, `246,992 B` total)
- **Audited PR Commit:** `e76256a56f4739aaf604392a01bd124db540aade` (`state=OPEN`, `isDraft=false`, `mergeable=MERGEABLE`, `WEIGHTS=0`, `WC_PRIV=0`; all `10/10` PR files git-blob-SHA verified bit-exact against GitHub PR files API)
- **Audit Date (UTC):** `2026-12-14`
- **Blinded Reviewer:** `vibe/mistral-large-4-0` (`vibe 3.2.1`, `--model mistral-large-4-0 --thinking low --enabled-tools read_file --auto-approve --trust --max-turns 35 --time-limit 360 --output text`, `CUDA_VISIBLE_DEVICES=""`, `HF_HUB_OFFLINE=1`, `PYTHONDONTWRITEBYTECODE=1`, `50` `read_file` calls executed, `0` bash/shell/write calls executed, 100% blinded `5,312 B` / `54L` prompt mechanically verified `0` model/vendor/tier/CLI/internal-ID/host-path leaks; `VIBE_RC=0`, `outcome=finished`, `2m16s` [`05:30:15.115Z`–`05:32:31.064Z`], `steps=9`, `593,300` input / `488,448` cached / `11,354` output tokens [`604,654` total], `cost_usd=0.0`)
- **Snapshot Lifecycle:** Exported exact `e76256a56f4739aaf604392a01bd124db540aade` PR files (`10` added files + read-only base context `checkerboard.py`, `verify_guards.py`, `MECHANICS.md`, `PR_15_BODY.md`) into `$HOME/.cache/aletheia-snaps/funi_floors_15_audit/` (`chmod -R a-w` during blinded audit); post-verdict unlocked (`chmod -R u+w`), purged (`rm -rf`), and removed empty parent `$HOME/.cache/aletheia-snaps/` (`rmdir`, both verified absent; `/tmp` scratch files purged). Zero edits to local `funi-floors-schur-box` checkout (`git status --porcelain` empty, `HEAD=e76256a56f4739aaf604392a01bd124db540aade`).
- **Live GitHub CI (`gh pr checks 15 --repo aska-physical/funi-floors`):** **2/2 GREEN** (`0` failing, `0` pending, `0` cancelled, `0` skipped) — `Floor verification / verify` (`49s`, `SUCCESS`) and `Schur-box checkerboard inertia verification / verify-schur-box` (`33s`, `SUCCESS`).

---

## 1. Verdict & Blockers

- **OVERALL VERDICT:** **`PASS_WITH_NITS`** (**`0` blockers**, **`0` majors**, **`4` minors** [`3` blinded+mech + `1` mech], **`5` info** [`3` blinded+mech + `2` mech]; PR `#15` is mathematically and algorithmically sound across cleared-denominator exact slab modeling, pure-integer multivariate Bernstein enclosures, bordering leading minors, Sylvester inertia certification, exact synthetic wall division, unimodular congruence preconditioning with Bernstein Gershgorin radii, and standalone ISO C11 `BigInt`/`BigRat`/`Poly` implementation; achieves 5-way bit-exact parity across Python 3x `-I` and C11 `-O3` / ASan+UBSan at `ec75ac8a9088b33ccbb5740a5db834881d3537ef5caaff3565b55e9cd772d470` with `0 B` stderr, passes `35/35` tests across all three Python `-I` modes, verifies `8/8` `SHA256SUMS` OK, passes `2/2` live GitHub Actions CI checks, and is merge-safe as-is with four non-blocking polish nits).
- **Blinded Reviewer (`vibe/mistral-large-4-0`) Verdict:** **`PASS_WITH_NITS`** (`0` blockers, `0` majors, `3` minors, `6` info; all 3 blinded minors independently verified against exact file lines).
- **BLOCKERS:** `None`

---

## 2. Live PR & Git-Blob-SHA Verification (`10/10` Exact Match)

Every added file in `e76256a56f4739aaf604392a01bd124db540aade` matched GitHub's PR files API `sha` bit-for-bit (`BLOB_SHA_MISMATCHES=0`):

| Status | Lines | Bytes | Git Blob SHA-1 | File SHA-256 | Path |
| :--- | ---: | ---: | :--- | :--- | :--- |
| `added` | `37` | `1,000` | `98d8af7af976b7e512341a809b8bdb16299527a6` | `fb48898c999286d012c641a953088b03301d17732f1944f0fc1fecee878225f8` | `.github/workflows/schur-box-checkerboard-inertia.yml` |
| `added` | `66` | `9,279` | `f86086106493948ba694c9161756472f95b84ecc` | `7eab9b5497f1232217865af79cb8556373293fac0520e44e8d4780226f6bdba2` | `studies/schur-box-checkerboard-inertia/README.md` |
| `added` | `8` | `646` | `28d6bc52d270e1555e09cceb8ddea712575b9b94` | `f60295512ddeba9ff073a646983496c3ee8f6eb84029b4b887573d3e24f6fc89` | `studies/schur-box-checkerboard-inertia/SHA256SUMS` |
| `added` | `436` | `17,875` | `eb02b154a681bffc62754bee5f85e0a76e7c2cd3` | `cc1c02789ee1276be4e4e86f3add7786f31252aa92454ec101693d252d24ff69` | `studies/schur-box-checkerboard-inertia/benchmark.py` |
| `added` | `60` | `2,560` | `750aae1dbdbb9c46e4bf3fdf94992f9a08f88973` | `c38545fcb49a5edd19c7fbfe137f0d8a7845842cdcfba2532eba19102d177c48` | `studies/schur-box-checkerboard-inertia/check.sh` |
| `added` | `347` | `12,243` | `f6224b4f2873e6e939e9522a625dd3bb6640355d` | `41717455b45a070dd999d7f2bf0b8963206ca7cc0da43a1e4a36f27f1fda56f4` | `studies/schur-box-checkerboard-inertia/replay.py` |
| `added` | `1,573` | `59,866` | `aa44361a41a5736d1bdfdb457420ffbfc83312c0` | `7af8400162c0292d5b0754bb882436c2472602ad485930054c3a5ddf72c68740` | `studies/schur-box-checkerboard-inertia/schur_box.py` |
| `added` | `3,707` | `107,641` | `be5cd8f5efd39a17bc538f6538c567c02f18d390` | `5787fe0329e58fc1f33551129ba077c36559fca169f2c18c32b88966268c5908` | `studies/schur-box-checkerboard-inertia/schur_box_oracle.c` |
| `added` | `581` | `28,392` | `b68a6e3a7257c2e0a0b2b61e58222676a9de36e0` | `e43c1c14c76fa5a468f5ffeffc9dde941e42ebb103c471af308ad4c643cb6aef` | `studies/schur-box-checkerboard-inertia/test_schur_box.py` |
| `added` | `394` | `7,490` | `75217c6d4fb0df74ba67ec3e3755072e8d9545f9` | `dc586c1af6d450f4915be55d2a44a46623aca965e8301dc17774b2b93d50acde` | `studies/schur-box-checkerboard-inertia/verification_receipt.json` |

---

## 3. Independent Offline Mechanical Reproduction (CPU-Only)

Executed on an isolated temporary copy in `$HOME/.cache/aletheia-snaps/funi_floors_15_audit/` (`CUDA_VISIBLE_DEVICES=""`, `HF_HUB_OFFLINE=1`, `PYTHONDONTWRITEBYTECODE=1`, `PYTHON="$HOME/.venvs/aletheia-gpu/bin/python3"` with NumPy `2.5.5` and SymPy `1.14.0` for independent zero-shared-code verification):

- **End-to-End `sh check.sh`:** `RC=0` in `11.478s` (`verification_receipt.json` SHA-256 `dc586c1af6d450f4915be55d2a44a46623aca965e8301dc17774b2b93d50acde` verified via `verify_guards` across all 3 Python `-I` modes).
- **`SHA256SUMS` Manifest:** `sha256sum -c SHA256SUMS` returned **`8/8 OK`** (`RC=0`, `0 B` stderr), covering all `8/8` study sibling files (`README.md`, `benchmark.py`, `check.sh`, `replay.py`, `schur_box.py`, `schur_box_oracle.c`, `test_schur_box.py`, `verification_receipt.json`).
- **5-Way Exact Byte Parity (`Python -I -B`, `Python -I -O -B`, `Python -I -B -W error`, `C11 -O3`, `C11 ASan/UBSan`):**
  - Compiler flags: `-std=c11 -O3 -Wall -Wextra -Werror`, `-std=c11 -O3 -Wall -Wextra -Werror -pedantic`, and `-std=c11 -O2 -Wall -Wextra -Werror -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer` all compiled with **`RC=0`**, **`0` warnings**, **`0 B` stderr**, and **`0` ASan/UBSan findings**.
  - All 5 runs produced byte-identical **`19,436 B`** canonical JSON (`5WAY_ALL_IDENTICAL=True`, **`0 B` stderr** across all 5 runs):
    - `SHA-256`: `ec75ac8a9088b33ccbb5740a5db834881d3537ef5caaff3565b55e9cd772d470` (exact match to `verification_receipt.json` `replay_sha256`, `README.md`, and `PR_15_BODY.md`)
    - Timings: `py_ib=190.3 ms`, `py_iob=172.5 ms`, `py_ibw=186.2 ms`, `c_o3=85.3 ms` (`benchmark.py --report`: `77.1 ms` C11 vs `115.5 ms` Python), `c_asan=1144.3 ms`.
- **Unit & Semantic Mutation Suite (`35/35` across all 3 `-I` modes):**
  - `python3 -I -B test_schur_box.py`: `RC=0` (`0.505s`, `35/35 OK`)
  - `python3 -I -O -B test_schur_box.py`: `RC=0` (`0.476s`, `35/35 OK`, `24/24` semantic mutation tests passing under `-O`)
  - `python3 -I -B -W error test_schur_box.py`: `RC=0` (`0.488s`, `35/35 OK`)
- **Per-Process Peak RSS (`os.wait4` `ru_maxrss`):**
  - All production & Python runs well under `<250 MiB`: `oracle_o3=15.05 MiB`, `py_replay=21.86 MiB`, `py_bench_check=24.18 MiB`, `py_tests=30.54 MiB`, `py_bench_report=34.89 MiB`, `cc_o3=167.79 MiB`, `cc_asan=178.54 MiB`.
  - ASan-instrumented binary `oracle_asan` peaked at `269.36 MiB` due to AddressSanitizer's default 256 MiB quarantine buffer over BigInt/Poly allocations (`0` leaks, `0` sanitizer errors).
- **Zero-Shared-Code Numerical Claim Verification (`checkerboard.py` + SymPy `charpoly`/`count_roots` vs `verification_receipt.json` and `README.md`):**
  - **Interior buckling pocket (`f in [40, 120] mm`, 4-bay `(1, 0, 1, 0)`):** All `17/17` uniform 5 mm grid points independently confirmed exact `(4, 0, 0)` with float64 min eig `+0.5024953504` (`+0.5025`); exact witness `f = 29/400 m` (`72.5 mm`) independently confirmed exact `(3, 0, 1)` (`det < 0`); `certify_slab_box` returned `BIFURCATION_WITNESS` (`2` subboxes, `depth = 4`, `17.2 ms`), `certify_slab_box_congruent` returned `BIFURCATION_WITNESS` (`11` subboxes, `depth = 7`).
  - **3 near-singular float64 traps (`live = 2`, `tie = 900000`, `column = 100000`):**
    - `T1` (`160 mm`, `94540658352371 / 3125000000000`): SymPy exact `(3, 0, 1)` (`det < 0`) vs float64 assembled `+1.847e-13` `(4, 0, 0)` & rounded-K `+9.920e-14` `(4, 0, 0)`.
    - `T2` (`155 mm`, `13876383689149783 / 500000000000000`): SymPy exact `(4, 0, 0)` (`det > 0`) vs float64 assembled `-4.493e-13` `(3, 0, 1)` & rounded-K `-2.598e-13` `(3, 0, 1)`.
    - `T3` (`153 mm`, `13396864865328993 / 500000000000000`): SymPy exact `(3, 0, 1)` (`det < 0`) vs float64 assembled `+5.915e-13` `(4, 0, 0)` & rounded-K `-1.560e-13` `(3, 0, 1)`.
  - **2-bay exact wall crossing (`dead = 768007722962 / 24886693125 ~= 30.860176`):** With `tie = 900000, column = 100000` (from `replay.py:177-183`), SymPy confirms `det(K) == 0` identically and `((2, 0, 0), (1, 1, 0), (1, 0, 1))` for both `(1, 1)` and `(1, 0)` (see `M3` for omitted `tie`/`column` in `README.md:46`).
  - **4D tolerance box (`dead in [8,10]`, `live in [42,48]`, `rise in [275,295] mm`, `bending in [2350,2550]`):** Certified `(4, 0, 0)` in `1` subbox, `depth = 0`, `14.2 ms`.
  - **Sylvester congruence nulls:** `100/100` (`seed=20261214`, `dim=2..5`, `P=LU`) exact invariant; `24/24` (`100%`) vs `10/24` (`41.7%`) on ill-conditioned `P=(LU)^4` confirmed live via `benchmark.py --report`; all `13/13` replay box summaries match `verification_receipt.json` 100%.
- **Hygiene, AST & Data Integrity Scan:**
  - `WEIGHTS=0`, `WC_PRIV=0`, `CRLF=0`, `PYCACHE_ARTIFACTS=0`, `JSON_DUPS=0` (both `verification_receipt.json` and `replay.py` output).
  - Python AST: **`0` bare `assert`s** (`ast.Assert == 0`) across all 4 study Python files; **`0` float literals and `0` `float()` calls** in `schur_box.py` and `replay.py`; **`0` floating-point tokens** (`C11_FLOAT_TOKENS=0`) in `schur_box_oracle.c`.
  - `0` secrets, `0` `/home/<user>` or `/Users/<user>` paths, `0` internal IDs (`EXP-*`, `SOP-*`, `LPI-*`, `WEAVE-*`, `AUDIT-*`, `#7xxx`), `0` AI model names across all `10` added PR files and `PR_15_BODY.md` (see `I5` on domain-local `T1_false_safe_f160`..`T3_false_safe_f153` trap IDs).

---

## 4. Merged Findings & Nits (Blinded Reviewer + Independent Verification)

| # | Severity | Source | Verified Location | Finding & Concrete Evidence |
| :---: | :---: | :---: | :--- | :--- |
| **M1** | **minor** | Blinded + Mech | `studies/schur-box-checkerboard-inertia/schur_box.py:597`, `studies/schur-box-checkerboard-inertia/schur_box_oracle.c:2761` | **Boundary-wall endpoint range check divergence (`<=` vs `<`):** Python `schur_box_certify` allows a wall at a box endpoint (`box[0].lo <= wall_q <= box[0].hi`), emitting a 3-tuple `(left, wall, right)` even when one half-interval is empty inside the box, whereas C11 `certify_slab_box` rejects endpoint walls (`bq_cmp(wall_q, &lo) <= 0 \|\| bq_cmp(wall_q, &hi) >= 0 -> die("SCHUR_WALL_RANGE")`). Unaffected on all 13 canonical replay cases (`B2` wall `~30.8602` is strictly interior to `[30, 32]`), so 5-way parity holds. |
| **M2** | **minor** | Blinded + Mech | `.github/workflows/schur-box-checkerboard-inertia.yml:36`, `studies/schur-box-checkerboard-inertia/check.sh:2`, `studies/schur-box-checkerboard-inertia/README.md:66` | **Unused `sympy==1.14.0` dependency in CI and reproduction docs:** The workflow installs `sympy==1.14.0 'numpy>=2,<3'` and `check.sh:2` / `README.md:66` ask for an interpreter "with SymPy and NumPy", yet AST import inspection confirms zero `sympy` imports across all four study Python modules plus `checkerboard.py` and `verify_guards.py` (only `numpy` is imported in `benchmark.py`). |
| **M3** | **minor** | Mech | `studies/schur-box-checkerboard-inertia/README.md:46`, `PR_15_BODY.md:19`, `studies/schur-box-checkerboard-inertia/replay.py:177-183,260-264` | **Omitted `tie`/`column` parameters in 2-bay wall-crossing prose:** `README.md:46` lists `(f = 153 mm, live = 0, dead in [30, 32])` for the exact wall `dead = 768007722962 / 24886693125`, omitting `tie = 900000, column = 100000` (and pattern `(1, 1)`). Independently verified via SymPy: with `tie = 900000, column = 100000`, `det(K) == 0` identically; with default `Slab()` (`tie = 930000, column = 30000`), `det(K) = -109050868912881664/159028734375 != 0` and inertia is `(1, 0, 1)` across `[30, 32]`. |
| **M4** | **minor** | Blinded + Mech | `studies/schur-box-checkerboard-inertia/test_schur_box.py:365-373,529-538` | **Arithmetic-contrast mutants vs live code-injection kills (`m06`, `m22`):** While `m05` (`:355-363`, monkey-patching `_comb_table`) and guard tests (`m02`, `m04`, `m07`, `m08`, `m16`–`m20`, `m23`, `m24`) kill live mutated paths, `m06` (`:365-373`) and `m22` (`:529-538`) compare hand-computed rational expressions (`Q(2) + Q(3)*Q(3)` vs `true_hull.hi`; `num_abs / den_iv.lo` vs `num_abs / den_iv.hi`) rather than injecting the mutation into `bernstein_enclosure` / `certify_slab_box_congruent`. Underlying correctness remains independently covered by exactness tests and C11 5-way parity. |
| **I1** | **info** | Blinded + Mech | `studies/schur-box-checkerboard-inertia/schur_box.py:1071-1160`, `schur_box_oracle.c:2042-2072` | **Cleared-denominator algebra & symmetry reductions verified:** `D_arch`, `beta`, `g1`, `thrust_den`, `tension_den`, off-diagonal `(ka*a)^2`, 3-bay `det1 = 3*beta+g1` / `beta+g1`, and 4-bay `det1 = (2*beta+g1)^2 - 2*beta^2` match `checkerboard.evaluate` identically. |
| **I2** | **info** | Blinded + Mech | `schur_box.py:299-380,529-646,1385-1420` | **Bernstein, Sylvester, wall-division & Gershgorin soundness confirmed:** Pure-integer two-step power-to-Bernstein transform (`base_den > 0`), bordering minors, continuity + Sylvester minor signs, fail-closed quotient check on second wall roots, and conservative congruence Gershgorin `\|E_num\|_max / Delta_lo` (valid for indefinite pivots) are mathematically sound. |
| **I3** | **info** | Blinded + Mech | `studies/schur-box-checkerboard-inertia/schur_box_oracle.c:1-3707` | **Genuine independent C11 oracle:** Base-`10^9` `BigInt` with Knuth Algorithm D, `BigRat`, multivariate `Poly`, Bernstein tensor, bordering minors, exact slab assembly, DFS bisection, wall division, unimodular congruence, and 64-bit Knuth MMIX LCG; zero floats; `-pedantic` + ASan/UBSan clean. |
| **I4** | **info** | Mech | `studies/schur-box-checkerboard-inertia/check.sh:21-30` | **RSS profile:** All non-ASan processes stay `<= 178.54 MiB` (`oracle_o3=15.05 MiB`, `py_replay=21.86 MiB`, `py_tests=30.54 MiB`, `py_bench_report=34.89 MiB`); `oracle_asan` reaches `269.36 MiB` solely from ASan's default 256 MiB quarantine buffer (`0` leaks). |
| **I5** | **info** | Mech | `studies/schur-box-checkerboard-inertia/replay.py:293-309`, `verification_receipt.json:115,125,135` | **Trap case naming disambiguation:** `T1_false_safe_f160`, `T2_false_unstable_f155`, and `T3_false_safe_f153` are domain-local Trap 1–3 IDs parallel to `S1..S6`, `U1..U2`, `B1..B2`, `C1..C2`, and `D1`, not internal project/track identifiers. |

---

## 5. Component-by-Component Claim vs Oracle Matrix

| Component | Exact Scope & Witnesses Verified | 5-Way Parity | Independent SymPy / Tests | Status |
| :--- | :--- | :---: | :---: | :---: |
| **Cleared-Denominator Slab Model** | 1–4 bay patterns (`all_7_checkerboard_patterns`), 3-bay & 4-bay symmetry cancellations, box-wide `q(x) > 0`, thrust `> 0`, tie tension `> 0` (`D1` violation) | Exact | Confirmed (`35/35`) | EXACT |
| **Interior Buckling Pocket (`C1`)** | `f in [40, 120] mm` `(1,0,1,0)`: `17/17` float64 grid points PD (`min eig +0.5025`); exact witness `f = 29/400 m` `(3, 0, 1)` (`2` subboxes, `depth = 4`; congruent `11` subboxes, `depth = 7`) | Exact | SymPy confirmed | EXACT |
| **3 Near-Singular Float64 Traps (`T1`–`T3`)** | `160 mm` `(3,0,1)` vs `+1.847e-13`; `155 mm` `(4,0,0)` vs `-4.493e-13`; `153 mm` `(3,0,1)` vs `+5.915e-13` / `-1.560e-13` | Exact | SymPy confirmed | EXACT |
| **2-Bay Exact Wall & 4D Tolerance Box** | Wall `768007722962/24886693125` (`((2,0,0),(1,1,0),(1,0,1))` in 1 step; `M3` doc nit on `tie`/`column`); 4D box `(4,0,0)` in `1` subbox, `depth = 0` | Exact (`M1` edge) | SymPy confirmed | PASS_WITH_NITS |
| **Sylvester Congruence Null** | `100/100` (`dim=2..5`, `P=LU`); `24/24` in 5-way parity; `24/24` (`100%`) vs `10/24` (`41.7%`) float64 on `P=(LU)^4` | Exact | Live verified | EXACT |
| **CI, Manifest, Tests & Hygiene** | `2/2` live GitHub CI GREEN, `8/8` `SHA256SUMS` OK, `10/10` git-blob-SHA exact, `35/35` tests (`24/24` under `-O`), `WEIGHTS=0`, `WC_PRIV=0`, `0` leaks | Exact | `M2`, `M4` nits | PASS_WITH_NITS |

---

## 6. Blinded Reviewer Telemetry & Coverage Confirmation

- **Invocation:** `vibe 3.2.1`, model `mistral-large-4-0`, `--thinking low --enabled-tools read_file --auto-approve --trust --max-turns 35 --time-limit 360 --output text`.
- **Execution:** `VIBE_RC=0`, `outcome=finished`, `started_at=2026-12-14T05:30:15.114691Z`, `ended_at=2026-12-14T05:32:31.064219Z` (`2m16s`), `steps=9`, `input_tokens=593,300` (`cached_input_tokens=488,448`), `output_tokens=11,354`, `total_tokens=604,654`, `cost_usd=0.0`, `50` `read_file` calls executed, `0` bash/shell/write calls executed.
- **Full Coverage:** Reviewer confirmed direct end-to-end reads of all `10/10` PR files (including full chunked reads of `schur_box.py:1-1573` and `schur_box_oracle.c:1-3707`) plus `PR_15_BODY.md`, `checkerboard.py`, `verify_guards.py`, and `MECHANICS.md`.
