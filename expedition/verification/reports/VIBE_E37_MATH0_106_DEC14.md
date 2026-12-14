# Blinded Adversarial RO Audit Report — `Foundation-0/math0#106` (`VIBE-E37`)

- **Target PR:** [`Foundation-0/math0#106`](https://github.com/Foundation-0/math0/pull/106) (`feat/strassen-positivstellensatz-converse` -> `main@a308c8d4270c013ff327549eca8f7452deeb33c1`, `1` commit, `17` added files: `16` files under `studies/strassen-positivstellensatz-converse/` + `.github/workflows/strassen-positivstellensatz-converse-ci.yml`, `+6,935` additions / `0` deletions, `306,986 B` total; **`0` edits** to existing repository files or packages)
- **Audited PR Commit:** `3f92aaac0f61d024afe4b95bfe074c9d70dfcb5c` (`state=OPEN`, `isDraft=false`, `mergeable=MERGEABLE`, `mergeStateStatus=BLOCKED` [branch protection awaiting review], `WEIGHTS=0`, `WC_PRIV=0`; all `17/17` PR files git-blob-SHA verified bit-exact against GitHub PR files API)
- **Audit Date (UTC):** `2026-12-14`
- **Blinded Reviewer:** `vibe/mistral-large-4-0` (`vibe 3.2.1`, `--model mistral-large-4-0 --thinking low --enabled-tools read_file --auto-approve --trust --max-turns 35 --time-limit 360 --output json`, `CUDA_VISIBLE_DEVICES=""`, `HF_HUB_OFFLINE=1`, `PYTHONDONTWRITEBYTECODE=1`, `25` `file_system.read_file` calls covering all `18/18` staged files [`6,929/6,935` PR lines = `99.91%`, with `6` single-line off-by-1 chunk boundaries independently verified clean + `28/28` PR body lines], `0` bash/shell/write calls executed, 100% blinded `6,835 B` / `56L` prompt mechanically verified `0` model/vendor/tier/CLI/author/internal-ID/host-path leaks; `VIBE_RC=0`, `outcome=committed`, `87.8s` [`08:08:21.563Z`–`08:09:46.467Z`], `steps=4`, `264,657` input / `115,200` cached / `7,166` output tokens [`271,823` total], `session_id=32506e82-bdb9-4863-d2cd-35d957625aa1`)
- **Snapshot Lifecycle:** Exported exact `3f92aaac0f61d024afe4b95bfe074c9d70dfcb5c` tree into `$HOME/.cache/aletheia-snaps/math0_106_audit/` (`ro/` locked `chmod 0444`/`0555` during blinded audit with all `17` PR files + `PR_106_BODY.md`; `work/` for offline CPU execution); post-verdict unlocked (`chmod -R u+w`), deleted (`rm -rf`), and parent `$HOME/.cache/aletheia-snaps/` removed cleanly via `rmdir` (`SNAP_EXISTS=NO`, `PARENT_DIR=RMDIR_OK`). Zero edits to local `math0` (`HEAD=65c2d758...`) or `math0-strassen-positivstellensatz` (`HEAD=3f92aaac...`) checkouts (`DIRTY=0` on both); `gh` active auth preserved on `ahrazzle`.
- **Live GitHub CI (`gh pr checks 106 --repo Foundation-0/math0`):** **`44/44` `COMPLETED / SUCCESS`** (`0` failing, `0` pending, `0` skipped, `0` cancelled) — including `Strassen Positivstellensatz Converse CI :: Pure-Init Lean 4.36.0, 5-Way C11/Python Parity & 24 Mutants` (`run 49220784208`, `job 151421690362`, pinned `leanprover/lean4:v4.36.0` SHA-256 `2b7ab1ed8b92...`: `STRASSEN_HYGIENE_PASS=1`, `sha256sum -c SHA256SUMS` `15/15 OK`, `lake build` `12/12` jobs with **`0` Lean warnings**, `AXIOM_AUDIT_PASS audited=206 bad=0`, `lake env leanchecker --fresh StrassenPositivstellensatz` `RC=0`, `PARITY_OK sha256=96390730...`, and `test_strassen_pos.py` `24/24` killed across `-I -B`, `-I -O -B`, `-I -B -W error`), `Lean verification :: Build and audit every result`, and CodeQL.

---

## 1. Verdict & Blockers

- **OVERALL VERDICT:** **`PASS_WITH_NITS`** (**`0` blockers**, **`0` majors**, **`1` minor** [`1` mech], **`4` info** [`3` blinded+mech + `1` mech]; PR `#106` is mathematically, formally, and cryptographically sound across its pure-`Init` Lean `4.36.0` library (`204` public / `55` private / `259` total theorems + `110` public definitions across `4` modules + barrel, `0` warnings, `0` `sorry`/`Classical.choice`/`ofReduceBool`/`trustCompiler`, `206/206` declarations audited strictly within `{propext, Quot.sound}`, `leanchecker --fresh` `RC=0`), constructs an exact rational Fourier–Motzkin Farkas dichotomy and denominator-cleared finite-power catalytic Positivstellensatz converse on `TensorProfile`, kernel-verifies both Strassen rank-7 and naive rank-8 `mm222` decompositions (`eval_eq_mm222`, `φ(mm222) ≤ 7`, `7^k < 8^k`), proves pure-`Init` `SumOrGap` Boolean Kronecker linearity `I_N ⊗ derange3` (`weight = 6N`, `rank = 3N`), formalises all five sharpness obstructions, achieves exact 5-way byte parity (`9639073025227ef1ad06f8e03d2ba1c3b6070ade9d16d139d858c167342c9281`, `1,345 B`, `0 B` stderr) across Python 3x `-I` and ISO C11 `-O3`/`ASan+UBSan`, kills `24/24` mutants in all three isolated Python modes, honours Law-4 scope boundaries explicitly without overclaiming Strassen's general infinite-dimensional real Positivstellensatz, passes `15/15` `SHA256SUMS` and `44/44` live CI checks, and is merge-safe as-is with one non-blocking test-suite cleanup nit).
- **Blinded Reviewer (`vibe/mistral-large-4-0`) Verdict:** **`PASS`** (`0` blockers, `0` majors, `0` minors, `3` info — `RatQ.inv` zero-convention note, latent Lean regex hardening in `test_strassen_pos.py`, and `SHA256SUMS` study-dir scoping).
- **BLOCKERS:** `None`

---

## 2. Live PR & Git-Blob-SHA Verification (`17/17` Exact Match)

Every added file in `3f92aaac0f61d024afe4b95bfe074c9d70dfcb5c` matched GitHub's PR files API `sha` bit-for-bit (`BLOB_SHA_MISMATCHES=0`), with **`0` modifications** to any existing file or upstream package:

| Status | Lines | Bytes | Git Blob SHA-1 | File SHA-256 | Path |
| :--- | ---: | ---: | :--- | :--- | :--- |
| `added` | `168` | `7,040` | `f25cddd3f525affb37a5dd21b72e224cd6b6db53` | `6ee73bd518c907301198eea56422ee6208ae47027a02794878eedbbeeabb4fda` | `.github/workflows/strassen-positivstellensatz-converse-ci.yml` |
| `added` | `89` | `10,879` | `cc66eaad4b52b6347e90c49d45d56d53e4fee157` | `86c256e9c60e45419e92d43e33761bf7830030442459857d47fd36fa1343e993` | `studies/strassen-positivstellensatz-converse/README.md` |
| `added` | `15` | `1,394` | `0bf507f33731b37fc0f0c487450e3368df550caa` | `f01118ef67a3997df0af11f22c28440d9aa65a7375692f4fd8808cd942013445` | `studies/strassen-positivstellensatz-converse/SHA256SUMS` |
| `added` | `18` | `925` | `0ddf2f04aa0555f2c50149e7d5da1fbd6affabae` | `260999a4d2752bbbd9fbce55751e686c392c91afd74738e521a931b4893ce88e` | `studies/strassen-positivstellensatz-converse/StrassenPositivstellensatz.lean` |
| `added` | `1,409` | `68,653` | `1849b64dffefc9b66e8ae09caa55bf7e846accf3` | `1c994af07030e255df303a01d9599d7933a478fab0595a42484e7142c99d29dc` | `studies/strassen-positivstellensatz-converse/StrassenPositivstellensatz/FarkasStrong.lean` |
| `added` | `1,032` | `44,192` | `0e60b1f936bc97570f50c86244839ac7f64a97db` | `1039721459a74f98cd5843c1a8753fda47c02fcb389682475bebffbc7e531622` | `studies/strassen-positivstellensatz-converse/StrassenPositivstellensatz/RatQ.lean` |
| `added` | `929` | `45,416` | `05dd8e7e1e301a783f2733d69e031687555d45a2` | `22334fbaab78c00393def94ded2792e62c565f6c8c5ab26efcd5b2853af3413a` | `studies/strassen-positivstellensatz-converse/StrassenPositivstellensatz/StrassenConverse.lean` |
| `added` | `1,015` | `46,032` | `b25dde05c34e61a736a25dde9bd18c2dd5bdfc2d` | `401be00d1462eaf4b6a4b747dcf0f2a85c2204f7e4c4beafd47cd6a9e7102920` | `studies/strassen-positivstellensatz-converse/StrassenPositivstellensatz/SumOrGapStrassenBraid.lean` |
| `added` | `223` | `13,353` | `e07439aa6c71eaf103d26345f928758c42b26d11` | `8ccbea4c425ea4e09e735957b48a97a21d31d9df60a17eca3c4cf890c7b9508e` | `studies/strassen-positivstellensatz-converse/VerifyAxioms.lean` |
| `added` | `1` | `1,345` | `0ce7028ec98a5afed403656e15892527583b54d6` | `9639073025227ef1ad06f8e03d2ba1c3b6070ade9d16d139d858c167342c9281` | `studies/strassen-positivstellensatz-converse/certificate.json` |
| `added` | `6` | `158` | `2bf12fcf8b37d746e9e07348d62e89f1d3fde0e1` | `5dcce71b3cb099c09d1409cf923485d1bb9c75f4a04fc92b63cce821c9ea6d2a` | `studies/strassen-positivstellensatz-converse/lake-manifest.json` |
| `added` | `7` | `183` | `7efb74e212b143339134ce9a92325144fe066cff` | `47a1b7d080f8d69fae0bbae3f87393ba9aba6c937c3bc18f7c0b52a16dce8831` | `studies/strassen-positivstellensatz-converse/lakefile.toml` |
| `added` | `1` | `25` | `00f848359b1cdaf7c12cd6b7acc5b4364752e154` | `582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a` | `studies/strassen-positivstellensatz-converse/lean-toolchain` |
| `added` | `830` | `26,752` | `833e44cf15bc0421be959958d3def493d34d68da` | `6d81d8f3cfc15a537d74e3f481583992bb83c8c962933715502d2a80f93c6cb8` | `studies/strassen-positivstellensatz-converse/src/strassen_pos_cert.c` |
| `added` | `750` | `23,180` | `85c2fb697945974214c9539250290fad518cd58a` | `f19b98c86af121b4c9127f0388cd2576c20d8836cd82d9864cd67eb68adc1bc7` | `studies/strassen-positivstellensatz-converse/strassen_pos_verify.py` |
| `added` | `369` | `15,280` | `95b8d9e955bac219ea5ac3b277e2c1e2cf28b923` | `f5c4f5c1d1d156a178fb9c528f29a3f175ed171591e01a8c65f3b195e8a3db2e` | `studies/strassen-positivstellensatz-converse/test_strassen_pos.py` |
| `added` | `73` | `2,179` | `8bf6c922331e50d911e8a82a1d0a7222b1d45861` | `c629432a22d3bbd6103f71b8aac2d01531997f163093b1152d66d11118632335` | `studies/strassen-positivstellensatz-converse/verification_receipt.json` |

---

## 3. Independent Offline Mechanical Reproduction (CPU-Only, All Processes `<= 83.64 MiB` RSS)

Executed on an isolated temporary copy in `$HOME/.cache/aletheia-snaps/math0_106_audit/work/` (`CUDA_VISIBLE_DEVICES=""`, `HF_HUB_OFFLINE=1`, `PYTHONDONTWRITEBYTECODE=1`, strict `<= 250 MiB` RAM budget; per-process peak RSS measured directly via `os.wait4`):

- **`SHA256SUMS` Manifest:** `sha256sum -c SHA256SUMS` returned **`15/15 OK`** (`RC=0`, `0.003s`, `15.26 MiB` RSS, `0 B` stderr), covering all `15` sibling study files.
- **ISO C11 Compilation (`0` warnings, `0 B` stdout/stderr):**
  - `cc -std=c11 -O3 -Wall -Wextra -Werror -pedantic`: `RC=0` (`1.141s`, `83.37 MiB` RSS).
  - `cc -std=c11 -O1 -g -Wall -Wextra -Werror -pedantic -fsanitize=address,undefined -fno-omit-frame-pointer`: `RC=0` (`0.714s`, `78.59 MiB` RSS).
- **5-Way Exact Byte Parity (`1,345 B` compact JSON stdout, `0 B` stderr across all 5 runs):**
  - All 5 runs produced byte-identical output matching committed `certificate.json` bit-for-bit (`sha256 = 9639073025227ef1ad06f8e03d2ba1c3b6070ade9d16d139d858c167342c9281`):
    - `python3 -I -B strassen_pos_verify.py --json`: `0.050s`, `22.54 MiB` RSS.
    - `python3 -I -O -B strassen_pos_verify.py --json`: `0.047s`, `22.60 MiB` RSS.
    - `python3 -I -B -W error strassen_pos_verify.py --json`: `0.045s`, `22.62 MiB` RSS.
    - `c11 -O3`: `0.0008s`, `15.77 MiB` RSS.
    - `c11 ASan/UBSan`: `0.0084s`, `15.77 MiB` RSS (`0` ASan/UBSan violations, `0` heap allocations).
  - `python3 -I -B strassen_pos_verify.py --check-c11-parity --verbose`: `RC=0` (`1.889s`, `83.64 MiB` RSS, `0 B` stderr, `PARITY_OK`).
- **24-Mutant Semantic Test Suite (`test_strassen_pos.py`, `24/24` Killed Under All 3 Isolated Python Modes):**
  - `python3 -I -B test_strassen_pos.py`: `RC=0` (`1.950s`, `83.42 MiB` RSS, `0 B` stderr, `mutants_killed=24/24`, `ast_c11_lean_hygiene=PASS`, `parity_ok=true`).
  - `python3 -I -O -B test_strassen_pos.py`: `RC=0` (`1.952s`, `83.57 MiB` RSS, `0 B` stderr, `24/24` killed under `-O`).
  - `python3 -I -B -W error test_strassen_pos.py`: `RC=0` (`1.953s`, `83.61 MiB` RSS, `0 B` stderr, `24/24` killed).
- **Static Lean `4.36.0` Theorem & Axiom Audit + Live CI Verification:**
  - Comment- and string-stripped static AST/token audit across all `6` `.lean` files confirmed exact per-module counts matching `README.md`, `PR_106_BODY.md`, and `verification_receipt.json` to the exact integer:
    - `RatQ.lean` (`1,032L`): `123` public / `5` private (`128` total) theorems, `23` pub defs/abbrevs.
    - `FarkasStrong.lean` (`1,409L`): `21` public / `13` private (`34` total) theorems, `20` pub defs/abbrevs.
    - `StrassenConverse.lean` (`929L`): `34` public / `9` private (`43` total) theorems, `34` pub defs/abbrevs.
    - `SumOrGapStrassenBraid.lean` (`1,015L`): `26` public / `28` private (`54` total) theorems, `33` pub defs/abbrevs.
    - `StrassenPositivstellensatz.lean` (`18L`): `0` theorems (barrel module).
    - **Total:** **`204` public / `55` private / `259` total theorems**, **`110` public defs/abbrevs** (`10` structures/instances).
  - Strictly **`0`** occurrences of `sorry`, `admit`, `axiom`, `Classical`, `Classical.choice`, `native_decide`, `ofReduceBool`, `ofReduceNat`, `trustCompiler`, `unsafe`, `implemented_by`, `@[extern]`, `partial`, `opaque`, `noncomputable`, `set_option`, or `Mathlib`. `lake-manifest.json` has `"packages": []`; `lean-toolchain` pins `leanprover/lean4:v4.36.0`.
  - `VerifyAxioms.lean` contains `206` unique `#print axioms` commands covering all `204/204` public theorems (`0` missing) plus `strassenCert` and `naiveCert`.
  - Live GitHub Actions CI (`job 151421690362`, pinned `leanprover/lean4:v4.36.0` SHA-256 `2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb`) verified `lake build` (`Build completed successfully (12 jobs)`, **`0` Lean warnings**), `VerifyAxioms.lean` (`AXIOM_AUDIT_PASS audited=206 bad=0` strictly within `[]` / `[propext]` / `[propext, Quot.sound]`), and `lake env leanchecker --fresh StrassenPositivstellensatz` (`RC=0`, `~43.5s`, `0` errors/warnings).
- **Independent Zero-Shared-Code Exact-$\mathbb{Z}/\mathbb{Q}$ Oracle (Zero Imports from Study Files):**
  - Independently reconstructed Strassen's 7-product bilinear decomposition and the naive 8-product decomposition of `mm222`, verifying exact identity across all `64/64` `(i,j,k) ∈ {0..3}^3` tensor entries, `φ(mm222) ≤ 7`, and strict Kronecker power separation `7^k < 8^k` for `k = 1..5` (`7<8`, `49<64`, `343<512`, `2401<4096`, `16807<32768`).
  - Independently verified all four catalytic cone Farkas cases & tightness:
    - `case_m1_frac` (`x=(0,0,0,1)`, `y=(2,2,2,0)`, move `(4,4,4,7) ⪯ (7,7,7,5)`): algebraically proved `D = 1` forces `1/2 ≤ q ≤ 2/3` (`0` integer solutions, verified `0/1000` for `q ∈ [0,999]`), `D = 2, q = [1]` holds (`(7,7,7,7) ≤ (8,8,8,7)`), and Fourier–Motzkin `D = 3, q = [2]` holds (`(14,14,14,13) ≤ (14,14,14,14)`).
    - `case_m1_fail` (`x=(0,0,0,2)`, `y=(1,1,1,0)`): both `w = (2,0,0,3)` (`29 = 29`, `2 < 6`) and FM `w = (0,0,1/2,3/4)` (`29/4 = 29/4`, `1/2 < 3/2`) are tight valid separators.
    - `case_m2_dom` (`x=(0,0,1,1)`, `y=(19,19,0,0)` under moves `(4,4,4,7) ⪯ (7,7,7,5)` and `(3,3,6,3) ⪯ (5,5,4,4)`): `D = 1, q = [3,5]` saturates all four coordinates identically at `(46,46,42,36)`, while single-move infeasibility is certified separately by `w = (0,0,1,0)` (move 0 alone) and `w = (0,0,0,1)` (move 1 alone).
    - `case_m2_sep` (`y=(18,18,0,0)`): `w = (0,1,7,12)` gives exact move tightness (`116 = 116`, `81 = 81`) and strict gap `18 < 19`.
  - Independently verified `SumOrGap` `derange3 = J_3 - I_3`: exhaustive scan over all `7×7 = 49` nonempty row/col subsets confirmed max valid 1-rectangle area `= 2`, weight `= 6`, disjoint 3-rectangle cover exact; exhaustive scan for `I_N ⊗ derange3` at `N = 1, 2` confirmed `max_rect_area = 2`, `weight = 6N`, `rank = 3N` (plus `weight = 6N` for `N = 3, 4`).
  - Independently verified all five sharpness obstructions: `Z2` parity (`x=(0,2), y=(3,0)`), zero-catalyst collapse (`z=(1,1,1,0)`), signed character `χ(a,b)=a-b` (`χ(0,1)=-1`, order reversal on `(1,0) ≤ (1,2)`, squaring flip `(0,3)^2=(9,0)` vs `(2,0)^2=(4,0)`), non-submultiplicative `ψ_avg(x)=(r1+rank)/2` (`121/4 < 65/2`, flips at `k=4` with `2657/2 > 1296` after `11/2 < 6`, `65/2 < 36`, `407/2 < 216`), and scaling/boundary separation.
- **Hygiene, AST & C11 Source Integrity Scan:**
  - `WEIGHTS=0`, `WC_PRIV=0`, `SYMLINKS=0`, `PYCACHE=0`, `CRLF=0`, `JSON_DUPS=0`.
  - Python AST: **`0` bare `assert`s**, **`0` float literals**, **`0` `/` or `**` operators** across both `.py` files (`math` imported solely for exact `math.gcd`).
  - C11 stripped source: **`0`** occurrences of `float`, `double`, `<math.h>`, `__int128`, `__float128`, `malloc`/`calloc`/`realloc`/`free`, `assert`, or transcendental math calls, and **`0`** floating-point literals; 100% stack-allocated, overflow-checked `int64_t`.
  - **`0`** secrets, **`0`** `/home/<user>` or `/Users/<user>` paths, **`0`** internal IDs (`EXP-*`, `VIBE-*`, `SOP-*`, `CS-*`, `AUDIT-*`, `Track S*`, `#xxxx`), **`0`** AI model/vendor names across all `17` PR files and `PR_106_BODY.md`.

---

## 4. Merged Findings & Nits (Blinded Reviewer + Independent Verification)

| # | Severity | Source | Verified Location | Finding & Concrete Evidence |
| :---: | :---: | :---: | :--- | :--- |
| **M1** | **minor** | Mech | `studies/strassen-positivstellensatz-converse/test_strassen_pos.py:270-287` | **Test `M24` name/comment/assertion mismatch & standalone arithmetic checks (`M22`/`M23`):** `m24_fm_negative_dual_rejected` (`lines 279-287`) is named to test rejection of a *negative dual* certificate (and its comment describes swapping `x_fail` and `y_fail`), yet the body neither swaps `(x_fail, y_fail)` nor tests a negative dual vector — it calls `verify_cone_separator(..., w_neg)` with a negative primal separator weight (`-1/2`), duplicating `M11_boundary_w_negative_coord` (`lines 207-209`, while negative dual multipliers `q < 0` are already covered by `M08_farkas_negative_multiplier` at `lines 193-195`). Likewise, `M22` (`lines 270-272`) and `M23` (`lines 274-277`) evaluate raw inequalities (`int_pow(8,1)*1 <= int_pow(7,1)*1`, `avg_mm4 <= avg_s64`) directly instead of invoking a verifier predicate. Zero soundness impact (the remaining 21 mutants + 5-way parity + Lean proofs cover all mathematical invariants); tightening `M24` to mutate an actual FM dual vector would clean up the test suite. |
| **I1** | **info** | Blinded + Mech | `studies/strassen-positivstellensatz-converse/StrassenPositivstellensatz/RatQ.lean:49-55` | **`RatQ.inv` zero-as-zero total convention:** `RatQ.inv` maps `b.num == 0` to `RatQ.zero` (blinded reviewer noted lines `66-72`; exact definition is `49-55`). Independently verified sound: every inversion theorem (`mul_inv_cancel`, `div_mul_cancel`, `le_div_iff_of_pos`, etc.) carries a `¬ eqv b zero` or `0 < b` guard, with zero unguarded uses in `FarkasStrong.lean` or `StrassenConverse.lean`. |
| **I2** | **info** | Blinded + Mech | `studies/strassen-positivstellensatz-converse/test_strassen_pos.py:90-100` | **Latent Lean hygiene regex gap (zero actual occurrences):** `audit_lean_sources` bans `sorry`, `admit`, `axiom`, `native_decide`, `Classical.*`, `ofReduceBool`, `trustCompiler`, `implemented_by`, and `extern`, but does not match `unsafe`, `partial`, `opaque`, `noncomputable`, or `set_option`. Independent static scan and full-file read confirmed `0` occurrences of all five across all `6` `.lean` files. |
| **I3** | **info** | Mech | `studies/strassen-positivstellensatz-converse/README.md:39`, `PR_106_BODY.md:19` vs `SumOrGapStrassenBraid.lean` | **Two-move braided Pareto witness provenance clarity:** `README.md:39` and `PR_106_BODY.md:19` present the sharp two-move boundary (`y=<19,19,0,0>`, `D=1, q=[3,5]` vs `y=<18,18,0,0>`, `w=(0,1,7,12)`) immediately after the `SumOrGap` Lean theorem bullets. Neither sentence claims a Lean theorem name (and Lean proves the general `m`-move `catalytic_cone_dichotomy` plus the 1-move concrete witness `farkas_scaling_necessity_and_boundary_obstruction`), while that specific 2-move numerical witness is verified in the C11/Python certificate and mutation suite rather than instantiated as an extra theorem in `SumOrGapStrassenBraid.lean`. |
| **I4** | **info** | Blinded + Mech | `.github/workflows/strassen-positivstellensatz-converse-ci.yml:75-76`, `SHA256SUMS`, `src/strassen_pos_cert.c:391-401` | **Manifest scope & C11 defensive `y_last` guard:** (a) `SHA256SUMS` covers all `15` sibling files inside `studies/strassen-positivstellensatz-converse/` (blinded reviewer cited `14`; exact count is `15/15 OK`), intentionally omitting the CI workflow outside the study dir (CI pins all actions by commit SHA and SHA-256-verifies the Lean tarball). (b) In `src/strassen_pos_cert.c:391-401`, `y_last.num <= 0` sets `ok = false` without early return before `rat_div(..., y_last)`, which terminates fail-closed via `die_msg` (exit `2`, never silently passes; an early `return out` matching `strassen_pos_verify.py:226` would be slightly cleaner). |

---

## 5. Component-by-Component Claim vs Oracle Matrix

| Component | Exact Scope & Witnesses Verified | 5-Way / CI | Zero-Shared-Code / Static | Status |
| :--- | :--- | :---: | :---: | :---: |
| **`RatQ.lean` (`1,032L`)** | Constructive unreduced `RatQ` (`den_pos`), ordered field, `bernoulli_ineq`, `archimedean_pow_gt`, `sumFin`, `finSnoc` (`0` `Classical`), `prodDen`/`clearNat` | CI `12/12` `0` warn | Confirmed (`123` pub / `5` priv thms; `I1`) | EXACT |
| **`FarkasStrong.lean` (`1,409L`)** | Certified rational Fourier–Motzkin (`fm_solve`), `farkas_strong_dichotomy`, `conic_farkas_dichotomy`, `nat_cone_farkas_dichotomy`/`_iff` | CI GREEN | Confirmed (`21` pub / `13` priv thms) | EXACT |
| **`StrassenConverse.lean` (`929L`)** | `PreorderedCommSemiring`, `RatSpectralPoint`, catalytic/amortised soundness, `Z2Semiring` & `TensorProfile` converses, `finite_power_catalytic_positivstellensatz` | CI GREEN | Confirmed (`34` pub / `9` priv thms) | EXACT |
| **`SumOrGapStrassenBraid.lean` (`1,015L`)** | `strassenCert` (`R=7`), `naiveCert` (`R=8`), `eval_eq_mm222`, `7^k < 8^k`, `sumOrGap_kron_id_derange3_exact` (`6N`/`3N`), all 5 obstructions | CI GREEN | Confirmed (`26` pub / `28` priv thms; `I3`) | EXACT |
| **`VerifyAxioms.lean` & `leanchecker`** | `206/206` `#print axioms` (`204` pub thms + `strassenCert`/`naiveCert`) strictly within `{propext, Quot.sound}`; `leanchecker --fresh` `RC=0` | CI `bad=0`, `RC=0` | Confirmed (`0` missing, `0` forbidden tokens) | EXACT |
| **C11 & Python Oracles + 24 Mutants** | `strassen_pos_cert.c`, `strassen_pos_verify.py`, `test_strassen_pos.py` (`24/24` killed across `-I -B`, `-I -O -B`, `-I -B -W error`), `0` floats, `0` bare `assert`s | 5-Way Exact (`96390730...`) | Confirmed (`<=83.64 MiB` RSS, `0 B` stderr; `M1`, `I2`, `I4`) | PASS_WITH_NITS |
| **Honest Law-4 Scope Boundary** | Explicitly disclaims Strassen's general infinite-dimensional real Positivstellensatz (Zorn/Hahn–Banach); confines claims to finite rational profiles & finite move cones | Verified (`PR_106_BODY`, `README`) | Confirmed (`0` overclaims) | EXACT |
| **CI, Manifest & Hygiene** | `44/44` CI GREEN, `15/15` `SHA256SUMS`, `17/17` blob SHAs, `WEIGHTS=0`, `WC_PRIV=0`, `0` secrets/paths/internal-IDs/AI-names | Verified | Confirmed | EXACT |

---

## 6. Blinded Reviewer Telemetry & Coverage Confirmation

- **Invocation:** `vibe 3.2.1`, model `mistral-large-4-0`, `--thinking low --enabled-tools read_file --auto-approve --trust --max-turns 35 --time-limit 360 --output json` via `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only`.
- **Execution:** `VIBE_RC=0`, `outcome=committed`, `started_at=2026-12-14T08:08:21.563Z`, `ended_at=2026-12-14T08:09:46.467Z` (`87.8s` wall), `steps=4`, `input_tokens=264,657` (`cached_input_tokens=115,200`), `output_tokens=7,166`, `total_tokens=271,823`, `25` `file_system.read_file` calls executed, **`0`** bash/shell/write calls executed, `session_id=32506e82-bdb9-4863-d2cd-35d957625aa1`.
- **Coverage (`18/18` staged files, `6,929/6,935` PR lines = `99.91%` + `28/28` PR body lines):** All `12` smaller files were read in full single calls (`.github/workflows/strassen-positivstellensatz-converse-ci.yml`, `PR_106_BODY.md`, `README.md`, `SHA256SUMS`, `StrassenPositivstellensatz.lean`, `VerifyAxioms.lean`, `certificate.json`, `lake-manifest.json`, `lakefile.toml`, `lean-toolchain`, `test_strassen_pos.py`, `verification_receipt.json`). The `6` large files were read in chunked slices (`FarkasStrong.lean` `3` slices `1,408/1,409L`, `RatQ.lean` `2` slices `1,031/1,032L`, `StrassenConverse.lean` `2` slices `928/929L`, `SumOrGapStrassenBraid.lean` `2` slices `1,014/1,015L`, `src/strassen_pos_cert.c` `2` slices `829/830L`, `strassen_pos_verify.py` `2` slices `749/750L`); all `6` single-line off-by-1 chunk boundaries (`FarkasStrong:521`, `RatQ:521`, `StrassenConverse:501`, `SumOrGapStrassenBraid:521`, `strassen_pos_cert.c:431`, `strassen_pos_verify.py:401`) were independently inspected and verified clean.
