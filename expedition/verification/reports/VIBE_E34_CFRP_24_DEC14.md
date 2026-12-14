# Blinded Adversarial RO Audit Report — `aska-physical/cfrp-strengthening#24` (`VIBE-E34`)

- **Target PR:** [`aska-physical/cfrp-strengthening#24`](https://github.com/aska-physical/cfrp-strengthening/pull/24) (`feat/row-lipschitz-krawczyk-cert` -> `main@217220a7792492c40bf33528ddc21dfab5fc4d15`, `1` commit, `11` added files: `10` files under `studies/row-lipschitz-krawczyk-cert/` + `tests/test_row_lipschitz_krawczyk.py`, `+5,642` additions / `0` deletions, `241,946 B` total; **`0` edits** to locked `src/`, `tracks/`, `results/`, `certificates/`, `commitment/`)
- **Audited PR Commit:** `13b9ba16ec473b4a9c0683914c52aef107bdc533` (`state=OPEN`, `isDraft=false`, `mergeable=MERGEABLE`, `WEIGHTS=0`, `WC_PRIV=0`; all `11/11` PR files git-blob-SHA verified bit-exact against GitHub PR files API)
- **Audit Date (UTC):** `2026-12-14`
- **Blinded Reviewer:** `vibe/mistral-large-4-0` (`vibe 3.2.1`, `--model mistral-large-4-0 --thinking low --enabled-tools read_file --auto-approve --trust --max-turns 35 --time-limit 360 --output text`, `CUDA_VISIBLE_DEVICES=""`, `HF_HUB_OFFLINE=1`, `PYTHONDONTWRITEBYTECODE=1`, `26` `file_system.read_file` calls executed covering `100%` of all `11/11` PR files + `4` base context files, `0` bash/shell/write calls executed, 100% blinded `5,547 B` / `52L` prompt mechanically verified `0` model/vendor/tier/CLI/internal-ID/host-path leaks; `VIBE_RC=0`, `outcome=finished`, `1m57s` [`06:11:49.183Z`–`06:13:46.254Z`], `steps=5`, `282,651` input / `178,176` cached / `7,130` output tokens [`289,781` total], `cost_usd=0.0`, `session_id=1ea1f326-4bf5-6e4a-e793-c245d51f9ac0`)
- **Snapshot Lifecycle:** Exported exact `13b9ba16ec473b4a9c0683914c52aef107bdc533` tree into `$HOME/.cache/aletheia-snaps/cfrp_24_audit/` (`ro/` locked `chmod -R a-w` during blinded audit with all `11` PR files + `src/flexure440.py`, `Makefile`, `.github/workflows/verify.yml`, `PR_24_BODY.md`; `work/` for offline execution); post-verdict unlocked (`chmod -R u+w`), purged (`rm -rf`), and removed empty parent `$HOME/.cache/aletheia-snaps/` (`rmdir`, both verified absent). Zero edits to local `cfrp-row-lipschitz-krawczyk` checkout (`git status --porcelain` empty, `HEAD=13b9ba16ec473b4a9c0683914c52aef107bdc533`).
- **Live GitHub CI (`gh pr checks 24 --repo aska-physical/cfrp-strengthening`):** **2/2 GREEN** (`0` failing, `0` pending, `0` cancelled, `0` skipped) — `verify (3.11)` (`32s`, `SUCCESS`, `06:06:34Z`–`06:07:06Z`) and `verify (3.12)` (`23s`, `SUCCESS`, `06:06:34Z`–`06:06:57Z`).

---

## 1. Verdict & Blockers

- **OVERALL VERDICT:** **`PASS_WITH_NITS`** (**`0` blockers**, **`0` majors**, **`3` minors** [`3` blinded+mech], **`5` info** [`3` blinded+mech + `2` mech]; PR `#24` is mathematically, algorithmically, and cryptographically sound across the exact-$\mathbb{Q}$ 4D polynomial lift of ACI 440.2R-17 flexure, row-Lipschitz Krawczyk contraction (`κ < 1`, `ρ < r`), irrational $\varepsilon_{fd}$ `isqrt` bracketing with $\eta$ slack propagation, piecewise regime-interior & Clarke-hull kink refusal (`q_Clarke > 1`), standalone zero-float/zero-`malloc` ISO C11 5120-bit stack `BigInt`/`BigRat`/SHA-256 oracle, and independent `--verify` structural+semantic recheck; achieves 5-way bit-exact parity across Python 3x `-I` and C11 `-O3` / ASan+UBSan at `54ba660e2cc9b2a44f0739c1299d599ed120f22598f61f147d2022d59017c695` (`27,059 B`, `0 B` stderr), kills `27/27` semantic mutations under `-I -O -B` across both Python and C11, passes `9/9` `SHA256SUMS`, `make verify` (`12/12`), `make certificates` (zero diff vs locked `commitment/ROOT`), and `2/2` live GitHub Actions CI checks, and is merge-safe as-is with three non-blocking polish nits).
- **Blinded Reviewer (`vibe/mistral-large-4-0`) Verdict:** **`PASS_WITH_NITS`** (`0` blockers, `0` majors, `3` minors, `3` info; all 3 blinded minors independently verified against exact file lines).
- **BLOCKERS:** `None`

---

## 2. Live PR & Git-Blob-SHA Verification (`11/11` Exact Match)

Every added file in `13b9ba16ec473b4a9c0683914c52aef107bdc533` matched GitHub's PR files API `sha` bit-for-bit (`BLOB_SHA_MISMATCHES=0`), with **`0` modifications** to locked `src/`, `tracks/`, `results/`, `certificates/`, or `commitment/`:

| Status | Lines | Bytes | Git Blob SHA-1 | File SHA-256 | Path |
| :--- | ---: | ---: | :--- | :--- | :--- |
| `added` | `14` | `709` | `21e8a3006821540964e846294a1c285f88b766ed` | `677a20ffccdf1640a0fd18a3fdd68fbb619cd647871c5f36ff2dc2d39baddcd4` | `studies/row-lipschitz-krawczyk-cert/NOTICE` |
| `added` | `110` | `13,213` | `bac5274aae470894baba550e88ec4d52d53610fc` | `c57b15d8a2d6097aee975c2e5f7fbcf23c3adf00bc0602458d7cafaee09bac8c` | `studies/row-lipschitz-krawczyk-cert/README.md` |
| `added` | `9` | `726` | `e1b0a65ac12bf506de2488c65ccfa9a07b8d1d8f` | `69b8cf67f95831ff5d34835da5766e7a14d49bc0cc2be336d5e8c98b0c522e70` | `studies/row-lipschitz-krawczyk-cert/SHA256SUMS` |
| `added` | `130` | `27,059` | `c55e95995282acadfc4468a11a151cd7beee3b73` | `54ba660e2cc9b2a44f0739c1299d599ed120f22598f61f147d2022d59017c695` | `studies/row-lipschitz-krawczyk-cert/certificate.txt` |
| `added` | `2,882` | `98,897` | `57f4b9c0911b717133192afe3b5823cc5e74abba` | `5ae964d237eec9d0c9f192ae0edf67475bbf4fac7eb91f914724dca3c0c4063c` | `studies/row-lipschitz-krawczyk-cert/certify.c` |
| `added` | `51` | `2,139` | `bfbea5f3b675a198297ba9d8abacbb2fd4b1afd0` | `e89351ea4f74ede571be8a963dea0142cb1ab0a82fb68354d8dee39bf22b8a93` | `studies/row-lipschitz-krawczyk-cert/check.sh` |
| `added` | `298` | `11,196` | `27b4e4eac436ddcc3fe4661c684f9acd361deca7` | `527d8202aa177e94e70c34061ad94c553a56687fc773ba5dc18a959793e08f63` | `studies/row-lipschitz-krawczyk-cert/compare_float64.py` |
| `added` | `1,525` | `61,134` | `ada403b106be5abc6d0d74f6d32a61a292d5518c` | `0314961e80782d9bc127345cabee6a602b65b4f2da77b9c8ba5d43e26bcce399` | `studies/row-lipschitz-krawczyk-cert/krawczyk_cert.py` |
| `added` | `507` | `22,797` | `893dab1a1eea7af7f7ecd2d326b806b59104d270` | `8927c85b0b0c5df2bab114a4bc9cc2f4688105be3abd53f048f4da3385091ab7` | `studies/row-lipschitz-krawczyk-cert/test_mutations.py` |
| `added` | `57` | `2,034` | `51f7c1d49a1efd832e30bd537d038c52461823c2` | `cced34c7717aa533627603078f4385b1e3d5d1ef203e8c398846314bba261fd5` | `studies/row-lipschitz-krawczyk-cert/verification_receipt.json` |
| `added` | `59` | `2,042` | `1896f5fc55aaae24d5dd6ba99fd662a3d2adae7b` | `e7b3e0de7b1822b65872ca211f0521fa804b036f5fa0e5f7066e90a0caf02bff` | `tests/test_row_lipschitz_krawczyk.py` |

---

## 3. Independent Offline Mechanical Reproduction (CPU-Only, All Processes `< 139 MiB` RSS)

Executed on an isolated temporary copy in `$HOME/.cache/aletheia-snaps/cfrp_24_audit/work/` (`CUDA_VISIBLE_DEVICES=""`, `HF_HUB_OFFLINE=1`, `PYTHONDONTWRITEBYTECODE=1`, strict `< 250 MiB` RAM budget):

- **`SHA256SUMS` Manifest:** `sha256sum -c SHA256SUMS` returned **`9/9 OK`** (`RC=0`, `0.003s`, `17.97 MiB` RSS, `0 B` stderr), covering all `9` sibling study artifacts (`NOTICE`, `README.md`, `certificate.txt`, `certify.c`, `check.sh`, `compare_float64.py`, `krawczyk_cert.py`, `test_mutations.py`, `verification_receipt.json`).
- **ISO C11 Compilation (`0` warnings, `0 B` stdout/stderr):**
  - `cc -std=c11 -O3 -Wall -Wextra -Werror -pedantic`: `RC=0` (`3.185s`, `120.49 MiB` RSS).
  - `cc -std=c11 -O1 -g -Wall -Wextra -Werror -pedantic -fsanitize=address,undefined -fno-sanitize-recover=all -fno-omit-frame-pointer`: `RC=0` (`2.398s`, `123.25 MiB` RSS).
- **5-Way Exact Byte Parity (`--generate` and `--verify`):**
  - All 5 `--generate` runs produced byte-identical **`27,059 B`** / `130L` `certificate.txt` (`SHA-256 = 54ba660e2cc9b2a44f0739c1299d599ed120f22598f61f147d2022d59017c695`, **`0 B` stderr** across all 5):
    - `python3 -I -B`: `0.191s`, `22.67 MiB`; `python3 -I -O -B`: `0.190s`, `22.57 MiB`; `python3 -I -B -W error`: `0.184s`, `22.56 MiB`; `c11 -O3`: `0.147s`, `18.61 MiB`; `c11 ASan/UBSan`: `0.917s`, `18.61 MiB` (stack-only BigInt -> zero ASan heap bloat!).
  - All 5 `--verify` runs returned exact `VERIFIED sha256=54ba660e2cc9b2a44f0739c1299d599ed120f22598f61f147d2022d59017c695` (`81 B` stdout, **`0 B` stderr** across all 5):
    - `py -I -B`: `0.236s` (`22.58 MiB`), `py -I -O -B`: `0.383s` (`22.92 MiB`), `py -I -B -W error`: `0.450s` (`22.94 MiB`), `c11 -O3`: `0.209s` (`18.61 MiB`), `c11 ASan/UBSan`: `1.230s` (`19.30 MiB`).
- **Semantic Mutation Suite (`27/27` Killed Under All 3 Isolated Python Modes), `check.sh`, `compare_float64.py`, `make verify`, & `make certificates`:**
  - `python3 -I -B test_mutations.py`: `RC=0` (`10.781s`, `138.26 MiB`, `6/6` test groups -> `27/27` mutants OK).
  - `python3 -I -O -B test_mutations.py`: `RC=0` (`11.362s`, `137.74 MiB`, `27/27` mutants killed under `-O`, both Python & C11 `--verify`).
  - `python3 -I -B -W error test_mutations.py`: `RC=0` (`12.349s`, `137.24 MiB`, `27/27` mutants OK).
  - `sh check.sh`: `RC=0` (`47.540s`, `137.35 MiB`, `ALL CHECKS PASSED.`).
  - `python3 -I -B compare_float64.py`: `RC=0` (`0.256s`, `24.69 MiB`, `0 B` stderr).
  - `make verify`: `RC=0` (`10.954s`, `136.68 MiB`, `12/12` tests OK including `tests/test_row_lipschitz_krawczyk.py`).
  - `make certificates`: `RC=0` (`0.034s`, `17.52 MiB`, `0 B` stderr); regenerated `commitment/ROOT` (`6c0cad91e9d94394...`), `commitment/SHA256SUMS`, `certificates/SHA256SUMS`, and `certificates/track-1-flexure.json` matched committed locked artifacts byte-for-byte (`4/4` `match=True`).
- **Independent Zero-Shared-Code Exact-$\mathbb{Q}$ Verification vs `certificate.txt`, `verification_receipt.json`, & `README.md`:**
  - Re-implemented ACI 440.2R-17 equilibrium, Hognestad parabolic stress-block `α1β1 = r(1-r/3)`, `isqrt` bracketing, and sign-change verification with zero imports from `krawczyk_cert.py`:
  - **`9/12` `CERTIFIED_SMOOTH` sections (`01`–`08`, `12`):** Every certified `[c_lo, c_hi]` bracket exhibits strict exact sign change `g(c_lo) < 0` and `g(c_hi) > 0` across both `efd_lo` and `efd_hi`; exact `kappa_max` spans `4.523696e-14` (`08`) to `2.001504e-13` (`12`), matching the ceiling-rounded `4.60e-14`..`2.01e-13` reported in `verification_receipt.json` and `README.md`.
  - **`3/12` `KINK_STRADDLING` sections (`09`, `10`, `11`):** Independently verified exact rational roots `c = 8`, `c = 15`, `c = 9` (`g(c) == 0` identically), strict sign changes at `c ± 2^-20`, exact one-sided slopes `(63, 80.43778125)`, `(87, 219.5)`, `(81.52, 71.52)` kip/in, and Clarke hull ratios `q_Clarke = 8.146828157943548`, `3.350574712643764`, `1.398210290827810` (`> 1`).
  - **Section `12` Precision Cliff (`ε_bi = 0.0014375 - 3×10^-20`):** Independently verified `c_lo - 8 = 1.468e-17 > 0` and `0.005 - ε_s,hi = 2.598726e-20 > 0` (`transition`, `φ < 0.90`), while live `src/flexure440.py` reports `c = 8.0`, `ε_s = 0.005000000000000002`, `φ = 0.90` (`PHI_FALSE_0.90`).
  - **Float64 Comparison Claims (`compare_float64.py` vs `README.md:72-76`):** Every live number matches prose verbatim — smooth interior `|Δc| <= 1.78e-15` in; section `06` Newton stalls `80` iters at `residual = 2.4513724383723456e-13` (`2.45e-13`); section `09` Newton gives `debonding` (`c = 7.999999999999998`, `11` iters) vs `crushing` (`c = 8.0`, `9` iters) and Secant `3` flips; section `10` Newton `31`–`37` iters and Secant `3` flips.
  - **Matched 4D Quadratic Null Suite (`65/65`):** Confirmed `50/50` positive systems (`κ < 1`, `ρ < r`, exact root containment) and `15/15` negative controls (`5` `neg_inflated_r` + `5` `neg_ill_cond` with `κ >= 1`; `5` `neg_displaced_c` with `κ < 1`, `ρ >= r`).
- **Hygiene, AST & C11 Source Integrity Scan:**
  - `WEIGHTS=0`, `WC_PRIV=0`, `CRLF=0`, `PYCACHE=0`, `JSON_DUPS=0`.
  - Python AST: **`0` bare `assert`s** across all 4 PR `.py` files; **`0` float literals** and **`0` `float`/`sqrt` calls** in `krawczyk_cert.py` and `tests/test_row_lipschitz_krawczyk.py`.
  - C11 source (comments + string literals stripped): **`0`** occurrences of `float`, `double`, `math.h`, `malloc`, `calloc`, `realloc`, `free`, `alloca`, `assert`, and **`0`** floating-point literals (`C11_FLOAT_LITS=0`).
  - **`0`** secrets, **`0`** `/home/<user>` or `/Users/<user>` paths, **`0`** internal IDs (`EXP-*`, `SOP-*`, `LPI-*`, `T2`, `WEAVE-*`, `AUDIT-*`, `#7xxx`, `KG-*`, `CS-*`, `Track S*`), **`0`** AI model names across all `11` PR files and `PR_24_BODY.md`.

---

## 4. Merged Findings & Nits (Blinded Reviewer + Independent Verification)

| # | Severity | Source | Verified Location | Finding & Concrete Evidence |
| :---: | :---: | :---: | :--- | :--- |
| **M1** | **minor** | Blinded + Mech | `studies/row-lipschitz-krawczyk-cert/test_mutations.py:16-17` | **Stale "26-mutant / 14 end-to-end" docstring count:** Module docstring states `"26 non-tautological semantic mutations (12 API-level mathematical invariants + 14 end-to-end certificate corruptions)"`, whereas the code defines and asserts **27** mutants (`12` API M01–M12 + `15` certificate-tamper M13–M27 at `test_mutations.py:215,333,501`), matching `README.md:91`, `verification_receipt.json:50-54`, and `PR_24_BODY.md:25`. Stale comment only. |
| **M2** | **minor** | Blinded + Mech | `tests/test_row_lipschitz_krawczyk.py:5` | **Same stale "26-mutant" count in CI hook docstring:** States `"and 26-mutant semantic verification suite under isolated -I -O -B mode"`; actual suite executes and asserts `27` mutants. |
| **M3** | **minor** | Blinded + Mech | `studies/row-lipschitz-krawczyk-cert/krawczyk_cert.py:568-581`, `studies/row-lipschitz-krawczyk-cert/certify.c` (`CS_*`), `README.md:5`, `NOTICE:11-12` | **Displaced-concrete area deduction omitted for compression steel ($A'_s$):** Doubly reinforced sections add $+A'_s f'_s$ to compression without subtracting the concrete area displaced by $A'_s$ (e.g., $-f_c(\varepsilon'_s) A'_s$ or $-0.85 f'_c A'_s$). Internally consistent across Python, C11, and `compare_float64.py` (and locked `src/flexure440.py` is singly-reinforced only), so zero soundness defect in the implemented equations; `README.md` / `NOTICE` could note this standard simplifying assumption explicitly. |
| **I1** | **info** | Blinded + Mech | `studies/row-lipschitz-krawczyk-cert/krawczyk_cert.py:864-866` | **Multi-kink label precedence:** If two `KINK_*` issues co-occur on the same box, `kink_type = kink_types[0]` reports the first label only. All 12 benchmark sections hit at most one kink, and `--verify` fail-closed rechecks smooth-refusal and sign-change conditions. |
| **I2** | **info** | Blinded + Mech | `studies/row-lipschitz-krawczyk-cert/compare_float64.py` | **Intentional float64 isolation:** `compare_float64.py` uses binary64 strictly for empirical solver benchmarking and is cleanly isolated from the zero-float certifier (`krawczyk_cert.py` AST-gated by `test_mutations.py`). |
| **I3** | **info** | Blinded + Mech | `studies/row-lipschitz-krawczyk-cert/certify.c:19` | **`<stdlib.h>` include scope:** Included solely for `exit`; stripped-source scan confirms `0` `malloc`/`calloc`/`realloc`/`free`/`alloca`, `0` `float`/`double`/`<math.h>`/float literals, and `0` `assert`. |
| **I4** | **info** | Mech | `studies/row-lipschitz-krawczyk-cert/krawczyk_cert.py:730-735` | **Direct-API `beta1(r_c)` domain guard:** `compute_capacity_intervals` evaluates `(4 - r)/(6 - 2r)` without an explicit `require(r_c.hi < Q(3))` guard; always satisfied on narrow certified boxes (`r_c < 3`), only relevant for hypothetical large direct-API boxes. |
| **I5** | **info** | Mech | `studies/row-lipschitz-krawczyk-cert/krawczyk_cert.py:1286`, `studies/row-lipschitz-krawczyk-cert/certify.c:2655-2658` | **Trailing-newline parsing:** Both `--verify` line readers accept a file missing its final `\n`, though canonical SHA-256 differs and rejects missing-newline inputs on hash verification. |

---

## 5. Component-by-Component Claim vs Oracle Matrix

| Component | Exact Scope & Witnesses Verified | 5-Way Parity | Zero-Shared-Code / Tests | Status |
| :--- | :--- | :---: | :---: | :---: |
| **ACI 440.2R-17 4D Polynomial Lift** | `F0..F3`, `α1β1 = r(1-r/3)`, `isqrt` $\varepsilon_{fd}$ bracket + $\eta$ slack, `M_n`/`φ` (`M3` displaced-concrete scope note) | Exact | Confirmed (`12/12` sections) | PASS_WITH_NITS |
| **9 Smooth Sections (`01`–`08`, `12`)** | Strict sign change `g(c_lo)<0<g(c_hi)`, `κ_max ∈ [4.52e-14, 2.00e-13]`, `ρ < r` | Exact | Confirmed (exact $\mathbb{Q}$) | EXACT |
| **3 Exact Kink Sections (`09`, `10`, `11`)** | Exact `g(8)=g(15)=g(9)=0`, `q_Clarke = 8.15 / 3.35 / 1.40 > 1`, one-sided slopes & sign-change | Exact | Confirmed (exact $\mathbb{Q}$) | EXACT |
| **Section `12` Precision Cliff** | `c_lo - 8 = 1.47e-17`, `0.005 - ε_s,hi = 2.60e-20 > 0` (`transition`, `φ < 0.90`) vs `flexure440.py` `φ = 0.90` | Exact | Live confirmed | EXACT |
| **Float64 Comparison (`compare_float64.py`)** | `06` `80` iters / `2.45e-13` residual; `09` `debonding` vs `crushing` + `3` Secant flips; `10` `31`–`37` iters + `3` flips | N/A (f64) | Live confirmed | EXACT |
| **65 Matched 4D Quadratic Nulls** | `50/50` positive (`κ<1, ρ<r`, `x*` contained); `15/15` negative (`10` `κ≥1`, `5` `κ<1, ρ≥r`) | Exact | Confirmed (5-way + $\mathbb{Q}$) | EXACT |
| **CI, Manifest, Mutations & Hygiene** | `2/2` CI GREEN, `9/9` `SHA256SUMS`, `11/11` blob SHAs, `27/27` mutations (`-I -O -B`), `0` locked edits, `0` leaks | Exact | `M1`, `M2` docstring nits | PASS_WITH_NITS |

---

## 6. Blinded Reviewer Telemetry & Coverage Confirmation

- **Invocation:** `vibe 3.2.1`, model `mistral-large-4-0`, `--thinking low --enabled-tools read_file --auto-approve --trust --max-turns 35 --time-limit 360 --output text`.
- **Execution:** `VIBE_RC=0`, `outcome=finished`, `stop_reason=null`, `error=null`, `started_at=2026-12-14T06:11:49.183394Z`, `ended_at=2026-12-14T06:13:46.254409Z` (`1m57s`), `steps=5`, `input_tokens=282,651` (`cached_input_tokens=178,176`), `output_tokens=7,130`, `total_tokens=289,781`, `cost_usd=0.0`, `26` `file_system.read_file` calls executed, **`0`** bash/shell/write calls executed.
- **Full Coverage (`5,642/5,642` PR lines + `4` base context files):** Journal `action_intent` log independently confirmed contiguous full-file reads of all `11/11` PR files — including `certify.c` (`7` slices covering `1–2,882`), `krawczyk_cert.py` (`4` slices covering `1–1,525`), `test_mutations.py` (`2` slices covering `1–507`), `NOTICE`, `README.md`, `SHA256SUMS`, `certificate.txt`, `check.sh`, `compare_float64.py`, `verification_receipt.json`, `tests/test_row_lipschitz_krawczyk.py` — plus `PR_24_BODY.md`, `src/flexure440.py`, `Makefile`, and `.github/workflows/verify.yml`.
