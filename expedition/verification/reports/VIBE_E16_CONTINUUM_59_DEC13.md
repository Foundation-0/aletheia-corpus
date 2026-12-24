# Blinded Adversarial Audit Report — `Foundation-0/continuum#59` (`VIBE-E16`)

- **Target PR:** `Foundation-0/continuum#59` (`feat/caelis-sleep-resolvent`, `studies/caelis-sleep-resolvent/` + `.github/workflows/verify-caelis-sleep-resolvent.yml`)
- **Audited Commit:** `3505c8404f9e35c9b6dbd1c3973825582542aaa4` (`state=OPEN`, `mergeable=MERGEABLE`, 12 changed files, `9,135` lines)
- **Audit Date (UTC):** `2026-12-13`
- **Blinded Reviewer:** `vibe/mistral-large-4-0` via `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 360` (`--enabled-tools read_file`, 0 bash, 0 model/vendor/tier/CLI/internal-ID hints in prompt; 23 parallel `read_file` tool calls covering **12/12 files, `9,135/9,135` lines (100%)**, `rc=0`, elapsed `103.7s`)
- **Snapshot Lifecycle:** Extracted via `git archive 3505c840` into `$HOME/.cache/aletheia-snaps/cont59_audit/` (`chmod -R a-w`, `PYTHONDONTWRITEBYTECODE=1`, `CUDA_VISIBLE_DEVICES=""`, `<200 MiB` RAM); completely deleted (`chmod -R u+w`, `rm -rf`, `rmdir`) post-verdict.
- **GitHub Actions CI & CodeQL (`gh pr checks 59 -R Foundation-0/continuum`):** **31/31 PASS** (`0` failing, `0` pending, `0` cancelled, `1` skipped `Pages/deploy` on PR):
  - `Verify Caelis Sleep Resolvent (Pure-Init Lean 4.36.0 + Exact-Q + ISO C11) / Pure-Init Lean 4.36.0 + Exact-Q Python + ISO C11 + 88 Mutants` — **PASS** (`run 49160263277`, `1m19s`):
    - `[1/5] Source hygiene` — PASS
    - `[2/5] Python exact arithmetic and 88-mutant suite` (`-I -B`, `-I -O -B`, `-I -B -W error`, byte-identical `cmp`) — PASS
    - `[3/5] Optimized ISO C11 and kernel rates` (`-O3 -std=c11 -Wall -Wextra -Werror -pedantic`, byte-identical `cmp`, `12.07 cert/s`, `faddeev4_wt_nrem_f64 10.94 Mops/s`, `schmitt_cayley_su2_64step 3.29 Mtraj/s`) — PASS
    - `[4/5] Address and undefined behavior sanitizers` (`-O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all -no-pie`, byte-identical `cmp`) — PASS
    - `[5/5] Lean build, environment-wide zero-axiom audit, and fresh kernel replay` — PASS: `THEOREMS=234 PUBLIC_CONSTANTS=357 ALL_THEOREMS=594 AXIOMS=[] (SUMMARY ALL_THMS=594 PUB_THMS=357 EXPLICIT_PUB=234 WITH_AX=0)` + `leanchecker --fresh CaelisSleepResolvent` -> `PASS all five stages`
  - `CodeQL` + `CodeQL/Analyze (actions, c-cpp, javascript-typescript, python)` — **5/5 PASS**
  - `Pages/build` and all sibling repository verification workflows — **PASS**

---

## 1. Verdict & Blockers

- **VERDICT:** **`PASS_WITH_NITS`** (`0` blockers; 100% file & line coverage by blinded reviewer; all mathematical, formal, Python, ISO C11, mutation, attribution, and hygiene gates verified; `2` minor cosmetic/style nits + `2` informational observations)
- **BLOCKERS:** `None`

---

## 2. Independent Static Cross-Check (Read-Only on `3505c840` Snapshot)

Verified directly against the extracted `3505c840` snapshot before deletion (`PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES=""`):
- **Lean 4.36.0 Pure-`Init` Inventory (`lean/CaelisSleepResolvent.lean`, `lean/VerifyAxioms.lean`):**
  - `lean-toolchain`: `leanprover/lean4:v4.36.0`; `lake-manifest.json`: `"packages": []` (zero Mathlib/external deps).
  - Source declarations: **`234` explicit public theorems** + `198` explicit private theorems (`432` explicit theorem declarations; `594` total elaborated theorem constants including compiler-generated equational/auxiliary lemmas).
  - `VerifyAxioms.lean`: **`357` unique `#print axioms` commands** (`0` explicit public theorems missing; covers all `234` explicit public theorems + `123` compiler-generated public theorem constants).
  - Forbidden Lean constructs (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `@[extern`, `partial`): **`0` hits** in non-comment code. Polynomial witness certificates use kernel-checked `decide +kernel` (99 occurrences), not `native_decide`.
- **Python Exact-$\mathbb{Q}$ Reference (`python/verify_caelis_sleep_resolvent.py`, 1,085 lines):**
  - AST audit: **`0` bare `assert`s**, **`0` `float`/`complex` literals**, **`0` `float()` calls**, stdlib-only exact imports (`argparse`, `fractions`, `json`, `pathlib`, `sys`).
  - Uses explicit fail-closed `require()` raising `VerificationError`; `MUTANTS_TOTAL = 88` (`1..22` Family 1, `23..46` Family 2, `47..68` Family 3, `69..88` Family 4) with pre/post restored-control equality check (`res_pre == res_post`).
- **Strict ISO C11 Verifier (`src/caelis_sleep_resolvent_cert.c`, 2,735 lines):**
  - **`0` `__int128`**, **`0` `typeof`/`asm`/`__attribute__`** GNU extensions; standard C11 headers only (`inttypes.h`, `limits.h`, `math.h`, `stdbool.h`, `stdint.h`, `stdio.h`, `stdlib.h`, `string.h`, `time.h`) with `_Static_assert(INT_MAX <= INT64_MAX, ...)` (`:4,20`).
  - Arbitrary-precision chunked-slab arena bignum/rational engine (`bi_divmod_abs` `:415`, `rat_norm` `:633`) computes and emits `certificate.json` programmatically (`emit_json` `:2190-2246`) with byte-identical parity to Python.
  - Floating-point (`double`) is strictly isolated to the optional `--bench` throughput routine (`:2253-2679`), disjoint from the exact certificate path.
- **Hygiene & Attribution Scan (all 12 files):**
  - **`0` host/user paths** (`[REDACTED_SECRET:unix_home_path]`, `[REDACTED_SECRET:macos_users_path]`), **`0` secrets/credentials**, **`0` internal tracking IDs** (`Track S*`/`EXP-Q*`/`KG-*`/`SOP-*`/`CS-*`/`AUDIT-*`/`#45xx`), **`0` AI/vendor/tooling mentions**.
  - `README.md:27-30` gives explicit `N0` prior-art attribution (`El Alaoui & Mahoney 2015`, `Elmeligy, Pashine & Schwarz 2026 arXiv:2611.22070`, `Fachechi, Agliari & Barra 2019 arXiv:1810.12217`, `Stojnic 2026 arXiv:2612.07754`, `Pimentel et al. 2016`, `Raccuglia et al. 2019`) and clear formal scope boundaries in direct, non-promotional technical prose.

---

## 3. Nits & Observations (Blinded Reviewer + Cross-Check)

| Severity | Source | Location | Finding & Cross-Checked Assessment |
| :---: | :---: | :--- | :--- |
| **minor** | Blinded + Cross-Check | `python/verify_caelis_sleep_resolvent.py:11,637` & `src/caelis_sleep_resolvent_cert.c:7` | Comments/docstrings refer to `"Cnidarian bond-Laplacian"`, whereas `README.md:19,29` and `CaelisSleepResolvent.lean` attribute the bond-Laplacian law directly to Elmeligy, Pashine & Schwarz (`arXiv:2611.22070`) without using `"Cnidarian"`. Harmless prose inconsistency in code comments only; optional wording alignment if desired. |
| **minor** | Blinded + Cross-Check | `src/caelis_sleep_resolvent_cert.c:2190-2246` | `emit_json` calls `fputs`/`fputc`/`fprintf` without per-call return checks (whereas `emit_r` at `:2174,2180` checks `fprintf < 0`). Safe in practice because `main` immediately checks `if (ferror(fp) || fflush(fp) != 0)` at `:2721` and `fclose(fp) != 0` at `:2729`, failing closed on any stream write error. |
| **info** | Blinded (Resolved by CI) | `lean/CaelisSleepResolvent.lean` (13 sites, e.g. `:1800,1821,2088,2628,3615`) | Blinded read-only reviewer noted bare `decEq` calls and flagged that zero-axiom status could not be executed locally in RO mode. Confirmed resolved by live CI run `49160263277`: all `decEq` instances resolve constructively to `Int.decEq` with **`WITH_AX=0` across all `594/594` theorem constants**, `357/357` `#print axioms` checks, and `leanchecker --fresh` exit `0`. |
| **info** | Blinded + Cross-Check | `src/caelis_sleep_resolvent_cert.c:2253-2679`, `README.md:30` | `--bench` path uses `double` by design for single-host throughput reference timings; completely disjoint from the exact bignum/rational certificate path and explicitly disclaimed in `README.md:30`. |

---

## 4. Audit Matrix (All 5 Required Areas)

| Audit Area | Blinded Status | Cross-Checked Evidence (`3505c840`) |
| :--- | :---: | :--- |
| **1. Lean 4.36.0 Soundness, Non-Vacuity & Axiom Hygiene** | **PASS** | Pure-`Init` (`lean-toolchain:1`, `lake-manifest.json:3` `"packages": []`). Explicit guards (`SolvesPos` `:1183`, `solves_unique` `:1921`, `ridge_resolvent_decode` `:2011`, `solvesPos3/4` `:2542,2545`, `mode_rational_increasing` `:2578`, `dim_ceiling` `:2851`, `psd_rank_factor` `:3079`, `effective_rank_ceiling` `:3137`, `ground_positive` `:3453`, `weighted_cauchy_eq_iff` `:3634`, `importance_unique` `:3649`, `cayley_matrix_orthogonal` `:3854,3860`, `cayley_matrix_equiv_quat` `:3866`, `dwell_active/locked` `:3982,3998`, `family1_determinants` `:4203`). `0` `sorry`/`admit`/`axiom`/`native_decide`; CI confirms `234` explicit public / `357` `VerifyAxioms.lean` / `594` total theorem constants with `AXIOMS=[]` + `leanchecker --fresh`. |
| **2. Exact Python Reference (`int`/`Fraction`)** | **PASS** | `verify_caelis_sleep_resolvent.py:1-1085`: `0` bare `assert`s, `0` floats, stdlib-only exact arithmetic, fail-closed `require()`, genuine independent computations (Gaussian elimination, Faddeev-LeVerrier, `4x4` matrix Cayley vs Hamilton quaternion parity on every active step), `88/88` genuine semantic single-site mutants killed (`0` survivors) + restored control pass. |
| **3. Strict ISO C11 Verifier** | **PASS** | `caelis_sleep_resolvent_cert.c:1-2735`: `0` `__int128`, `0` GNU extensions, `_Static_assert(INT_MAX <= INT64_MAX)`, arena bignum/rational arithmetic with overflow/div-by-zero guards, `88/88` mutants killed, byte-identical `certificate.json` parity under `-O3 -std=c11 -Wall -Wextra -Werror -pedantic` and ASan/UBSan (`-fno-sanitize-recover=all`). |
| **4. Harness (`check.sh`), Mutation Suite & CI Workflow** | **PASS** | `check.sh:1-310`: `set -euo pipefail`, temp-dir trap cleanup, 5 stages enforcing AST hygiene, 3-mode Python parity, C11 `-O3` + ASan/UBSan parity, env-wide Lean axiom audit (`234/357/594`), `VerifyAxioms.lean`, and `leanchecker --fresh`. `.github/workflows/verify-caelis-sleep-resolvent.yml:1-61`: SHA-pinned actions, `permissions: contents: read`, `persist-credentials: false`, SHA-256 verified Lean `4.36.0` tarball. |
| **5. Attribution, Hygiene & Prose (`README.md`)** | **PASS** | Honest `N0` prior-art citations (`arXiv:2611.22070`, `arXiv:2612.07754`, `arXiv:1810.12217`, El Alaoui & Mahoney 2015, Pimentel 2016, Raccuglia 2019), explicit formal scope boundaries, `0` internal IDs/host paths/secrets/AI mentions, restrained direct technical prose. Minor comment nit (`"Cnidarian"` in Python/C headers). |

---

## 5. Raw Blinded Reviewer Transcript (`vibe/mistral-large-4-0`, Verbatim Verdict Excerpt)

- **Log artifact:** `$HOME/Projects/expedition/scratch/LOG_VIBE_E16_CONT59_DEC13.jsonl` (`483,641 B`, 23 `read_file` tool calls, `12/12` files read in full, `0` truncated unread tails)
- **Extracted report:** `$HOME/Projects/expedition/scratch/VIBE_E16_RAW_REPORT.md` (`6,222 chars`)
- **Blinded Verdict:** `PASS_WITH_NITS` (`Blockers: None`)
