# VIBE-E10 Blinded European RO Audit — Wave-14 PRs (`rigid-realizations#27` & `math0#103`)

- **Targets:**
  1. `Foundation-0/rigid-realizations#27` (`feat/harmonic-lp-poincare-hopf`, commit `410f2625568369918f4a96f330860709d7125a82`, `OPEN`, `20` files, `17,963L` / `499,007 B`)
  2. `Foundation-0/math0#103` (`feat/h34-equitable-partition-21`, commit `2a273d5d25a1c200a0fc60b6581a94dd9ae08e2f`, `OPEN`, `13` files, `6,774L` / `306,560 B`)
- **Auditor / Runs:** `vibe` `3.2.1` / `mistral-large-4-0 --read-only` via plugin `scripts/ext_worker_run.py` (`--thinking low --enabled-tools read_file --time-limit 360`, 0 bash tools, strictly blinded prompts with 0 model/vendor/tier/CLI names and 0 internal IDs, running in one isolated RO snapshot `$HOME/.cache/aletheia-snaps/w14_audit/`):
  - **Batch 1 (`rigid_pr27`):** `cli=vibe rc=0`, `95.6 s`, `30` `read_file` calls covering `20/20` files (100% end-to-end on all 16 Lean/C11/Python/test/README/workflow/manifest/summary files + headers/schemas/samples/tails of all 4 rational-coordinate JSON certificates).
  - **Batch 2 (`math0_pr103`):** `cli=vibe rc=0`, `83.1 s`, `16` `read_file` calls covering `13/13` files **100% end-to-end** (`HammingH34Equitable.lean` `L1..3954` in 4 contiguous 1,000-line slices, 0 skipped lines).
  - **Independent Local RO Cross-Checks (`CUDA_VISIBLE_DEVICES=""`, `PYTHONDONTWRITEBYTECODE=1`):** AST zero-assert / float / operator checks, regex public-hygiene scans, Lean static declaration/token reconciliation, C11 compilation (`-O3` + `-fsanitize=address,undefined` into temporary directory outside RO snapshot), 3-mode isolated Python parity (`-I -B`, `-I -O -B`, `-I -B -W error`), and full mutation suites (`47/47` & `50/50`). Local `MemAvailable` was `2.2–2.8 GiB < 8 GiB`, so local Lean builds were properly skipped per Host Guard (`K-06`), relying on live GitHub Actions logs plus static Lean audits.
- **Snapshot Cleanup:** `$HOME/.cache/aletheia-snaps/w14_audit/` unlocked (`chmod -R u+w`), deleted (`rm -rf`), and verified absent (`SNAPSHOT_PURGED_OK`).

## Summary Verdict Table

| PR | Head Commit | Files Read | Blinded Vibe Verdict | Live GitHub CI (Non-Blocking) | Combined Verdict | Key Blocker / Nits |
|---|---|---:|---|---|---|---|
| `Foundation-0/rigid-realizations#27` | `410f26255683` | `20/20` | `PASS_WITH_NITS` | **2/4 FAIL** (`python-and-c11-verify` PASS ×2; `lean-pure-init-verify` **FAIL ×2**: `49120181392`, `49120198401`) | **`FAIL`** *(1 CI BLOCKER; 0 math/hygiene blockers)* | **BLOCKER:** `.yml:70-72` comment-blind `\baxiom\b` regex crashes CI on `ExactArith.lean:3,9` (`zero-axiom`), blocking `#print axioms`; `.yml` also omits `leanchecker --fresh`. **NITs:** `README.md:3,42` `m_1=49` vs `46` (`91=2·46-1`); `harmonic_cert.c:1519` `-Wpedantic` array-qualifier mismatch; workflow hardening (`@v4`/`@v5`, unhashed `elan-init.sh`, no `permissions`/`timeout-minutes`). |
| `Foundation-0/math0#103` | `2a273d5d25a1` | `13/13` (100%) | `PASS_WITH_NITS` | **PASS** (`Pure-Init Lean 4.36.0, ISO C11 & 3x -I Python Parity` `49120088675` `2m43s` + `CodeQL`; `30` PASS, `0` FAIL, `11` unrelated repo workflows pending) | **`PASS_WITH_NITS`** *(0 BLOCKERs; merge-safe)* | **0 BLOCKERs.** **NITs:** `.gitignore:7` no-op `!axiom_audit.log`; `test_hamming_h34_equitable.py:290-309` Group 6 (`6/50`) checks `mut_cert != live_cert` directly; `README.md:51` C11 refuter nodes (`57/28/44`) vs `certificate.json:112-125` Python nodes (`23/22/18`). |

---

## PR 1: `Foundation-0/rigid-realizations#27` (`feat/harmonic-lp-poincare-hopf`)

- **Combined Verdict:** **`FAIL`** (1 CI Blocker; blinded static Vibe verdict: `PASS_WITH_NITS`; 0 mathematical, exactness, or public-hygiene blockers).

### 1.1 Live GitHub CI — `[BLOCKER-CI]`
- `python-and-c11-verify`: **SUCCESS** on both `push` (`runs/49120181392/job/151099472889`) and `pull_request` (`runs/49120198401/job/151099528113`).
- `lean-pure-init-verify`: **FAILURE** on both `push` (`runs/49120181392/job/151099473250`) and `pull_request` (`runs/49120198401/job/151099528462`):
  - `lake build` succeeds cleanly across all 4 modules (`Build completed successfully (12 jobs)`).
  - Immediately after `lake build`, the inline audit script at `.github/workflows/harmonic-poincare-hopf-lp.yml:70-72` runs `re.search(rf"\b{re.escape(banned.strip())}\b", text)` without stripping Lean comments and exits `1` with:
    `Forbidden token 'axiom ' found in HarmonicPoincareHopf/ExactArith.lean`
    matching the English words `zero-axiom` / `Zero-axiom` in `ExactArith.lean:3,9`.
  - Because the workflow aborts at line 72, **`#print axioms` (`288` public theorems) never executed on CI**, and the workflow does not invoke `leanchecker --fresh HarmonicPoincareHopf` at all (despite `README.md:11,17,69` stating it passes `leanchecker --fresh`).
  - **Fix required before merge:** Restrict the static scan in `.yml:70-72` to non-comment lines / declaration syntax (e.g., `^\s*axiom\s+` + strip comments), add `leanchecker --fresh HarmonicPoincareHopf` to the workflow, and confirm the `288/288 []` axiom audit passes green on CI.

### 1.2 Lean 4.36.0 Pure-`Init` Mathematical Soundness & Non-Vacuity
- **Toolchain & Purity (`PASS`):** `lean-toolchain` = `leanprover/lean4:v4.36.0`; `lake-manifest.json` has `"packages": []`; `HarmonicPoincareHopf.lean` imports only the four internal modules (`ExactArith`, `PoincareHopf`, `SphericalHarmonics`, `Krawczyk`). Static inspection across all 3,797 Lean lines confirms `0` code-level occurrences of `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `partial`, `extern`, `implemented_by`, `csimp`, `propext`, `Classical`, `Quot`, `funext`, `omega`, `bv_decide`, or custom macros (`propext`/`Quot` appear solely in the header comment at `ExactArith.lean:4`).
- **Declaration Reconciliation (`PASS`):** Exact static count matches `README.md:19-24` for public theorems: `ExactArith.lean` (`204` public, `2` private), `PoincareHopf.lean` (`27` public, `0` private), `SphericalHarmonics.lean` (`21` public, `9` private), `Krawczyk.lean` (`36` public, `11` private) = **`288` public** (`310` including private helpers).
- **Non-Vacuity (`PASS`):** Blinded review confirms `HarmonicMorseSystem` (`PoincareHopf.lean:34-40`), index-lock identities ($N_{\mathrm{real}} = 2m_1 + d_{\mathrm{top}}$, $2m_2 = N_{\mathrm{real}} + d_{\mathrm{top}}$), sign-flip duality, monotone equivalence, $d=6$ thresholds (`PoincareHopf.lean:273-430`), spherical-harmonic dimensions ($\sum_{k=1}^{d-1}(2k+1)=d^2-1$), depressed-cubic traceless Hessian Morse-index bridge (`SphericalHarmonics.lean`), and constructive $3\times 3$ adjugate/Krawczyk contraction, self-map, geometric Cauchy decay $\le q^n r$, uniqueness, and box-disjointness theorems (`Krawczyk.lean`) are mathematically sound and non-vacuous. Classical external hypotheses (Poincaré–Hopf, Bézout, spectral splitting, Banach completeness) are transparently disclosed in `README.md:26` and `Krawczyk.lean`.

### 1.3 Python & C11 Exactness and Mutation Integrity (`47/47`)
- **Zero Bare `assert` (`PASS`):** AST audit confirms `0` `ast.Assert` nodes across `verify_harmonic_krawczyk.py`, `harmonic_lp_solver.py`, and `tests/test_mutations.py`.
- **Zero Verification Floats (`PASS`):** `verify_harmonic_krawczyk.py` has `0` float literals; `float(...)` calls (`L381,388,401,407,425,475`) occur strictly in exception/stdout formatting after exact `Fraction` comparisons (`lhs / rad` at `L390` is exact `Fraction / Fraction`). Floating-point search in `harmonic_lp_solver.py` is strictly upstream of exact rationalisation and disclosed in `README.md:12,30,88`. In `c/harmonic_cert.c`, `double` appears solely in wall-clock `--bench` timing (`L2049-2068`); exact verification uses dynamic base-$2^{32}$ `BigInt` with overflow-checked `bi_reserve`, strict JSON parsing rejecting float literals/trailing garbage/negative denominators/`int64` overflow, and full init/free cleanup.
- **Local RO Execution (`PASS`):**
  - C11 (`cc -std=c11 -Wall -Wextra -Werror -O3` and `-O1 -g -fsanitize=address,undefined`): compiled cleanly (`0` warnings) and verified all 4 certificates (`141` boxes, `16.976 ms` `-O3`, `297.179 ms` ASan/UBSan, `0` sanitizer errors, identical verdicts).
  - Python 3-mode parity (`-I -B`, `-I -O -B`, `-I -B -W error`): verified all 4 certificates with identical normalized output (`0.799 s`, `0` warnings).
  - Mutation suite (`tests/test_mutations.py`): killed **`47/47`** (`Layer A = 20/20` Python+C11 cert-tamper parity, `Layer B = 15/15` Python single-site code mutants, `Layer C = 12/12` C11 single-site code mutants) with `rc=0` across all three isolated Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`).

### 1.4 Honest Scope, Reconciliation & Public Hygiene
- **Empirical Scope (`PASS`):** `README.md` table matches `experiment_summary.json` and all 4 certificate JSON headers verbatim (`d5_deg0_c1`: `34/64`, `m1=17, m2=17`; `d6_deg_plus1_c1`: `35/125`, `m1=17, m2=18`; `d6_deg_minus1_c1`: `35/125`, `m1=18, m2=17`; `d6_ico_plus11_c1`: `37/125`, `m1=13, m2=24`; total `157.48 s`). Plateau at `35–37/125` well short of Kintali's `83/125` (`m_1 = 41`) and open status of issue `#26` are reported candidly (`README.md:42`).
- **Public Hygiene (`PASS`):** `0` internal IDs, `0` local host paths (`/home/`, `/Users/`, `/mnt/`, `/root/`), `0` AI/model/CLI names, `0` secrets across all 20 files.

### 1.5 Findings List (`rigid-realizations#27`)
- **`[BLOCKER-CI]` `.github/workflows/harmonic-poincare-hopf-lp.yml:70-72`** — Comment-blind regex `\baxiom\b` crashes `lean-pure-init-verify` on `ExactArith.lean:3,9` (`zero-axiom` / `Zero-axiom`), causing RED CI (`49120181392`, `49120198401`) and preventing `#print axioms` from running; workflow also omits `leanchecker --fresh HarmonicPoincareHopf` claimed in `README.md:11,17,69`.
- **`[NIT]` `studies/harmonic-poincare-hopf-lp/README.md:3,42`** — Line 3 writes `m_1 >= 49` for Maxwell's $n=11$ record and line 42 writes `$n = 11$ ($m_1 = 49$, requiring $N_{\mathrm{real}} \ge 91$ at $d_{\mathrm{top}} = -1$)`; `PoincareHopf.lean:259,264,367-387` proves the Maxwell $n=11$ threshold is `m_1 >= 46` (`2*46 + 10 = 102 > 100 = 10^2`), which yields `N_real >= 2*46 - 1 = 91` (whereas `m_1 = 49` would require `2*49 - 1 = 97`). Clarify `m_1 >= 46` (or `N_real >= 97` if referring to an external `m_1 = 49` record).
- **`[NIT]` `studies/harmonic-poincare-hopf-lp/c/harmonic_cert.c:1519`** — `det3_bigint(&detY, Y_int)` passes `BigInt (*)[3]` to `const BigInt (*)[3]`, failing `-std=c11 -Werror -pedantic` (`invalid use of pointers to arrays with different qualifiers in ISO C before C23`), though clean under the workflow's `-std=c11 -Wall -Wextra -Werror`.
- **`[NIT]` `.github/workflows/harmonic-poincare-hopf-lp.yml:17,19,48,52,70-72,86`** — Actions pinned by mutable tag (`@v4`/`@v5`) instead of commit SHA; no `permissions: contents: read` or `timeout-minutes`; unhashed `curl | sh` install of `elan-init.sh`; static token check omits `unsafe`/`partial`/`extern`/`implemented_by`; inline audit checks only `288` public declarations (not the `22` `private theorem`s directly).
- **`[NOTE]` `python/verify_harmonic_krawczyk.py:381,388,401,407,425,475`** — `float(...)` used purely for diagnostic/summary string formatting; zero impact on exact `Fraction` certification gates.

---

## PR 2: `Foundation-0/math0#103` (`feat/h34-equitable-partition-21`)

- **Combined Verdict:** **`PASS_WITH_NITS`** (`0` BLOCKERs; blinded Vibe verdict: `PASS_WITH_NITS`; merge-safe as-is).

### 2.1 Live GitHub CI (`PASS`)
- `Hamming H(3,4) Equitable Partition Exact CI` / `Pure-Init Lean 4.36.0, ISO C11 & 3x -I Python Parity` (`runs/49120088675/job/151099179316`): **SUCCESS (`2m43s`)**:
  - `HAMMING_H34_CI_HYGIENE_PASS=1`
  - `LEAN_KERNEL_PASS=188/188 AXIOMS=[] LEANCHECKER_FRESH_RC=0` (with exact stdout diff match against committed `axiom_audit.log`)
  - Strict ISO C11 `-std=c11 -Wall -Wextra -Werror -pedantic -O3` + `--bench` + ASan/UBSan: **PASS** (`PASS hamming_h34_cert: IMPOSSIBLE (refuter_nodes d1=57 d2=28 d3=44; shells=60/48/54; k1=36; k3=186/186; std_gc=11/77/89/48)`)
  - 3x `-I` Python parity (`-I -B`, `-I -O -B`, `-I -B -W error`, `cmp -s`) + `11/11` tests (`50/50` mutants) × 3 modes: **PASS**
  - Clean working tree check (`git status --porcelain --untracked-files=all`): **PASS**
- `CodeQL`: **SUCCESS** (overall PR rollup at snapshot: `30 SUCCESS`, `0 FAILURE`, `11` unrelated repo-wide workflows still pending).

### 2.2 Lean 4.36.0 Pure-`Init` Mathematical Soundness & Non-Vacuity (`188/188 []`)
- **Toolchain & Purity (`PASS`):** `lean-toolchain` = `leanprover/lean4:v4.36.0`; `lake-manifest.json` = `"packages": []`; `lakefile.toml` enables `-DwarningAsError=true`; `HammingH34Equitable.lean` (`3,954L`) has **zero imports** (pure default `Init`); `0` `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`partial`/`extern`/`implemented_by`/`csimp`/macros.
- **Exact Axiom Audit (`PASS`):** Static verification confirms exact 1-to-1 ordered match across `188` `theorem` declarations in `HammingH34Equitable.lean`, `188` `#print axioms` lines in `VerifyAxioms.lean`, and `188` lines in `axiom_audit.log` (`188/188` ending in `does not depend on any axioms`), independently confirmed in CI with `leanchecker --fresh HammingH34Equitable`.
- **Non-Vacuity & Central Proofs (`PASS`):**
  - `Vert`, `hammingDist`, `adj`, and `IsEquitable` faithfully encode $H(3,4) = K_4 \square K_4 \square K_4$ and standard equitable partitions with zero extra assumptions.
  - Central contradiction: `two_singleton_three_div_lower_bound` (`L2643`) proves $S_{\equiv 0 \pmod 3}(\pi) \ge 48$ by explicit $\operatorname{Aut}(H(3,4))$ transport to $d \in \{1,2,3\}$ (`d1_exact_sixty_three_div` `L2533` $= 60$, `d2_forty_eight_three_div` `L1868` $\ge 48$, `d3_fifty_four_three_div` `L1964` $\ge 54$); `genetic_code_multiset_no_equitable_partition` (`L2872`) applies `no_equitable_two_singletons_lt_48` (`L2692`) against the exact genetic-code 3-divisible count $3 \cdot 6 + 2 \cdot 3 = 24$ (deficit $24$), grounded as non-vacuous by `std_genetic_code_has_multiset` (`L3936`), `std_genetic_code_not_equitable` (`L3945`), and `std_genetic_code_exact_defects` (`L3948`).
  - Full `k=1,2,3,4` phase diagram verified non-vacuous: `k=1` lower bound `36` (`one_singleton_three_div_lower_bound`, `L3506`), `k=2` sharpness witnesses (`sharpness_d1_60` `L3774`, `sharpness_d2_48` `L3799`, `sharpness_d3_54` `L3821`), `k=3` impossibility over all `186` canonical triples (`no_three_singleton_equitable_partition`, `L3600`), and `k=4` constructive 21-block equitable witness with `0` 3-divisible vertices (`exists_21_block_equitable_4_singletons`, `L3854`).

### 2.3 Python & C11 Exactness, Reconciliation & Mutation Integrity (`50/50`)
- **Zero Bare `assert`, Zero Floats, Zero `/` & `**` (`PASS`):** AST audit confirms `0` `ast.Assert`, `0` float literals, `0` `float()` calls, `0` `ast.Div`, and `0` `ast.Pow` in both Python files; `src/hamming_h34_cert.c` contains `0` `float`/`double` occurrences (integer nanosecond timing via `timespec_get`) and safe bounded `uint64_t` bitmasks (`1ULL << v` for $v < 64$) with zero heap allocations.
- **Local RO Execution (`PASS`):**
  - C11 (`gcc -std=c11 -Wall -Wextra -Werror -pedantic -O3` and `-O1 -g -fsanitize=address,undefined`): `0` warnings, `0` sanitizer errors, identical output (`PASS hamming_h34_cert: IMPOSSIBLE`).
  - Python 3-mode parity (`-I -B`, `-I -O -B`, `-I -B -W error`): `--check --json` output is **byte-identical** across all 3 modes AND **byte-identical** to committed `certificate.json`.
  - Unit & mutation suite (`test_hamming_h34_equitable.py`): **`11/11` OK** (including **`50/50`** single-site mutants across 6 groups) under `-I -B`, `-I -O -B`, and `-I -B -W error`.
- **Reconciliation & Public Hygiene (`PASS`):** Every graph invariant (`64`, deg `9`, `288` edges, `3` triangles), shell bound (`60/48/54`, `k=1: 36`), canonical enumeration (`45+2+16=63`), `k=3` count (`186/186`), sharpness & 21-block witnesses, and genetic-code defect (`11/21` blocks, `77/441` pairs, $L^1=89$, `48`-block refinement) reconciles identically across all files. Public hygiene scan finds `0` internal IDs, `0` local host paths, `0` AI/model/CLI names, and `0` secrets. CI workflow is fully hardened (SHA-pinned actions, `permissions: contents: read`, `persist-credentials: false`, `timeout-minutes: 25`, SHA-256-verified Lean `v4.36.0` tarball, `leanchecker --fresh`, clean-tree gate).

### 2.4 Findings List (`math0#103`)
- **`[NIT]` `studies/hamming-h34-equitable-partition/.gitignore:7`** — `!axiom_audit.log` is a harmless no-op negation (no preceding `*.log` rule).
- **`[NIT]` `studies/hamming-h34-equitable-partition/test_hamming_h34_equitable.py:290-309`** — Group 6 (`6/50` certificate-tamper mutants) mutates a copy of `live_cert` and checks `mut_cert != live_cert` directly rather than passing `mut_cert` into an explicit validator function (reflecting `--check` exact-equality comparison against `certificate.json`; Groups 1–5 `44/50` directly exercise `is_equitable_coloring` and `_check_k3_candidate`).
- **`[NOTE]` `studies/hamming-h34-equitable-partition/README.md:51` vs `certificate.json:112-125`** — `README.md` cites C11 refuter search nodes `57 / 28 / 44` (`d=1/2/3`) while `certificate.json` records Python refuter nodes `23 / 22 / 18`; both are verified exact for their respective implementations (differing branching/pruning order), though explicitly noting the C11 vs Python distinction prevents reader confusion.
- **`[NOTE]` `studies/hamming-h34-equitable-partition/README.md:51`** — Benchmark rates (`~30,660` bundles/s, `~41` refutations/s) are machine-dependent runtime observations.
