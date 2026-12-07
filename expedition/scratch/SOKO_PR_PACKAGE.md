# Staged Local PR Package for `ahrazzle/soko` (Pre-Audit, Local Only)

- **Date:** `2026-12-05`
- **Target Repository:** `https://github.com/ahrazzle/soko` (`isPrivate: false`, `defaultBranchRef: main`, `licenseInfo: null`, `code-scanning/default-setup: not-configured`)
- **Base Commit (`main` / `origin/main` untouched):** `0e3b454d641984372c70e7f7704c31421a92002d`
- **Local Staging Clone:** `$HOME/Projects/expedition/worktrees/soko-pr-prep` (`main` untouched, `0` pushes, `0` GitHub PRs opened, `0` PR comments posted)
- **Hygiene & Conflict Matrix:** `DOT_LAKE=0`, `ELF=0`, `PYCACHE=0`, `MAIN_EXACT=YES`; pairwise `git merge-tree --write-tree` reports **0 conflicts** across all three staged branches (`PR1+PR2`, `PR1+PR3`, `PR2+PR3`).

---

## 1. Staged Local Branches Summary

| PR | Branch | Tip SHA | Files Changed | Diff Summary | Verification Gate |
|---|---|---|---:|---|---|
| **PR 1** | `pr/hygiene-guards-license` | `e27a510115577e580dd778ec9598e890166e9f6d` | `11` | `+480 / -36` | `3x -I` PASS (Py 3.14 no-numpy & Py 3.12 numpy), `78/78` core tests OK, `mde_soko verify` (`9/9` 0-byte), `9/9` `test_mde_soko` (`-O` & `-W error`), `10/10` `audit-check` PASS |
| **PR 2** | `pr/formal-lean4-packed24-flowcut` | `5f730cb9293b5febbd35bd29b5fb044234e1c36f` | `11` | `+7,493 / -0` | Lean `4.36.0` `200/200 []` axioms (`96+104`), `4/4` `leanchecker`/`--fresh`, `2/2` axiom R5, `3x -I` exact-`Q` (`e66b98d5...`), C11 `ASan+UBSan` scalar+AVX2 + 3-way golden parity (`c0afe527...`), `5/5` x `3x -I` unittest, `soko_mcp.lean4_auditor` `0` findings, `12/12` `audit-check --lean-audit` PASS |
| **PR 3** | `pr/rescue-confident-euler` | `c7f972ed92ce2c3ba8939932f8f11e9b5a2679c3` | `67` | `+18,967 / -0` | Clean 7-commit cherry-pick of `origin/dvn/confident-euler-k73fiz` + portability (`7f30d25`) & R1-closure (`c7f972e`) commits; `5/5` x `3x -I` `test_cold_start_plan_and_receipts.py`, `8/8` x `3x -I` `test_route_lineage.py`, `3x -I` `plan.py`, `strat.cpp` C++20 compile OK, `SHA256SUMS` `21/21`, `67/67` files `audit-check` PASS |

---

## 2. PR 1 — `pr/hygiene-guards-license` (`e27a510115577e580dd778ec9598e890166e9f6d`)

### Files Modified / Added (`11`)
- `LICENSE` (added, `11,358 B`, LF-only verbatim Apache License Version 2.0, `sha256: c95bae1d1ce0235ecccd3560b772ec1efb97f348a79f0fbe0a634f0c2ccefe2c`)
- `soko_mcp/oracle.py` (`+10/-1`: replace bare `assert b_clean.obj[1][4] == "O"` at line 872 with fail-closed `FAILED_BASELINE` return on `PART_II_BLOCKED_CANCEL_DRAGON`)
- `SHA256SUMS` (`+1/-1`: updated via `python3 -B -m soko_mcp.integrity --write`, new `manifest_sha256: c862be8b87b76ac009069bcf9bc5e16b3fae02abcba0ec7d542bf0c187b57352`)
- `mde_soko/spec/lineage.json` (`+3/-3`: refreshed `SHA256SUMS` digest and `corpus_tree_sha256: 464ee6a20f7c1110ef4201e1423ed7f3e393ba9e3e9a40d2a6451e126f6c73f5`)
- `mde_soko/artifacts/p2b/soko-eval.p2b.{binding.json,f16.gguf,warp_bundle.json,wmcp_meta.json}` (re-derived lineage-bound metadata matching commit `6f891c2`; `factor_f16_digest: 2606b178ffb3dc606a7d9bc0e4fd6c4160c5fc8eed3c73fdbcfdfcdf481b4de8` and `certificate_sha256: aae2c30c50745b9f573a4441b1ee9de08c090b676bbee2b057d1aa032491403b` unchanged; all 3 `.wfsl` slabs 0-byte unchanged)
- `mde_soko/compiler.py` (`+47/-25`: add `_require_numpy()` raising `ModuleNotFoundError(..., name="numpy")` across all 10 `np`-dependent entrypoints, and close `NpzFile` via context manager in `_unpack_activations_npz`)
- `mde_soko/harvester.py` (`+13/-0`: add `_require_numpy()` guard across all 3 `np`-dependent entrypoints)
- `tests/test_hygiene_guards_license.py` (added, `198` lines, stdlib-only, 0 bare `assert`s)

### Verification Receipt
- `python3 -I -B`, `python3 -I -O -B`, `python3 -I -B -W error` on `tests/test_hygiene_guards_license.py`: **5/5 OK x 3** (system Python `3.14.8`, without `numpy`).
- `$HOME/.venvs/aletheia-gpu/bin/python3` (`3.12.16`, with `numpy`) `3x -I` on `tests/test_hygiene_guards_license.py`: **5/5 OK x 3**.
- Live unmocked missing-`numpy` check on system Python `3.14.8`: `_unpack_activations_npz` raises `ModuleNotFoundError` (`numpy is required for mde_soko matrix compilation and activation unpacking...`), not `AttributeError`.
- `mde_soko verify`: `ok: true` (`21/21` TCB lock, Plane 1 lineage `ok: true`, datasets `ok: true`, `9/9` zero-byte re-derivation `true`, `0` prose findings).
- `tests/test_mde_soko.py` under `-O -B` and `-B -W error`: **9/9 OK x 2**.
- Core unit suites (`test_hygiene_guards_license`, `test_mde_soko`, `test_blocking_fixes`, `test_integrity`, `test_evidence_boundary`, `test_f04_close`, `test_lean4_auditor`, `test_v04_foundation0_synthesis`, `test_mcp_server`): **78/78 OK**.
- `aletheia audit-check --safety-scan --strict-ancestors` on all 10 modified/added text files: **10/10 PASS** (`safety_findings_count: 0`, `leak_count: 0`, `bare_assert_count: 0`, `crlf_count: 0`, `pycache_count: 0`).

### Ready-to-Post PR Title (`apros`)

```text
Add Apache-2.0 LICENSE, replace oracle bare assert, and guard optional numpy
```

### Ready-to-Post PR Body (`apros`)

```markdown
Three small gaps sit on `main` right now, and each one fails quietly in the wrong environment:

1. **`pyproject.toml` declares `Apache-2.0`, but the repository root has no `LICENSE` file**, so GitHub reports the repository license as unset. Adding the standard Apache License 2.0 text at `LICENSE` aligns the repository metadata with `pyproject.toml`.
2. **`soko_mcp/oracle.py` line 872 checks the Part II blocked-cancel baseline with a bare `assert b_clean.obj[1][4] == "O"`**, which disappears completely under `python3 -O`. If the clean oracle ever regresses on that vector while running optimized, `run_planted_bug_audit()` skips the baseline check instead of rejecting it. Replacing it with an explicit `FAILED_BASELINE` return matches the other baseline checks right above it in `run_planted_bug_audit()` and keeps zero bare `assert` statements across `soko_mcp/`, `mde_soko/`, `tracks/`, and `tools/`.
3. **`mde_soko/compiler.py` (line 479) and `mde_soko/harvester.py` bind `np = None` when `numpy` is absent, then call `np.load(...)` and `np.ascontiguousarray(...)` without checking**, raising `AttributeError: 'NoneType' object has no attribute 'load'` instead of an import error. Adding `_require_numpy()` raises `ModuleNotFoundError` (an `ImportError` subclass) with a clear message before touching disk, while pure-stdlib certificate and WFSL verification functions keep working without `numpy`. Wrapping `np.load(...)` in a context manager also closes the `NpzFile` handle cleanly under `-W error`.

Because `soko_mcp/oracle.py` is inside the locked TCB manifest, this PR also updates `SHA256SUMS` via `python3 -m soko_mcp.integrity --write` and refreshes `mde_soko/spec/lineage.json` along with the four lineage-bound P2-B metadata files (`soko-eval.p2b.binding.json`, `soko-eval.p2b.f16.gguf`, `soko-eval.p2b.warp_bundle.json`, `soko-eval.p2b.wmcp_meta.json`), following the same lineage-refresh pattern as `6f891c2`. The compiled factors, factor digests (`2606b178...`), certificate (`aae2c30c...`), and all three `.wfsl` slabs are unchanged.

### Verification

- `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error` on `tests/test_hygiene_guards_license.py`: `5/5` pass on both Python 3.14 (no `numpy`) and Python 3.12 (with `numpy`).
- `python3 -B -m soko_mcp.integrity`: `21/21` verified.
- `audit_builtin_soko_oracles()`: `LINT_PASS`, `distinct_alpha_skeleton: true`, `0` findings.
- `python3 -B -m mde_soko verify`: `ok: true` (`9/9` zero-byte re-derivation, Plane 1 lineage `ok: true`).
- `tests/test_mde_soko.py` under `-O -B` and `-B -W error`: `9/9` pass.
- Core suites (`test_hygiene_guards_license`, `test_mde_soko`, `test_blocking_fixes`, `test_integrity`, `test_evidence_boundary`, `test_f04_close`, `test_lean4_auditor`, `test_v04_foundation0_synthesis`, `test_mcp_server`): `78/78` pass.
```

---

## 3. PR 2 — `pr/formal-lean4-packed24-flowcut` (`5f730cb9293b5febbd35bd29b5fb044234e1c36f`)

### Files Added (`11`, `0` existing files touched, `SHA256SUMS` untouched)
- `formal/README.md` (`40` lines)
- `formal/lean4/lean-toolchain` (`leanprover/lean4:v4.36.0`)
- `formal/lean4/lakefile.toml` (`SokoPacked24Specs`, zero external dependencies)
- `formal/lean4/lake-manifest.json` (`"packages": []`)
- `formal/lean4/Packed24Ternary.lean` (`1,438` lines, `96/96` theorems literal `[]` axioms)
- `formal/lean4/FlowCutConservation.lean` (`2,141` lines, `104/104` theorems literal `[]` axioms)
- `formal/lean4/VerifyAxioms.lean` (`206` lines, `#print axioms` manifest covering all `200` theorems)
- `formal/verify_lean_axioms.py` (`443` lines, isolated temp-dir `lake build` with `LEAN_NUM_THREADS=2`, `200/200` `[]`-only gate, `leanchecker --fresh`, and `2/2` fail-closed negative controls)
- `formal/verify_packed24_ternary.py` (`1,327` lines, pure-stdlib exact-`Q` verifier + `48`-state `roomIII14Geom` BFS + `20` min-cuts / `5` PQ separations + Lawler obstruction + `9/9` negative controls + `--dump-golden`)
- `formal/packed24_lut.c` (`1,715` lines, C11 scalar + AVX2 harness with `ERR_CLOCK` cleanup, `243` bijection/reciprocal, `13` sentinels, `15` seeds, `6/6` negative controls, and `--dump-golden`)
- `tests/test_formal_packed24_flowcut.py` (`164` lines, integrated CI unittest; runs static Lean pure-`Init` audit, `200/200` manifest coverage, exact-`Q` verifier, and C11 golden parity everywhere, and runs live `lake build` + `leanchecker --fresh` whenever `lake` is present on `PATH`)

### Verification Receipt
- **Built-in `soko_mcp/lean4_auditor.py`:** `0` findings (`ok: true`) across `Packed24Ternary.lean`, `FlowCutConservation.lean`, and `VerifyAxioms.lean`.
- **Lean `4.36.0` + `leanchecker --fresh` (`LEAN_NUM_THREADS=2 python3 -I -B formal/verify_lean_axioms.py --r5-controls`):**
  - `declared_theorems: 200` (`Packed24Ternary: 96`, `FlowCutConservation: 104`), `verified_zero_axiom_theorems: 200`, `nonempty_axiom_theorems: 0`.
  - `leanchecker` / `leanchecker --fresh`: `4/4` `RC=0` (`Packed24Ternary`, `FlowCutConservation`, `VerifyAxioms`, `VerifyAxioms --fresh`).
  - Negative controls: `2/2` PASS (`R5_AX_01_PROPEXT_INJECTION` -> `ERR_NONEMPTY_AXIOMS`, `R5_AX_02_OMITTED_THEOREM` -> `ERR_MISSING_PRINT_AXIOMS`).
  - `lean_sources_sha256: dd61db7692954fb7af93120de7a9f6043c7fbd376c1041eae21b68b90290d6f4`, `payload_sha256: 76e1d869d4971ceb9bd09c95f30812e2365ff21a9b6097be6750642beb4d3df2`.
- **Exact-`Q` Python (`3x -I` on `formal/verify_packed24_ternary.py --selftest`):**
  - `python3 -I -B`, `-I -O -B`, `-I -B -W error`: **3/3 bit-exact** stdout `sha256: e66b98d5455be4f3b67fe0bbabec1229ff37faadade57694ce4116c4ec2011bc`, `0` stderr, `9/9` negative controls PASS.
- **C11 `ASan+UBSan` Scalar & AVX2 (`-std=c11 -O3 -Wall -Wextra -Werror -fsanitize=address,undefined -fno-sanitize-recover=all`, without and with `-march=native`):**
  - Both `--quick` runs: `PASS`, `0` warnings, `0` stderr, `243` bijection, `243` reciprocal, `13` sentinels, `15` seeds, `6/6` negative controls (`avx2_compiled=0` and `1`).
  - **3-Way Canonical C11 Scalar == C11 AVX2 == Python Golden Parity:** **BIT-EXACT MATCH** (`golden_parity_sha256: c0afe5277ce2400fda190b880c0ead644ae035a1be954e8ac07bf24b6f6ab616`, `canon_sha256: badfb1f5cd874d85bd30c29e312abe97f18767d973b4c9e262c286499cdd7f63`).
- **Integrated Unittest (`3x -I` on `tests/test_formal_packed24_flowcut.py`):** **5/5 OK x 3** (`47.4s`, `49.1s`, `52.4s`, including live Lean `4.36.0` + `leanchecker --fresh`).
- **Hygiene & Safety:** `DOT_LAKE=0`, `ELF=0`, `PYCACHE=0`; `aletheia audit-check --lean-audit --allow-project-import Packed24Ternary --allow-project-import FlowCutConservation --safety-scan --strict-ancestors` **12/12 PASS** (dir `formal/` + all 11 files).

### Ready-to-Post PR Title (`apros`)

```text
Add pure-Init Lean 4.36.0 Packed24 and flow-cut proofs with C11 parity harness
```

### Ready-to-Post PR Body (`apros`)

```markdown
`soko` already carries a pure-`Init` Lean 4 source auditor (`soko_mcp/lean4_auditor.py`), yet none of the repository's own packing, flow-cut, or collar-conservation invariants have in-repo compiled Lean proofs. The V2 `Packed24` base-3 encoding, the Picard-Queyranne reverse-residual cut selection, the Lawler shared-predicate counterexample, and the two-sided `BedrockConserved` collar conservation bound were verified only by Python scripts and runtime C++ edge checks.

This PR adds a self-contained `formal/` directory with stock pure-`Init` Lean `4.36.0` proofs (`"packages": []`, zero external dependencies) paired with an exact-`Q` Python verifier and a standalone C11 scalar/AVX2 parity harness:

- **`formal/lean4/Packed24Ternary.lean` (`96/96` theorems, literal `[]` axioms):** proves the `3^5 = 243` base-3 `pack5`/`unpack5` bijection (`{-1, 0, +1}^5 <-> {0..242}`), fail-closed rejection of the 13 reserved byte codes (`243..255`), the exact `4:5` (`-20%`) byte ratio against 2-bit ternary packing, concrete 243-entry LUT tail-padded GEMV equivalence (`T_A11`), `int16`/`int32` overflow bounds (`cols <= 16,777,215`), and exact fixed-point reciprocal base-3 multipliers (`21846/7282/2428/810 >> 16`, `T_A12`).
- **`formal/lean4/FlowCutConservation.lean` (`104/104` theorems, literal `[]` axioms):** proves discrete `s-t` flow-cut weak/strong duality, Picard-Queyranne reverse-residual `sink_minimal` cut inclusion, the 4-placement Lawler shared-predicate hyperedge cross-pair counterexample, monotone potential unreachability, and concrete 4x5 `BedrockConserved` two-sided collar push conservation (`roomIII14Geom`, `T_B4b`).
- **`formal/lean4/VerifyAxioms.lean` + `formal/verify_lean_axioms.py`:** builds in an isolated temporary directory (so `.lake/` never enters the working tree), verifies 100% theorem-to-manifest coverage (`200/200`), fails closed if any theorem reports any axiom at all (even `propext` or `Quot.sound`), replays all modules through `leanchecker --fresh`, and includes two negative controls (`--r5-controls`: injected `propext` and omitted `#print axioms`).
- **`formal/verify_packed24_ternary.py` + `formal/packed24_lut.c`:** pure-stdlib exact-`Q` verifier (`48`-state `roomIII14Geom` BFS, `20` min-cuts / `5` strict Picard-Queyranne separations, Lawler cross-pair evaluation, `9` negative controls) matched bit-for-bit against C11 scalar and AVX2 (`vpshufb` + `vpmaddubsw`) kernels across 7 golden shapes and all 13 sentinel rejections (`golden_parity_sha256: c0afe5277ce2400fda190b880c0ead644ae035a1be954e8ac07bf24b6f6ab616`).
- **`tests/test_formal_packed24_flowcut.py`:** integrates `soko_mcp/lean4_auditor.py`, the `200/200` manifest coverage check, exact-`Q` self-test, and temp-dir C11 golden parity directly into `unittest discover -s tests` (running live `lake build` + `leanchecker --fresh` when `lake` is installed, and skipping only the Lean compiler step on CI runners without `lake`).

Root `SHA256SUMS` is untouched and remains `21/21` verified.

### Verification

- `soko_mcp.lean4_auditor` on `Packed24Ternary.lean`, `FlowCutConservation.lean`, and `VerifyAxioms.lean`: `0` findings (`ok: true`).
- `LEAN_NUM_THREADS=2 python3 -I -B formal/verify_lean_axioms.py --r5-controls`: `200/200` zero-axiom theorems (`0` warnings), `4/4` `leanchecker` / `leanchecker --fresh` `RC=0`, `2/2` negative controls PASS.
- `python3 -I -B`, `-I -O -B`, and `-I -B -W error` on `formal/verify_packed24_ternary.py --selftest`: `3/3` bit-exact stdout (`e66b98d5...`), `9/9` negative controls PASS.
- C11 `ASan+UBSan` (`-std=c11 -O3 -Wall -Wextra -Werror -fsanitize=address,undefined -fno-sanitize-recover=all`, scalar and `-march=native` AVX2): both `--quick` PASS (`0` warnings/UB/leaks), and 3-way canonical C11 Scalar == C11 AVX2 == Python golden parity matches bit-for-bit (`c0afe527...`).
- `tests/test_formal_packed24_flowcut.py` under `-I -B`, `-I -O -B`, and `-I -B -W error`: `5/5` pass x 3, with `DOT_LAKE=0`, `ELF=0`, `PYCACHE=0`.
```

---

## 4. PR 3 (Rescued Orphan Branch) — `pr/rescue-confident-euler` (`c7f972ed92ce2c3ba8939932f8f11e9b5a2679c3`)

### Audit of Orphan Branch `origin/dvn/confident-euler-k73fiz` (`1af0926778`, `+8/-13`, `66` files, no PR)
- **Superseded files on `main`:** **`0 / 67`** (verified via `git cat-file -e origin/main:<path>` for all 67 paths; `git merge-tree --write-tree origin/main pr/rescue-confident-euler` is conflict-free).
- **Uniquely valuable subsystems (`3`, all `66` rescued files cleanly cherry-picked onto `main` as `7` linear commits preserving original authorship + `2` portability/hardening commits totaling `67` files, `+18,967 / -0`):**
  1. **`evidence/2026-11-20-mcproof-holdout-cap/` (`7` files):** Known-answer truncation-cap forensic check showing `mcproof`'s `0/96` sealed holdout had silent `n_predict=512` truncation (`22/72` passing public B+C gold answers fail under the Qwen3.5 tokenizer: `8/8` B, `14/19` C; median C gold `514` tokens; dropped `stop_reason`; unrun `--verify-gold` positive control), with second-reviewer corrections already folded in (`7c59c5c`), plus Python `>=3.10` f-string compatibility (`c7f972e`).
  2. **`experiments/route_lineage/` + `evidence/2026-11-20-public-route-lineage/` + `tests/test_route_lineage.py` (`19` files):** Entity-identity milestone lineage tracker fixing false death detection on chain pushes, Wizard swaps, and Druid petrifications, classifying the 46 public open-room routes (3 plans + 1 hybrid on `III-21`, 6 families on `III-20`).
  3. **`experiments/cold_start_macro/` + `docs/iii21-anatomy.md` + `evidence/2026-11-13-seeded-search-stall/` + `tests/test_cold_start_plan_and_receipts.py` (`41` files):** Zero-reference cold-start macro search (`macro.hpp`, `strat.cpp`, `iii21_facts.py`, `known_answer.py`, `plan.py`), `III-21` anatomy, seeded-search-stall control (`III-16` stalls at `77` keys vs proven optimum `47` with `"improved": false`, proving optimizer stall carries no near-optimality evidence), and regression test suite (`5` tests).
- **Defects caught and fixed on `pr/rescue-confident-euler` (`7f30d25` & `c7f972e`):** `experiments/cold_start_macro/plan.py` hardcoded a personal home-directory checkout path on lines 6 and 8 and left a file handle unclosed on line 80 (`7f30d25`), and documented `P~F` while silently accepting unknown heroes/operators (`c7f972e`); `tests/test_route_lineage.py` imported `experiments.*` before adding `ROOT` to `sys.path` (`7f30d25`); and `receipts_analysis.py:26` used a Python 3.12+ PEP-701 nested same-quote f-string under `requires-python = ">=3.10"` (`c7f972e`). All are fixed with regression coverage in `tests/test_cold_start_plan_and_receipts.py`.

### Verification Receipt
- `tests/test_cold_start_plan_and_receipts.py` under `-I -B`, `-I -O -B`, and `-I -B -W error`: **5/5 OK x 3**.
- `tests/test_route_lineage.py` under `-I -B`, `-I -O -B`, and `-I -B -W error`: **8/8 OK x 3** (`0.34s-0.39s`).
- `experiments/cold_start_macro/plan.py` import & `Plan()` instantiation under `-I -B`, `-I -O -B`, `-I -B -W error`: **3/3 OK** (`13`-row `III-21` grid, active `('F', (2, 1))`, fail-closed `ValueError` on unsupported directives).
- `g++ -O2 -std=c++20 experiments/cold_start_macro/strat.cpp -o /tmp/.../strat`: compiled cleanly (binary deleted, `ELF=0`).
- `python3 -B -m soko_mcp.integrity`: **21/21 PASS** (`SHA256SUMS` untouched).
- `aletheia audit-check --safety-scan --include-host-hygiene` across all 8 top-level rescued paths (`67` files): **PASS** (`0` safety findings, `0` leaks, `0` bare asserts, `0` CRLF, `0` pycache).

### Ready-to-Post PR Title (`apros`)

```text
Rescue dvn/confident-euler-k73fiz: mcproof holdout-cap check, route lineage audit, and cold-start macro search
```

### Ready-to-Post PR Body (`apros`)

```markdown
Branch `dvn/confident-euler-k73fiz` holds 66 added files across three completed investigations that never received a pull request, and none of them have been superseded on `main`. Leaving them stranded on an orphan branch keeps `tests/test_route_lineage.py` out of CI and leaves the negative-control evidence on `III-16` and `mcproof` invisible to anyone reading `main`.

This PR lands 67 added files (`+18,967 / -0`) cleanly onto current `main` (`0e3b454d`) across nine linear commits with zero merges — preserving the seven non-merge commits from `dvn/confident-euler-k73fiz` plus two small portability and regression-hardening commits (`7f30d25`, `c7f972e`):

1. **Holdout truncation-cap check (`evidence/2026-11-20-mcproof-holdout-cap/`):** applies a known-answer control to `mcproof`'s `0/96` sealed holdout and shows that 22 of 72 passing public Family B and C gold answers fail when truncated at `n_predict=512` under the Qwen3.5 tokenizer (`8/8` B, `14/19` C; median C gold `514` tokens), with `stop_reason` dropped and `--verify-gold` unrun. Includes the second reviewer's corrections.
2. **Public open-room route lineage (`experiments/route_lineage/`, `evidence/2026-11-20-public-route-lineage/`, `tests/test_route_lineage.py`):** tracks entity identity across chain pushes, Wizard swaps, and Druid petrifications so structural milestones are compared without phantom deaths, classifying the 46 public open-room routes and adding 8 unit tests.
3. **Cold-start macro search and seeded-search stall control (`experiments/cold_start_macro/`, `docs/iii21-anatomy.md`, `evidence/2026-11-13-seeded-search-stall/`):** adds a reference-free Part III macro search (`macro.hpp`, `strat.cpp`) and proves on `III-16` that the optimizer can stall at `77` keys against a proven optimum of `47` while returning `"improved": false`, establishing that a seeded stall carries no evidence of near-optimality.
4. **Portability cleanup (`7f30d25`):** replaces the hardcoded checkout path in `experiments/cold_start_macro/plan.py` with `Path(__file__).resolve().parents[2]` and `soko_mcp.catalog.get_room("III-21")`, closes the read file handle via `Path.read_text()`, and inserts `ROOT` onto `sys.path` in `tests/test_route_lineage.py` so isolated `-I` runs work cleanly.
5. **Fail-closed directives and Python 3.10 compatibility (`c7f972e`):** removes the undocumented `P~F` directive from `experiments/cold_start_macro/plan.py`'s docstring (matching `README.md`), makes `Plan.run()` raise `ValueError` on unknown heroes or unsupported operators instead of silently appending empty keys, extracts the nested generator expression out of the f-string in `evidence/2026-11-20-mcproof-holdout-cap/receipts_analysis.py` so it parses cleanly under `requires-python = ">=3.10"`, and adds `tests/test_cold_start_plan_and_receipts.py` (`5` tests).

### Verification

- `python3 -I -B`, `-I -O -B`, and `-I -B -W error` on `tests/test_cold_start_plan_and_receipts.py`: `5/5` pass x 3.
- `python3 -I -B`, `-I -O -B`, and `-I -B -W error` on `tests/test_route_lineage.py`: `8/8` pass x 3.
- `experiments/cold_start_macro/plan.py` imports, instantiates `Plan()`, and runs valid directives cleanly under `-I -B`, `-I -O -B`, and `-I -B -W error`, while raising `ValueError` on unsupported directives.
- `g++ -O2 -std=c++20 experiments/cold_start_macro/strat.cpp` compiles cleanly against `experiments/macro_scheduler/native_engine.hpp`.
- `python3 -B -m soko_mcp.integrity`: `21/21` verified (`SHA256SUMS` untouched).
```

---

## 5. Open & Closed PR Triage Notes + Ready Review Draft for PR `#64`

### 5.1 Open PR `#64` (`feat/iii20-c8-guides`, `96736c7a80`, `BLOCKED` negative control)
- **Exact Leak Location:** `evidence/2026-11-20-iii20-c8-guides/LEDGER.md` lines **`16`** and **`60`** record verbatim stdout `engine=<local-workstation-path>/cpp/build/soko_engine` from a local macOS checkout. The root cause is `evidence/2026-11-20-iii20-c8-guides/run_c8.py` line **`204`** (`print(f"engine={exe}")`), which prints the absolute filesystem path returned by `ensure_cpp_engine()`. `bench_delta.json` and `run_G1.json` are clean (`0` local paths).
- **Ready-to-Post PR `#64` Review Comment (`apros`, zero further path echo):**

```markdown
The negative-control outcome and fail-closed `BLOCKED` stop gate look clean, and `bench_delta.json` / `run_G1.json` carry no host paths.

Before this stays open or gets merged as a negative-control record, two lines in `evidence/2026-11-20-iii20-c8-guides/LEDGER.md` (lines 16 and 60) log an absolute local workstation path on the `engine=...` stdout line. Redacting both lines to `engine=<repo>/cpp/build/soko_engine` and formatting `exe` relative to `REPO_ROOT` in `evidence/2026-11-20-iii20-c8-guides/run_c8.py` line 204 keeps reruns from re-introducing a local path into the ledger.
```

- **Minimal Fix Patch for `feat/iii20-c8-guides` (for PR `#64` author / maintainer):**

```diff
--- a/evidence/2026-11-20-iii20-c8-guides/LEDGER.md
+++ b/evidence/2026-11-20-iii20-c8-guides/LEDGER.md
@@ -13,7 +13,7 @@
 ```
 S84 sha256=eecbea96b09117b108c35cacaa5c3dd39530343d50d7a8b0e48c35ac87a1bca6
 S87 sha256=536fabbaba35e466d91cfad83013783bcc1fe33610cedb34c699bb7963f93bf0
-engine=<redacted-absolute-workstation-path>/cpp/build/soko_engine
+engine=<repo>/cpp/build/soko_engine
 [G1] seed_desc=S87 prior record (positive control) seed_len=87 seed_sha256=536fabbaba35e466d91cfad83013783bcc1fe33610cedb34c699bb7963f93bf0
 [G1] best_len=87 improved=False states_seen=26391969 stages=[] wall=53.4s path=optimize_route_verified
 [G1] gate: match=True win=True prem=False len=87 valid_sub84=False
@@ -57,7 +57,7 @@
 ```
 S84 sha256=eecbea96b09117b108c35cacaa5c3dd39530343d50d7a8b0e48c35ac87a1bca6
 S87 sha256=536fabbaba35e466d91cfad83013783bcc1fe33610cedb34c699bb7963f93bf0
-engine=<redacted-absolute-workstation-path>/cpp/build/soko_engine
+engine=<repo>/cpp/build/soko_engine
 [G1] seed_desc=S87 prior record (positive control) seed_len=87 seed_sha256=536fabbaba35e466d91cfad83013783bcc1fe33610cedb34c699bb7963f93bf0
 [G1] best_len=87 improved=False states_seen=12434306 stages=[] wall=24.1s path=optimize_route_verified
 [G1] gate: match=True win=True prem=False len=87 valid_sub84=False
--- a/evidence/2026-11-20-iii20-c8-guides/run_c8.py
+++ b/evidence/2026-11-20-iii20-c8-guides/run_c8.py
@@ -201,7 +201,11 @@
     print(f"S84 sha256={sha256(S84)}")
     print(f"S87 sha256={sha256(S87)}")
     exe = ensure_cpp_engine()
-    print(f"engine={exe}")
+    try:
+        exe_display = Path(exe).resolve().relative_to(REPO_ROOT).as_posix() if exe else None
+    except ValueError:
+        exe_display = Path(exe).name if exe else None
+    print(f"engine={exe_display}")
     if exe is None:
         print("FATAL: no C++ compiler; engine unavailable")
         return 4
```

### 5.2 Open PR `#79` (`feat/gameplay-evidence-export`, `e21823abb1`)
- Adds `5` new files (`docs/gameplay-evidence-export.md`, `evidence/2026-11-22-gameplay-evidence/*`, `soko_mcp/gameplay_evidence.py`, `tests/test_gameplay_evidence.py`). Touches `0` existing files, conflicts with none of PRs 1-3, and is ready for merge as-is.

### 5.3 Closed PR `#56` (`smith/soko-52-parity-fixes`, `b68d743e08`)
- **Recommendation: DO NOT cherry-pick.** Direct inspection against `origin/main` confirms that both branch-only files (`tools/check_readme_floors.py` and `tests/test_fresh_clone_prove_floor.py`, both targeting review `5907250524`) are already superseded on `main` by `tests/test_readme_floors.py` and `tests/test_fresh_clone.py`, which run on every push and PR in `.github/workflows/tests.yml`.

---

## 6. Deferred Post-Audit Publish Commands (DO NOT RUN BEFORE BLINDED COUNCIL PASS)

Once blinded council sign-off passes on the three local branches in `$HOME/Projects/expedition/worktrees/soko-pr-prep`:

```bash
cd "$HOME/Projects/expedition/worktrees/soko-pr-prep"

# 1. Push verified branches to origin (ahrazzle/soko)
git push -u origin pr/hygiene-guards-license pr/formal-lean4-packed24-flowcut pr/rescue-confident-euler

# 2. Open atomic PRs using the apros titles & bodies from Sections 2, 3, and 4
# gh pr create --repo ahrazzle/soko --base main --head pr/hygiene-guards-license ...
# gh pr create --repo ahrazzle/soko --base main --head pr/formal-lean4-packed24-flowcut ...
# gh pr create --repo ahrazzle/soko --base main --head pr/rescue-confident-euler ...

# 3. Post the leak-free PR #64 review comment from Section 5.1
# gh pr comment 64 --repo ahrazzle/soko --body "..."
```
