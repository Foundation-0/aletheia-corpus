# Blinded Multi-Arch Tier-P1 R1 Pre-Push Audit (`SOP-11` / `H4`): `ahrazzle/soko` Staged PR Package (PR 1, PR 2, PR 3 & PR `#64` Draft)

- **Audit ID:** `AUDIT-SOKO-PRS-R1`
- **Date (UTC):** `2026-12-05T20:56Z`
- **Directive:** `council-soko-prs` (`#6847`) per `SOP-11` / `SOP-24` / `profiles/council-router.md` / `H4` Strict Zero-Claude Pareto Tier-P1 Panel (`0` Claude models, `0` pushes, `0` GitHub PRs/comments posted, `$0.00` CPU-only local verification, read-only snapshot `$HOME/.cache/aletheia-snaps/soko_prs_audit/` cleaned post-verdict `SNAP_GONE=1`).
- **Targets Audited (`$HOME/Projects/expedition/worktrees/soko-pr-prep`, `main @ 0e3b454d641984372c70e7f7704c31421a92002d` untouched, `DIRTY=0`, `DOT_LAKE=0`, `ELF=0`, `PYCACHE=0`):**
  1. **PR 1 (`pr/hygiene-guards-license @ e27a510115577e580dd778ec9598e890166e9f6d`, `11` files, `+480 / -36`):** Apache-2.0 `LICENSE`, `soko_mcp/oracle.py:872` fail-closed `FAILED_BASELINE`, `mde_soko/{compiler,harvester}.py` `_require_numpy()` guards, `SHA256SUMS` + `lineage.json` + P2-B re-derived metadata, `tests/test_hygiene_guards_license.py`.
  2. **PR 2 (`pr/formal-lean4-packed24-flowcut @ 5f730cb9293b5febbd35bd29b5fb044234e1c36f`, `11` files, `+7,493 / -0`):** `formal/` pure-`Init` Lean `4.36.0` (`200/200 []`), `verify_lean_axioms.py`, `verify_packed24_ternary.py`, C11 `packed24_lut.c`, `tests/test_formal_packed24_flowcut.py`.
  3. **PR 3 (`pr/rescue-confident-euler @ 7f30d25b980356d57606c5e2551e18ed5a69d6d0`, `66` files, `+18,819 / -0`):** 7-commit cherry-pick of `origin/dvn/confident-euler-k73fiz` (`1af0926778`, `0/66` superseded on `main`) + `7f30d25` portability fix (`experiments/cold_start_macro/plan.py`, `tests/test_route_lineage.py`).
  4. **PR Package & PR `#64` Review Draft:** `$HOME/Projects/expedition/scratch/SOKO_PR_PACKAGE.md` (`255` lines, `sha256:bfaa5cf67c5afb37e77dc1f9dfd5aaaa2bf929125bc51b5e2f2bdfde1c003696`) + `origin/feat/iii20-c8-guides @ 96736c7a8014d916c2c24696bf56bd0772c91f2c` (`PR #64` context), `origin/feat/gameplay-evidence-export @ e21823abb1` (`PR #79`), `origin/smith/soko-52-parity-fixes @ b68d743e08` (`PR #56`).

---

## 1. Per-PR Verdict & Severity Matrix (`P0 | P1 | P2`)

| Item / Branch | Tip SHA | Panel A (`hermes` raw) | Panel B (`vibe` raw) | Host-Adjudicated `P0 \| P1 \| P2` | Final Verdict |
|---|---|---:|---:|---:|---|
| **PR 1** (`pr/hygiene-guards-license`) | `e27a5101` | `0 \| 0 \| 4` (`CLEAR`) | `0 \| 0 \| 0` (`CLEAR`) | **`0 \| 0 \| 2`** | **`CLEAR_FOR_PUBLIC_PR`** |
| **PR 2** (`pr/formal-lean4-packed24-flowcut`) | `5f730cb9` | `0 \| 1 \| 3` (`FIX_REQUIRED`) | `0 \| 0 \| 0` (`CLEAR`) | **`0 \| 0 \| 4`** | **`CLEAR_FOR_PUBLIC_PR`** |
| **PR 3** (`pr/rescue-confident-euler`) | `7f30d25b` | `0 \| 3 \| 7` (`FIX_REQUIRED`) | `0 \| 0 \| 1` (`CLEAR`) | **`0 \| 2 \| 7`** | **`FIX_REQUIRED`** |
| **Package / PR `#64` Draft** (`SOKO_PR_PACKAGE.md`) | `bfaa5cf6` | `0 \| 2 \| 4` (`FIX_REQUIRED`) | `0 \| 0 \| 2` (`CLEAR`) | **`0 \| 0 \| 5`** | **`CLEAR_FOR_PUBLIC_PR`** *(Ready-to-Post PR 1/2 & `#64` comment clean; polish §5.1 Markdown fence/labels & align PR 3 post-fix)* |

**Summary Decision:** **PR 1 (`e27a5101`), PR 2 (`5f730cb9`), and the leak-free PR `#64` review comment (`SOKO_PR_PACKAGE.md:185-188`) are cleared for immediate public push/posting.** **PR 3 (`7f30d25b`) requires two tiny, zero-risk code fixes before pushing** (`experiments/cold_start_macro/plan.py` `P~F` silent fallthrough & `evidence/2026-11-20-mcproof-holdout-cap/receipts_analysis.py:26` Python `3.10`/`3.11` f-string `SyntaxError`); zero leaks, secrets, binaries, or merge conflicts exist across any of the three branches (`PR1+PR2`, `PR1+PR3`, `PR2+PR3`, and 3-way octopus merge on `main` all merge cleanly with `SHA256SUMS` `21/21` verified and `19/19` merge-gate tests passing).

---

## 2. Blinded Multi-Arch External Panel Provenance & Adjudication (`H4` Zero-Claude)

- **Blinded Prompt:** `$HOME/.cache/aletheia-snaps/soko_prs_audit/r1/PROMPT_BLIND.md` (`6,020 B`, `sha256:5b8a46fae69f4d390a97702669b298fca4b857f21945d2e518ca25dcf855c377`, `aletheia audit-check --safety-scan --include-host-hygiene PASS`, `0` model/vendor/tier/CLI/host-path/tracking tokens).
- **Snapshot Isolation:** Read-only (`0444`/`0555`) snapshot at `$HOME/.cache/aletheia-snaps/soko_prs_audit/r1/snap/` containing `MANIFEST_AND_GUIDES.md`, `SOKO_PR_PACKAGE.md`, `pr1/` (patch + 13 text files), `pr2/` (all 11 files), `pr3/` (commit/portability patch + manifest + all 66 files), and `pr64_triage/` (`PR64_FILES_STAT.txt`, `run_c8.py`, `bench_delta.json`, `run_G1.json`, and `LEDGER_MASKED.md` with the workstation username/subpath masked).

| Panel | CLI & Model (Tier-P1) | Invocation & Telemetry | Raw Result | Host Adjudication Notes |
|---|---|---|---|---|
| **Panel A** | `hermes` / `deepseek/deepseek-v4.1-flash-1017` | `ext_worker_run.py --cli hermes --model deepseek/deepseek-v4.1-flash-1017 --read-only --timeout 540` (`route=PASS h4=PASS`), `485.1s`, `rc=0` (`ext_worker_run` `rc=4` for RO missing receipt), `log=23,151 B` (`b8fa7eeb...`), `homing=CONVERGING p_fail=0.15 score=+0.70` | PR1 `CLEAR` (`0\|0\|4`), PR2 `FIX` (`0\|1\|3`), PR3 `FIX` (`0\|3\|7`), Pkg `FIX` (`0\|2\|4`) | **Confirmed 2 real PR 3 `P1` bugs** (`plan.py` silent `P~F` no-op, `receipts_analysis.py:26` Python `3.10`/`3.11` nested-quote f-string) + real `P2`s (`quantize_sym_per_channel` `np` style, `mde_soko verify` no-numpy UX, `SOKO_PR_PACKAGE.md` §5.1 broken ```` ``` ```` fence & `<repo>/` wording). **Refuted/reclassified:** PR1 `.gguf` omission (`P2-1`) verified clean via host binary diff (`weft.binding_sha256` header-only update); PR2 `THEOREM_DECL_RE` (`P1-1`) downgraded -> `P2-1` (200/200 plain `theorem`s verified; `lemma`/`noncomputable` fail pure-`Init`); PR3 `Claude-Session:` (`P1-2`) downgraded -> `P2-1` (already public on `origin/dvn/confident-euler-k73fiz` & `main`); Pkg `P1-1`/`P1-2` reclassified -> `P2` (redaction in `LEDGER.md` hunk & `$HOME` in staging header are intentional safety measures for internal doc). |
| **Panel B** | `vibe` / `mistral-large-4-0` | `ext_worker_run.py --cli vibe --model mistral-large-4-0 --read-only --thinking low --timeout 420` (`--enabled-tools read_file`, `route=PASS h4=PASS`), `225.6s`, `rc=0` (`ext_worker_run` `rc=4` for RO missing receipt), `11` assistant turns, `76` `file_system.read_file` effects (`0` writes/bash), `log=748,787 B` (`7a6de64a...`), `extracted=9,944 B` (`ab9a9749...`), `homing=CONVERGING p_fail=0.15 score=+0.69` | PR1 `CLEAR` (`0\|0\|0`), PR2 `CLEAR` (`0\|0\|0`), PR3 `CLEAR` (`0\|0\|1`), Pkg `CLEAR` (`0\|0\|2`) | Independently confirmed PR1 (`LICENSE`, `oracle.py:872`, all 10+3 numpy guards, TCB/lineage parity), PR2 (`"packages": []`, `200/200` manifest coverage, C11 parity alignment), PR3 (`plan.py` & `test_route_lineage.py` fixes, subgoal/mcproof numbers, `0` leaks/overlap), and PR `#64` comment safety (`0` path echo, `run_c8.py:204` & `LEDGER.md:16,60` accurate). Flagged PR3 `Claude-Session:` trailers (`P2`), `compiler.py:479` vs `495` line reference (`P2`), and `$HOME` in staging header (`P2`). *(Host correction: `vibe` line 37 attributed `goto cleanup` to `macro.hpp`/`strat.cpp`, whereas `goto cleanup` lives in PR2's `packed24_lut.c`.)* |

Full panel critiques archived at `$HOME/Projects/expedition/scratch/BLIND_AUDIT_SOKO_PRS_R1_CRITIQUES.md` (`sha256:1fc411c1141882b2db28113c380bbc61e744d61b9543adb5bfd298183a0bedba`, `aletheia audit-check --safety-scan --include-host-hygiene PASS`).

---

## 3. Host Deterministic Verification Matrix (`$0.00`, Isolated Temp Exports)

All checks ran on clean `git archive` exports and a temporary clone in `/tmp/soko_audit_*` (all temp directories cleaned post-run), keeping `$HOME/Projects/expedition/worktrees/soko-pr-prep` untouched (`DIRTY=0`, `DOT_LAKE=0`, `ELF=0`, `PYCACHE=0`).

### 3.1 PR 1 (`pr/hygiene-guards-license @ e27a5101`)
| Check | Scope / Environment | Observed Result |
|---|---|---|
| **`LICENSE` & `pyproject.toml`** | `LICENSE` vs `pyproject.toml:11` (`Apache-2.0`) | **PASS** — `202` lines, `11,358 B`, `CRLF=0`, verbatim Apache-2.0 (`sha256:c95bae1d1ce0235ecccd3560b772ec1efb97f348a79f0fbe0a634f0c2ccefe2c`). |
| **AST Bare-Assert & Numpy-Guard Audit** | All `.py` in `soko_mcp/`, `mde_soko/`, `tracks/`, `tools/` | **PASS** — `0` bare `assert`s across all 4 directories; `10/10` `np`-using functions in `compiler.py` and `3/3` in `harvester.py` call `_require_numpy()`; `_unpack_activations_npz` closes `NpzFile` via `with np_mod.load(...)`; `grep` confirms no other `import numpy` in those dirs. |
| **GGUF Binary Diff & `SHA256SUMS`** | `git diff main..e27a5101` on `soko-eval.p2b.f16.gguf` + `SHA256SUMS` | **PASS** — `.gguf` stays `189,248 B`; only the 64-hex `weft.binding_sha256` metadata header changed (`4d7bdf1b... -> a6351363...`), weights/digests untouched; `SHA256SUMS` (`c862be8b...`, `21/21`) & `p2b` metadata consistent. |
| **`test_hygiene_guards_license.py` (`3x -I`)** | Both `/usr/bin/python3` (`3.14`, no `numpy`) and venv Py `3.12` (`numpy`, `CUDA_VISIBLE_DEVICES=""`) | **PASS (`6/6` runs)** — `5/5 OK` across `-I -B`, `-I -O -B`, `-I -B -W error` on both interpreters (`0.89s–1.47s`); live unmocked `_unpack_activations_npz` on Py `3.14` raises `ModuleNotFoundError`. |
| **`mde_soko verify` & `test_mde_soko.py`** | Venv Py `3.12` (`numpy`) vs bare Py `3.14` (no `numpy`) | **PASS** — venv `mde_soko verify`: `ok: true` (`21/21` TCB, `Plane 1 ok: true`, `5/5` datasets, `9/9` zero-byte re-derivation, `0` prose findings); bare Py `3.14` `mde_soko verify` fails cleanly with `ModuleNotFoundError` (`RC=1`); `test_mde_soko.py`: `9/9 OK x 2` (`-O -B` `34.2s`, `-B -W error` `31.1s`) with `0` skips on venv Py `3.12` (and `9/9 OK`, `1` numpy-skip on calm Py `3.14`; under earlier heavy parallel load, `SOKO-VAL-15` hit its 4.0s wall-clock cell timeout). |
| **9 Core Unit Suites** | `test_{hygiene_guards_license,mde_soko,blocking_fixes,integrity,evidence_boundary,f04_close,lean4_auditor,v04_foundation0_synthesis,mcp_server}` | **PASS (`78/78`)** — `Ran 78 tests in 68.632s, OK` (`0` skips, `0` failures) on calm venv Py `3.12` (`78/78 OK`, `1` numpy-skip on Py `3.14`). |
| **`aletheia audit-check`** | `--safety-scan --include-host-hygiene` on all `10` text files | **PASS (`10/10`)** — `0` safety/leak/path/CRLF/bare-assert findings. |

### 3.2 PR 2 (`pr/formal-lean4-packed24-flowcut @ 5f730cb9`)
| Check | Scope / Environment | Observed Result |
|---|---|---|
| **Built-in `soko_mcp.lean4_auditor`** | `Packed24Ternary.lean`, `FlowCutConservation.lean`, `VerifyAxioms.lean` | **PASS (`3/3`)** — `ok: True`, `0` findings (`[]`). |
| **Lean `4.36.0` + `leanchecker --fresh`** | `LEAN_NUM_THREADS=2 python3 -I -B formal/verify_lean_axioms.py --r5-controls` | **PASS** — `200/200` (`96 + 104`) literal `does not depend on any axioms`, `0` warnings, `4/4` `leanchecker` / `leanchecker --fresh RC=0`, `2/2` R5 (`ERR_NONEMPTY_AXIOMS`, `ERR_MISSING_PRINT_AXIOMS`), `lean_sources_sha256: dd61db7692954fb7af93120de7a9f6043c7fbd376c1041eae21b68b90290d6f4`, `payload_sha256: 76e1d869d4971ceb9bd09c95f30812e2365ff21a9b6097be6750642beb4d3df2`. |
| **Exact-`Q` Python (`3x -I`)** | `-I -B`, `-I -O -B`, `-I -B -W error` on `formal/verify_packed24_ternary.py --selftest` | **PASS (`3/3` bit-exact)** — `rc=0`, stdout `sha256: e66b98d5455be4f3b67fe0bbabec1229ff37faadade57694ce4116c4ec2011bc`, `9/9` R5 controls. |
| **C11 `ASan+UBSan` + 3-Way Golden Parity** | `-std=c11 -O3 -Wall -Wextra -Werror -fsanitize=address,undefined -fno-sanitize-recover=all` (scalar & `-march=native` AVX2) | **PASS** — Both `--quick` `PASS` (`0` warnings/UB/leaks; `243` bijection, `243` reciprocal, `13` sentinels, `15` seeds, `7` golden shapes, `6/6` R5); **3-way C11 Scalar == C11 AVX2 == Python golden parity bit-exact:** `golden_parity_sha256: c0afe5277ce2400fda190b880c0ead644ae035a1be954e8ac07bf24b6f6ab616`, canonical `3WAY_EQ: True` (`badfb1f5cd874d85bd30c29e312abe97f18767d973b4c9e262c286499cdd7f63`). |
| **Integrated Unittest (`3x -I`)** | `tests/test_formal_packed24_flowcut.py` (`-I -B`, `-I -O -B`, `-I -B -W error`) | **PASS (`5/5 OK x 3`)** — Live Lean `4.36.0` + `leanchecker --fresh`, exact-`Q`, C11 parity, and `21/21` `SHA256SUMS`. |
| **`aletheia audit-check`** | `--lean-audit --allow-project-import Packed24Ternary --allow-project-import FlowCutConservation --safety-scan --include-host-hygiene` | **PASS (`12/12`)** — `formal/` directory + all 11 files (`0` Lean/safety/leak/CRLF/assert findings). |

### 3.3 PR 3 (`pr/rescue-confident-euler @ 7f30d25b`) & Pairwise/3-Way Merge
| Check | Scope / Environment | Observed Result |
|---|---|---|
| **Overlap & Conflict Matrix** | `PR1+PR2`, `PR1+PR3`, `PR2+PR3` `merge-tree` + 3-way octopus merge on `main` | **PASS** — `0/66` PR3 paths on `main`; `0` pairwise conflicts; 3-way merged clone verifies `SHA256SUMS` `21/21` (`c862be8b...`) and passes `test_fresh_clone` + `test_readme_floors` + `test_hygiene_guards_license` + `test_route_lineage` (`19/19 OK`, `152.37s`). |
| **Static Hygiene & Python 3.10 Compatibility** | AST/regex/JSON/`py_compile` + `tokenize` PEP-701 check across all `66` files | **65/66 CLEAN; 1 `P1` SYNTAX DEFECT:** `0` host paths, `0` secrets, `0` binaries, `0` CRLF, `0` bare `assert`s, `0` bad JSONs, `100%` `py_compile` on Py `3.14`; **caught `PEP701_STRING_SAME_QUOTE` in `evidence/2026-11-20-mcproof-holdout-cap/receipts_analysis.py:26`** (fails on declared `requires-python = ">=3.10"`). |
| **`test_route_lineage.py` (`3x -I`) & Scripts** | `-I -B`, `-I -O -B`, `-I -B -W error` + `Plan()` + `iii21_facts.py` + `strat.cpp` | **PASS** (`8/8 OK x 3`, `0.36s–0.41s`); `Plan().active()` -> `('F', (2, 1))` x 3; `iii21_facts.py` reproduces `316` keys / `75 A` / `37` segments / `12` wraps / `17` breaches; `g++ -O2 -std=c++20 strat.cpp` compiles (`2` `-Wall -Wextra` unused-var warnings); `SHA256SUMS` `21/21` intact. |
| **`aletheia audit-check`** | `--safety-scan --include-host-hygiene` across all `7` PR3 top-level paths | **PASS (`7/7`)** — `0` safety/leak/path/CRLF/bare-assert/pycache findings. |

### 3.4 Open/Closed PR Triage (`PR #64`, `PR #79`, `PR #56`) & `SOKO_PR_PACKAGE.md`
- **PR `#64` (`origin/feat/iii20-c8-guides @ 96736c7a80`):** Confirmed verbatim macOS `<local-macos-checkout-path>/cpp/build/soko_engine` path leak on `LEDGER.md` lines **`16`** and **`60`** (`run_c8.py` line **`204`**: `print(f"engine={exe}")`); `bench_delta.json` & `run_G1.json` have `0` paths; `REPO_ROOT` (`:22`) and `Path` (`:20`) are defined in `run_c8.py`. Ready-to-Post PR `#64` comment (`SOKO_PR_PACKAGE.md:185-188`) has `0` private path echoes and `0` internal IDs.
- **PR `#79` (`origin/feat/gameplay-evidence-export @ e21823abb1`) & PR `#56` (`origin/smith/soko-52-parity-fixes @ b68d743e08`):** Confirmed PR `#79` adds 5 disjoint files cleanly; PR `#56` branch-only files (`tools/check_readme_floors.py`, `tests/test_fresh_clone_prove_floor.py`) are superseded on `main` by `tests/test_readme_floors.py` and `tests/test_fresh_clone.py`.

---

## 4. Adjudicated Itemized Findings (`P1` Blockers & `P2` Non-Blocking)

### PR 1 (`pr/hygiene-guards-license`) — `P0: 0 | P1: 0 | P2: 2` (`CLEAR_FOR_PUBLIC_PR`)
1. **`P2-1` (`mde_soko/compiler.py:179-197`, `hermes P2-2`):** `quantize_sym_per_channel` assigns `np_mod = _require_numpy()` and then calls global `np.*` at `:183-197`; functionally safe since `_require_numpy()` raises on `np is None`, trivial cleanup to use `np_mod`.
2. **`P2-2` (`mde_soko/cli.py:55-65, 81-90`, `hermes P2-3`):** `mde_soko verify` calls `verify_zero_byte_rederivation` unconditionally, raising `ModuleNotFoundError` when `numpy` is absent instead of optionally reporting stdlib TCB/lineage/dataset status first.

### PR 2 (`pr/formal-lean4-packed24-flowcut`) — `P0: 0 | P1: 0 | P2: 4` (`CLEAR_FOR_PUBLIC_PR`)
1. **`P2-1` (`formal/verify_lean_axioms.py:47`, `hermes P1-1` downgraded matching `AUDIT-SOKO-PACKED24-R2` `P2-1`):** `THEOREM_DECL_RE` matches `(private|protected)? theorem <name>`, excluding `@[attr] theorem ...` prefixes (`lemma` and `noncomputable theorem` already fail pure-`Init` Lean `4.36.0` compilation); all `200/200` theorems in PR 2 are plain `theorem`s verified by `VerifyAxioms.lean` and `leanchecker --fresh`.
2. **`P2-2` (`formal/verify_packed24_ternary.py:913-922, 988`, `hermes P2-2`):** Uses lower bounds (`>= 20`, `>= 15`, `>= 1`) rather than asserting exact `48`, `20`, `5` reported in `formal/README.md` / JSON.
3. **`P2-3` (`tests/test_formal_packed24_flowcut.py:93-104`, `hermes P2-3`):** Compiles `packed24_lut.c` without `-mavx2`/`-march=native`, exercising scalar parity in default CI (AVX2 parity `c0afe527...` separately verified on host).
4. **`P2-4` (`formal/README.md:3, 11`, `hermes P2-4`):** Clarify that literal `[]` axiom output is parsed from `#print axioms` while `leanchecker --fresh` verifies kernel replay (`RC=0`).

### PR 3 (`pr/rescue-confident-euler`) — `P0: 0 | P1: 2 | P2: 7` (`FIX_REQUIRED`)
1. **`P1-1` (`experiments/cold_start_macro/plan.py:3, 67-79`, `hermes P1-1`):** Module docstring documents `'P~F' (walk Priest to nearest cell adjacent to Fighter)`, but `Plan.run()` only parses `:` and `>` and **silently drops** `~` or any unknown operator (`self.log.append((line, ''))` with no keys pressed and no error). Fix: either implement `~` or remove `'P~F'` from the docstring AND add `else: raise ValueError(f"unsupported plan directive: {line!r}")` (plus a quick check in `tests/`).
2. **`P1-2` (`evidence/2026-11-20-mcproof-holdout-cap/receipts_analysis.py:26`, `hermes P1-3`):** Nested same-quote f-string `f"..., {', '.join(f'{a} {h[\'total_passed\']}/{h[\'total_count\']}' ...)}"` requires PEP 701 (Python `3.12+`) and fails with `SyntaxError` on `pyproject.toml:10`'s declared minimum `requires-python = ">=3.10"`. Fix: bind helper string/comprehension outside the outer f-string.
3. **`P2-1` (`pr/rescue-confident-euler` commit history, `hermes P1-2, P2-10` downgraded + `vibe P2-1`):** Cherry-picked commits preserve `Claude-Session: https://claude.ai/code/session_01ErDAeDVHYvypUXYPomJWw4` trailers and intermediate `plan.py` `<legacy-home-user-checkout>` history (`2138fb7`); already public on `origin/dvn/confident-euler-k73fiz` and matches `main` convention, optional squash/scrub before PR creation.
4. **`P2-2` (`evidence/2026-11-20-mcproof-holdout-cap/cap_control.py:8, qwen_cut.py:17`, `hermes P2-4`):** Unclosed `open(DS / fn)` handles inside list comprehensions.
5. **`P2-3` (`experiments/cold_start_macro/macro.hpp:5, strat.cpp:4-8, 15, 35`, `hermes P2-5` + host `g++`):** Relies on transitive `#include`s from `native_engine.hpp`; `g++ -Wall -Wextra` warns on unused param `h` (`:15`) and unused var `walls` (`:35`).
6. **`P2-4` (`experiments/cold_start_macro/macro.hpp:32-34`, `hermes P2-6`):** Reads `cur.obj[a]` before checking `if (a < 0) break;`.
7. **`P2-5` (`experiments/route_lineage/report.py:40, 98; experiments/cold_start_macro/iii21_facts.py:47, 62`, `hermes P2-7`):** Missing `max(1, len(...))` / non-negative bounds guards on experiment helpers.
8. **`P2-6` (`tests/test_route_lineage.py:70-74`, `hermes P2-8`):** Asserts simultaneous `kill 11,4 == kill 13,9` timestamp across all 30 routes; does not explicitly assert Fighter `(12,6) -> Down` actor/cell.
9. **`P2-7` (`evidence/2026-11-13-seeded-search-stall/outputs/III-16.cold.opt.json:18`, `hermes P2-9`):** Historical `oracle_py_sha256: 8145f311...` reflects base `9fcb6cf` prior to PR 1's `oracle.py` update (informational provenance note).

### Package & PR `#64` Draft (`SOKO_PR_PACKAGE.md`) — `P0: 0 | P1: 0 | P2: 5` (`CLEAR_FOR_PUBLIC_PR` for PR 1/2 & `#64` Comment)
1. **`P2-1` (`SOKO_PR_PACKAGE.md:192-212`, `hermes P2-4`):** Section 5.1 opens ```` ```diff ```` at `:192`, and context lines `:196` and `:205` contain literal triple backticks, closing the Markdown code fence prematurely; switch outer fence to 4 backticks (````` ````diff `````).
2. **`P2-2` (`SOKO_PR_PACKAGE.md:187, 190-228`, `hermes P1-1` reclassified + `P2-5`):** Labeling the redacted `LEDGER.md` hunk `-engine=<redacted-absolute-workstation-path>/...` as `"Minimal Fix Patch"` should note `"illustrative diff — regenerate against branch HEAD before git apply"`, and comment text (`engine=<repo>/cpp/build/soko_engine`) differs slightly from `run_c8.py` `:221`'s `relative_to(REPO_ROOT)` output (`engine=cpp/build/soko_engine`).
3. **`P2-3` (`SOKO_PR_PACKAGE.md:55`, `hermes P2-4` + `vibe P2-1`):** Clarify that `compiler.py` line `479` was `main`'s pre-PR `np.load(...)` line (moves to `:495` in PR 1) and that `harvester.py` calls `np.asarray`/`np.ascontiguousarray`, not `np.load`.
4. **`P2-4` (`SOKO_PR_PACKAGE.md:153, 159, 161`, `hermes P2-11`):** PR 3 title/body name public branch `dvn/confident-euler-k73fiz`; optional descriptive title (`Add mcproof holdout-cap check, route lineage audit, and cold-start macro search`) and refresh post-`P1` fix.
5. **`P2-5` (`SOKO_PR_PACKAGE.md:6, 240, 243`, `hermes P1-2` reclassified + `vibe P2-2`):** Internal `$HOME/Projects/expedition/worktrees/soko-pr-prep` staging path appears in doc metadata/commands only (Ready-to-Post PR titles, bodies, and PR `#64` comment contain `0` paths/secrets/`Track`/`EXP`/`SOP`/`CS`/`AUDIT`/`#6xxx` tokens).

---

## 5. Ship Gate Summary

- **Ready Now (`$0` push approved once coordinator gives publish go-ahead):** `pr/hygiene-guards-license @ e27a5101` (PR 1), `pr/formal-lean4-packed24-flowcut @ 5f730cb9` (PR 2), and the Ready-to-Post PR `#64` comment (`SOKO_PR_PACKAGE.md:185-188`).
- **Two Surgical Edits Required Before Pushing PR 3:** Fix `experiments/cold_start_macro/plan.py` (`P~F`/unknown-op fail-closed) and `evidence/2026-11-20-mcproof-holdout-cap/receipts_analysis.py:26` (Python `3.10`-compatible f-string) on `pr/rescue-confident-euler`, re-run `3x -I` `test_route_lineage.py` + `plan.py` + `receipts_analysis.py` syntax/import check, and update `SOKO_PR_PACKAGE.md` §4 tip SHA + §5.1 4-backtick fence.
