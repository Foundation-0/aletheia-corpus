# Coordination Plan: `Moissanite-Labs/holosphere#7` vs. Staged `holosphere-issue4-followups` (`7c5d3de7`) & `PR #5` R2 (`05a84a15`)

**Date:** 2026-11-26  
**Scope:** Strictly read-only comparative analysis of open collaborator PR [`Moissanite-Labs/holosphere#7`](https://github.com/Moissanite-Labs/holosphere/pull/7) (`feat/stack-router-and-ci-gates` @ `3a6f4dd1f21015b9b62636b50fe0ae9547c38908`, `8 files, +768 / -32`, `5/5` CI GREEN), staged local `publish/holosphere-issue4-followups` (`fix/issue-4-cert-ci-and-digests` @ `7c5d3de7b6f04907e7081ffdec612661adc4ebb5`, `17 files, +835 / -89`), and staged local `PR #5` R2 (`publish/holosphere-pr4-e2e-engine`, `feat/holosphere-v3-e2e-cuda-engine` @ `05a84a156a88802f92c03e66ac6f5b7619975192`), all off `origin/main` (`1c790ac225e869506e651fcb88f7c90fa1613e6a`).

---

## 1. Exact 8-Item `Moissanite-Labs/holosphere#4` Coverage Matrix

| #4 Item | Requirement in `Moissanite-Labs/holosphere#4` | `PR #7` (`3a6f4dd1`) | Staged `issue4` (`7c5d3de7`) | Verdict / Delta |
| :---: | :--- | :---: | :---: | :--- |
| **1** | Ship a `51`-theorem `lean/holosphere_lean_certificate.json` (or narrow PR `#3` wording) | **NOT CLOSED** (`0` files in `lean/`) | **CLOSED** (`5/5` modules, `51/51` theorems, `certificate_sha256=35f94fd6...`, `SEC_SUITE_*`, `\bbv_decide\b` in `R07`, `100%` mutate) | **Unique to `issue4`** |
| **2** | Install `leanprover/lean4:v4.36.0` in `.github/workflows/ci.yml` so live `--verify-all-lean` is required | **PARTIAL + SUPPLY-CHAIN RISK** — uses unpinned `curl -sSf .../elan-init.sh \| sh` on `3.12` leg only (`3.11`/`3.13` skip; no `lean/test_holosphere_lean_r5.py` 3-mode `-I`; no cache; fails `--safety-scan`) | **CLOSED (HARDENED)** — dedicated required `verify-lean-51` job with SHA-256-verified official `lean-4.36.0-linux.tar.zst` (`2b7ab1ed...`) + commit-pinned `actions/cache@0057852b...` (`0` `curl \| sh`), running `--check`, `--verify-all-lean`, and 3-mode `-I` `lean/test_holosphere_lean_r5.py` (`0` skips) | **Replace `PR #7`'s `curl \| sh` with `issue4`'s `verify-lean-51`** |
| **3** | Add a 40-kernel `ptxas` / zero-spill `Makefile` target (and CI receipt check) covering S117 & V3 `.cu` files | **PARTIAL** — `make cuda-build` compiles all 3 `.cu` files (leaves `.so` artifacts; does not parse/gate `ptxas` spills); `make check-zero-spill` is an inline one-liner checking only `nonzero_spill_kernels == 0` & `cu_sha256` on 2 receipts (not wired into CI; misses kernel counts & `27` SU(2) kernels) | **CLOSED (HARDENED)** — pure-stdlib `holosphere/kernels/ptxas_check.py` (`22/22 = 100%` mutate): `make cuda-verify-ptxas` (wired into CI `verify-cpu`) + `make cuda-build-all` compiling all `40/40` kernels (`27 + 11 + 2`) in ephemeral temp dir (`0` `.o`/`.so` residue) and parsing `ptxas` spill/stack output fail-closed | **Upgrade `PR #7` to `ptxas_check.py`** |
| **4** | Exact PR summary shortstat matching `git diff --shortstat origin/main...HEAD` | **N/A** (historical `#3` note) | **CLOSED** (`17 files changed, 835 insertions(+), 89 deletions(-)` verified exact) | **Apply exact shortstat to final PR** |
| **5** | Clarify `include/razor_abi_4byte_sys.h` as "layout-compatible" (`Apache-2.0` vs `silisense` `MIT` + distinct guard) | **NOT CLOSED** (`0` edits to header or docs) | **CLOSED** across `include/razor_abi_4byte_sys.h`, `holosphere/kernels/csrc/README.md`, and `README.md` | **Unique to `issue4`** |
| **6** | Always-on `128/128` `silisense` `profile_sha256()` parity in `tests/test_telemetry_cayley_vardepth.py` (zero CI skips) | **CLOSED (AGGREGATE ONLY)** — checks inline aggregate SHA-256 `cd9f310972496e171bacee072ccbbe36113c708940af279079c257625695516d` (`64` unique digests) + keeps live `../silisense` check | **CLOSED (SUPERSET)** — vendors all `128` individual per-profile digests + `silisense @ d621fd00` provenance + identical aggregate SHA-256 `cd9f3109...` in `tests/fixtures/silisense_128_profile_digests.json` + keeps live sibling check | **Superset in `issue4`** (exact same `cd9f3109...` hash; per-case diagnostics) |
| **7** | Add top-level `zero_spill_kernels` to V3 receipt & scope `40/40` register counts to `nvcc 13.4.92` | **NOT CLOSED** (`0` receipt or `chunk32_ops.py` edits) | **CLOSED** — adds `"zero_spill_kernels": 2` & `"toolchain_note"` to receipts, enforces `require_zero_spill_key=True` in `holosphere/chunk32_ops.py` (`49/49 = 100%` mutate), adds `PTXAS_ZERO_SPILL_KEY` negative test | **Unique to `issue4`** |
| **8** | Separate mechanically checked receipts from live RTX 3080 measurement claims | **NOT CLOSED** (`0` doc edits) | **CLOSED (NEEDS OWNER ENERGY TIGHTENING)** — adds scope disclaimers in `README.md` & `holosphere/kernels/csrc/README.md` (see Section 3 below) | **Unique to `issue4` (+ tighten energy caveat)** |

### Orthogonal Value Added ONLY by `PR #7` (Preserve!)
- **`CMakeLists.txt` + `holosphere/kernels/csrc/razor_abi_host_verify.c` + CI C11/C++17 Razor ABI step:** Adds a real C/C++ translation unit that fixes the failing `CodeQL / Analyze (c-cpp)` workflow on `main` and mechanically validates `HoloSphereRazorCanary64` / `HoloSpherePiRollback16` layout and exhaustive `16` SEC / `120` DED syndromes under `-Wall -Wextra -Werror -pedantic`.
- **`holosphere/stack_router.py` + `holosphere/__init__.py` + `tests/test_stack_router.py`:** Zero-dependency 4-repo inference stack router (`417` LOC + `164` LOC 3-mode `-I` unit tests).

---

## 2. Exact File Overlap & 6-Pair `git merge-tree` Conflict Map

Simulated cleanly in an isolated bare clone (zero writes to any staging repository):

| Pair Tested (`git merge-tree --write-tree --name-only`) | Exit Code | Conflicting Files | Overlapping Files That Auto-Merge Cleanly |
| :--- | :---: | :--- | :--- |
| `main (1c790ac2)` + `PR #7 (3a6f4dd1)` | **`0`** | None | — |
| `main (1c790ac2)` + `PR #5 R2 (05a84a15)` | **`0`** | None | — |
| `main (1c790ac2)` + `issue4 (7c5d3de7)` | **`0`** | None | — |
| **`PR #5 R2 (05a84a15)` + `issue4 (7c5d3de7)`** | **`0`** | **None** | `Makefile`, `README.md`, `holosphere/kernels/csrc/README.md` (`100%` hunk-disjoint) |
| **`PR #7 (3a6f4dd1)` + `issue4 (7c5d3de7)`** | **`1`** | `.github/workflows/ci.yml`, `tests/test_telemetry_cayley_vardepth.py` | `Makefile` (auto-merges textually because `PR #7` edits L5–58 and `issue4` appends L58+, but targets should be deduplicated) |
| **`PR #7 (3a6f4dd1)` + `PR #5 R2 (05a84a15)`** | **`1`** | `Makefile`, `holosphere/__init__.py` | None |

### File-by-File Disjointness Breakdown
- **Unique to `PR #7` (4 files):** `CMakeLists.txt`, `holosphere/kernels/csrc/razor_abi_host_verify.c`, `holosphere/stack_router.py`, `tests/test_stack_router.py`.
- **Unique to `PR #5 R2` (9 files):** `holosphere/e2e_engine.py`, `holosphere/e2e_inference.py`, `holosphere/kernels/csrc/holosphere_v3_ext.cu`, `holosphere/kernels/csrc/holosphere_v3_infer_sm86.cu`, `holosphere/kernels/csrc/mlos_zone_b_s117_e2e_engine.json`, `holosphere/kernels/csrc/ptxas_e2e_engine_zero_spill_receipt.json`, `holosphere/kernels/csrc/s117_e2e_inference_live_results.json`, `holosphere/kernels/csrc/s117_e2e_training_live_results.json`, `tests/test_e2e_engine_r5.py`.
- **Unique to `issue4` (12 files):** `holosphere/chunk32_ops.py`, `holosphere/kernels/ptxas_check.py`, `holosphere/kernels/csrc/ptxas_s117_zero_spill_receipt.json`, `holosphere/kernels/csrc/ptxas_v3_frontier_zero_spill_receipt.json`, `include/razor_abi_4byte_sys.h`, `lean/README.md`, `lean/holosphere_lean_certificate.json`, `lean/holosphere_lean_oracle.py`, `lean/test_holosphere_lean_r5.py`, `lean/verify_holosphere_lean.py`, `tests/fixtures/silisense_128_profile_digests.json`, `tests/test_s117_chunk32_and_h256.py`.
- **Shared across 2+ branches (6 files):**
  - `.github/workflows/ci.yml` (`PR #7` vs `issue4` -> **conflict** on L21–58).
  - `tests/test_telemetry_cayley_vardepth.py` (`PR #7` vs `issue4` -> **conflict** on L205–238).
  - `Makefile` (`PR #7` vs `PR #5 R2` -> **conflict** on `.PHONY`/help/cuda targets; `PR #7` vs `issue4` -> clean textual auto-merge, minor target duplication).
  - `holosphere/__init__.py` (`PR #7` vs `PR #5 R2` -> **conflict** on `TYPE_CHECKING`, `_LAZY_EXPORTS`, `__all__`).
  - `README.md` & `holosphere/kernels/csrc/README.md` (`PR #5 R2` vs `issue4` -> **0 conflicts**, 100% hunk-disjoint).

---

## 3. Standing Owner Energy Policy (`2:15 AM CT Nov 26`) Audit of `issue4 @ 7c5d3de7`

Inspecting the two touched documentation hunks in `7c5d3de7`:
- **`README.md:58`** and **`holosphere/kernels/csrc/README.md:31`** currently echo the literal string `0.4105 mJ/tok` from Issue `#4` Item 8 inside the newly added disclaimer paragraphs ("Live RTX 3080 runtime figures ... including `148,382.09 tok/s`, `0.4105 mJ/tok`, ... are **author-reported GPU measurement claims**, not re-run in CPU CI and not bound by the offline `ptxas` receipts").
- **Assessment:** Although these sentences explicitly *disclaim* the figure rather than presenting it as a controlled certificate, repeating a laptop `mJ/tok` number without explicitly stating that **RTX 3080 (`GA104M`) laptop `mJ/tok` and `W` readings are uncontrolled laptop telemetry — never controlled energy claims or MLOS Zone-B energy certificates** falls short of the post-review Owner Energy Policy (`2:15 AM CT Nov 26`).
- **Exact Post-Audit Fix (apply ONLY AFTER `AUDIT-HOLOSPHERE-ISSUE4-EXT` finishes!):**
  1. Remove the repeated `0.4105 mJ/tok` numeric literal from both newly added paragraphs (`README.md:58` and `holosphere/kernels/csrc/README.md:31`), keeping all non-energy Item 8 figures (`148,382.09 tok/s`, `2.409× / 3.022×`, `20.51 / 21.52 us/tok`, `46,468 tok/s`, `598.83 MiB`, `1.24e-14`, BER canary `0 / 16 / 0.0 / 1`, `1.96e-7` vs FP64) clearly labeled as **author-reported GPU measurement claims**.
  2. Append one explicit sentence to both scope notes: *"Any `mJ/tok` or `W` readings in the pre-existing RTX 3080 (`GA104M`) laptop notes/table are uncontrolled laptop telemetry — not controlled energy measurements and not MLOS Zone-B energy certificates."*
  3. Zero overlap with `PR #5 R2`'s hunks is preserved (`git merge-tree RC=0`).

---

## 4. Recommended Post-Audit Layering Strategy

### Preferred Sequence (Zero Wasted Rework, Zero `curl | sh` Regression)
1. **Land `PR #5` R2 (`05a84a15`) First (once `AUDIT-HOLOSPHERE-PR5-DELTA` passes):**
   - Already open as `PR #5`, clean `RC=0` against `main`, and `RC=0` against `issue4 @ 7c5d3de7`.
2. **Coordinate `PR #7` (`3a6f4dd1`) Review / Merge Next:**
   - Strongly keep `PR #7`'s `CMakeLists.txt`, `holosphere/kernels/csrc/razor_abi_host_verify.c`, C11/C++17 CI step (unblocks CodeQL C/C++), and `holosphere/stack_router.py` + tests.
   - Flag `PR #7`'s unpinned `curl -sSf .../elan-init.sh | sh` in review (or plan immediate replacement in Step 3) and note the minor `Makefile` / `holosphere/__init__.py` rebase onto `PR #5` R2.
3. **Rebase `holosphere-issue4-followups` Onto Post-(`#5` + `#7`) `main` as the Final `#4` Closure PR (`Closes #4`):**
   - **Carry all 5 unique `#4` closures untouched:** `51/51` Lean 4.36.0 certificate (`35f94fd6...`) + `bv_decide` guard (Item 1), exact shortstat (Item 4), layout-compatible header/docs (Item 5), `zero_spill_kernels` + `nvcc 13.4.92` scoping + `require_zero_spill_key=True` (Item 7), and Owner-Energy-hardened measurement-scope notes with `0` newly added `mJ/tok` literals (Item 8).
   - **Harmonize the 3 overlapping files cleanly (strict upgrades over `PR #7`):**
     - `.github/workflows/ci.yml`: Keep `PR #7`'s C11/C++17 Razor ABI step; replace `PR #7`'s `curl | sh` Lean step with `issue4`'s SHA-256-pinned `verify-lean-51` job (`2b7ab1ed...` + `actions/cache@0057852b...` + 3-mode `-I` `lean/test_holosphere_lean_r5.py`) and add `ptxas_check.py --verify-receipts --json` to `verify-cpu`.
     - `Makefile`: Keep `PR #7`'s `check-zero-spill` target name as an alias or delegate to `holosphere/kernels/ptxas_check.py --verify-receipts`, and retain `cuda-build-all` (clean temp-dir `40/40` zero-spill verifier leaving zero `.so` residue).
     - `tests/test_telemetry_cayley_vardepth.py`: Keep `tests/fixtures/silisense_128_profile_digests.json` (validates both all `128` individual hashes AND the exact same `cd9f3109...` aggregate digest from `PR #7`, plus live sibling check).

### Fallback Sequence (If `PR #7` Stays Unmerged While Waiting on Review)
- Because `PR #5 R2 (05a84a15)` + `issue4 (7c5d3de7)` already merge cleanly (`RC=0`), after `AUDIT-HOLOSPHERE-ISSUE4-EXT` completes and we apply the 2-sentence Owner Energy tightening (removing `0.4105 mJ/tok` from our added prose), `issue4` can open and merge right alongside `PR #5 R2`, letting `PR #7` rebase cleanly as a focused `CMake/CodeQL + stack_router` PR without duplicating `#4` CI/digest work or introducing `curl | sh`.
