# Cross-Architecture External Audit Report — `AUDIT-ALETHEIA-WAVE11-15-DELTA` (`Foundation-0/aletheia`, `feat/evidence-tracks-s121-s124-s127 @ 6d233c646b6a`)

- **Audit ID / Queue Item:** `AUDIT-ALETHEIA-WAVE11-15-DELTA` (`#3600` / `#3609`, delta follow-up to `#3562` `AUDIT-ALETHEIA-WAVE11-15-EXT`)
- **Repository / Branch / Commit:** `Foundation-0/aletheia` (`isPrivate == false` verified), branch `feat/evidence-tracks-s121-s124-s127` at `6d233c646b6a282df267cd8a8cae64a8329d41a3` (off `origin/main`, `31` files added, `+11,552/-0`, `0` edits under `aletheia/`)
- **Timestamp (UTC):** `2026-11-26T10:33:00Z`
- **External Collaborators & CLI Provenance (recorded externally per SOP-11, zero model identity inside prompts):**
  1. `opencode v2.4.1` (`--auto --standalone -m opencode-go/kimi-k3.1-pro`, resumed session `ses_de8a75119ffeDy5O5SX7ib0X5x`) — strict read-only isolated worktree snapshot (`745` files)
  2. `hermes v0.23.4` (`hermes chat --oneshot -Q`, resumed session `local-b009d4b5cad6ab49a6deedbc8b5ac9be3f1e5bd3daaa37a528a283f3fb16a400`) — strict read-only isolated worktree snapshot (`745` files)
  3. **Direct Router Independent Execution Verification (`PR5/W11` completion):** Executed full `6/6 ×3 -I`, `204/204 ×3 -I`, `audit-check` on both targets, `git merge-tree`, SHA-256 verification on the 5 updated files, AND completed both `bench_gegenbauer_vs_monomial_attn.py` mutation passes (`13/17` torch-free & `17/17 = 100.0%` PyTorch venv).

---

## 1. Overall Verdict: **PASS** (All Prior `B1`–`B3` & `A1` Closed; `2` Minor Polish Advisories)

Across both independent cross-architecture collaborators (`opencode` & `hermes`) and direct router verification:
- All **3 prior blockers (`B1` collaborator handle `@orda-aska`, `B2` literal `CS-08` codenames, `B3` unqualified host-conditional mutation rate)** and **priority advisory `A1` (`-W error` subprocess forwarding)** from `AUDIT-ALETHEIA-WAVE11-15-EXT` (`#3562`) are empirically verified **CLOSED** at commit `6d233c646b6a282df267cd8a8cae64a8329d41a3`.
- All **5 updated files** match their declared SHA-256 digests and `HEAD` blobs byte-for-byte.
- **No blockers** remain. Every executable gate—including the **PyTorch-enabled `17/17 = 100.0%` (`verdict: PASS`, `survived: 0`) `aletheia mutate`** pass on `bench_gegenbauer_vs_monomial_attn.py`—passed directly with `PRE == POST`, `DIRTY=0`, `PYC=0`, `ELF=0`.
- Two minor polish advisories (`A1`–`A2`) are noted below for clean follow-up documentation/naming polish.

---

## 2. Prior Blocker & Advisory Closure Matrix

| Prior Finding | Verified State at `6d233c646b6a` | Observed Evidence | Status |
| :--- | :--- | :--- | :---: |
| **`B1` (`@` handles)** | **0 collaborator handles** across all 31 added files (`REPORT_S123_STATE_TRANSPORT.md:75` scrubbed) | Remaining `@` occurrences are exclusively Python decorators (`@torch.no_grad()`, `@unittest.skipUnless`), matrix multiplies (`ca @ pa`), revision markers, and throughput units | **CLOSED** |
| **`B2` (`CS-*` codenames)** | **0 literal `CS-\d\d`** tokens across all 31 files | Case-insensitive literal `CS-` scan returns `0`; `track_s122_xpi_gegenbauer/README.md:3` & `bench_gegenbauer_vs_monomial_attn.py:12,402` cleaned (see Advisory `A2` for non-hyphenated validator code `CS08_PARAM_MISMATCH`) | **CLOSED** |
| **`B3` (Host-qualified mutate & `17/17` PyTorch parity)** | Explicitly host-qualified + **`17/17 = 100.0%` PyTorch PASS** | `studies/tracks_s121_s124_s127/README.md:19` & `track_s122_xpi_gegenbauer/README.md:3,9` distinguish **`262/262`** stdlib modules + **`17/17` (`279/279` total) on PyTorch-enabled hosts** vs **`13/17` (`76.47%`) on torch-free Python** where `_train_one` skips. Both regimes reproduced directly (see Advisory `A1` on `REPORT_S122:5`) | **CLOSED** |
| **`A1` (`-W error` forwarding)** | **Live empirical propagation confirmed** | Instrumented `_run_py` probe shows parent `-W error` forwards `-W error` to child argv (`sys.warnoptions == ['error']`, `warnings.filters[0]` = `'error'`); injected `RuntimeWarning`/`UserWarning` raised and caused `_run_py` failure (`WARN_RAISED=yes`); 0 `filterwarnings`/`simplefilter`/`-W ignore` in all 31 files | **CLOSED** |

### Updated 5-File SHA-256 Binding & `HEAD` Blob Parity (All `True`)
- `studies/tracks_s121_s124_s127/README.md`: `580fbd57c891c4684e2c89150eb1be46927f4b4bfc3bd0083eb56b2ab677dc37`
- `studies/tracks_s121_s124_s127/track_s122_xpi_gegenbauer/README.md`: `e5c2a4ba00f227cc58a0557290161080c23ea622eaa5b5b93dfcf945968cd093`
- `studies/tracks_s121_s124_s127/track_s122_xpi_gegenbauer/bench_gegenbauer_vs_monomial_attn.py`: `1625b12b96ec742a3b1500693eca7494e584c85cbb6f32600b8118bad3dfff1b`
- `studies/tracks_s121_s124_s127/track_s123_sfast_state_transport/REPORT_S123_STATE_TRANSPORT.md`: `428d3170adf4b1c769e43108b039d2149157d1ceb34ea8768ccbe8f47a235568`
- `tests/test_tracks_s121_s124_s127.py`: `3d2569f4425f6a11dee9b111465e23ce0b43f3502b69a05a118befc7cb06cce2`

---

## 3. Executed Gates & Verification Matrix

| Gate / Target | Mode / Environment | Directly Observed Result |
|---|---|---|
| **Targeted Suite (`tests/test_tracks_s121_s124_s127.py`)** | `/usr/bin/python3` (`-I -B`, `-I -O -B`, `-I -B -W error`) | **`6/6 OK` ×3**, `0` skips (`2.665s` / `2.687s` / `2.601s`), identical across all 3 modes |
| **Master Suite (`tests/run_all.py`)** | `/usr/bin/python3` (`-I -B`, `-I -O -B`, `-I -B -W error`) | **`204/204 OK` ×3**, `0` skips; OpenCode verified identical stdout SHA-256 `b0964f9c49953521cd1c10f41406431f44fda5cde4bf32a0caf23413d6a90f34` across all 3 modes (`13/13` R5 self-check inside suite) |
| **R5 Standalone (`test_bench_gegenbauer_r5.py`)** | `/usr/bin/python3` vs GPU venv Python (`-I -B`) | System Python: `3 tests OK (skipped=1)` (expected PyTorch skip); PyTorch venv: `3 tests OK (0 skips)` |
| **Mutation (`bench_gegenbauer_vs_monomial_attn.py`)** | Stock `/usr/bin/python3` (`--max-mutants 0 --workers 4`) | **`13/17 = 76.47%`** (`verdict: FAIL`, `4` survivors in `_train_one` lines `362, 365, 367` due to absent PyTorch — matches documented torch-free scope) |
| **Mutation (`bench_gegenbauer_vs_monomial_attn.py`)** | PyTorch venv (`--max-mutants 0 --workers 4`) | **`17/17 = 100.0%`** (`verdict: PASS`, **`0` survived**) — full **`279/279 = 100.0%`** bundle coverage on PyTorch hosts confirmed |
| **`aletheia audit-check` (studies bundle)** | `--lean-audit --strict-ancestors --safety-scan --strict-unseeded --json` | **`PASS`** (`passed: true`, `files_scanned: 30`, `py_files_scanned: 16`, `json_files_scanned: 7`, `leak_count: 0`, `bare_assert_count: 0`, `unseeded_rng_warning_count: 0`, `safety_findings_count: 0`) |
| **`aletheia audit-check` (test file)** | `--strict-ancestors --safety-scan --strict-unseeded --json` | **`PASS`** (`passed: true`, `files_scanned: 1`, `leak_count: 0`, `bare_assert_count: 0`, `unseeded_rng_warning_count: 0`, `safety_findings_count: 0`) |
| **Merge-Tree Check** | `git merge-tree --write-tree origin/main HEAD` | **`RC=0`** (no conflicts: `5e6af0b4f06520f62a8b64873b303702d510a1` against base `origin/main`; `2af7ce271d750a00eefd3d3f349f99dac21bab1a` after `origin/main` advanced to `7da7c5b666c3`) |
| **Git & Energy Hygiene** | `git diff origin/main...HEAD`, DCO, telemetry check | `31` `A` files (`+11,552/-0`), `aletheia/` edits `0`, CRLF `0`, `git diff --check RC=0`, DCO `Signed-off-by: shahid arifuddin`, `0` `/home/` or `/Users/` paths, `0` bare `assert`, `0` `mJ/tok` claims (`README.md:18` scopes `power_draw_w` as uncontrolled telemetry, not energy/power claim) |

---

## 4. Residual Advisories & Read-Only Cleanliness

- **[ADVISORY `A1`] Unqualified `17/17` shorthand in S122 Report:** `studies/tracks_s121_s124_s127/track_s122_xpi_gegenbauer/REPORT_S122_XPI_GEGENBAUER_ATTN.md:5` still states `` `17/17 = 100.0%` `aletheia mutate` `` without repeating *"on PyTorch-enabled hosts (`13/17` torch-free)"*, unlike `studies/tracks_s121_s124_s127/README.md:19` and `track_s122_xpi_gegenbauer/README.md:3,9`.
- **[ADVISORY `A2`] Non-hyphenated internal code identifier (`CS08`):** While literal `CS-\d\d` is `0` across all 31 files, `studies/tracks_s121_s124_s127/track_s122_xpi_gegenbauer/bench_gegenbauer_vs_monomial_attn.py:143,148` (and matching schema keys/tests) retains `"cs08_param_counts"` and error code `"CS08_PARAM_MISMATCH"` as a matched-budget parameter guard identifier. Consider neutral naming (e.g., `matched_budget_param_counts` / `PARAM_BUDGET_MISMATCH`) if strict hygiene scrubs internal abbreviations too.

### Strict Read-Only & Environment Hygiene
- `PRE == POST` verified byte-identical across all **`745/745`** tracked+untracked worktree files in both isolated collaborator snapshots (`repo_opencode` and `repo_hermes`), `DIRTY=0`, `PYC=0`, `ELF=0`.
- Source repo `PRE == POST` (`SRC_DIRTY=0`, `SRC_PYC=0`), `HEAD` unchanged (`6d233c646b6a282df267cd8a8cae64a8329d41a3`).
- Temporary probe scratch and raw CLI snap directories removed (`CLEANUP OK`), GPU untouched (`CUDA_VISIBLE_DEVICES=""`), zero pushes executed.
