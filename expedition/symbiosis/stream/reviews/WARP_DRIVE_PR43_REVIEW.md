# Clean-Room Review: `Moissanite-Labs/warp-drive#43` (`458608a3`)

- **Repository:** `Moissanite-Labs/warp-drive` (`isPrivate=false`)
- **PR:** `#43` (*"Add the 2026-11-22 audit record (findings, checkers, issue drafts)"*, `OPEN`, `draft=false`, `MERGEABLE`, `base=main`, `head=audit/2026-11-22`)
- **Audited Head:** `458608a351ac2033de51e17ee233f9f6a2b020ba` (tree `83ad8365a2fb40cd7c5c8aa6a967a14d297de1c4`, `2` commits off merge-base `063aaeeba9638c51c7f3fbb4ea86d5af11a3ee67`, strictly add-only: `11` files under `audits/2026-11-22/`, `+1,377/-0`, `GHA_DIFF=0`)
- **Live `origin/main` at Audit Time:** `6dcf915812c14d37a86e7a5e8bff65517d038a57` (`2` add-only study PRs ahead of `063aaee`: `#35 @ 17a8de4`, `#23 @ 6dcf915`; clean `git merge-tree --write-tree` `rc=0` against `origin/main` and against open PRs `#41`, `#59`, `#60`, `#61`)
- **Recommendation:** **`REQUEST_CHANGES`** (strong, substantive audit whose technical findings `F1`–`F10`, `S1`, `D1`, `D2`, `C1`–`C3` all reproduce accurately against `063aaee` and live `main`, held back by `1` real checker bug + uncaught crash on PR `#59`/`#60` contradicting PR `#43`'s own comments, `1` public-repo internal bus leak, `1` undeclared-dependency checker break on zero-dep hosts, and `4` internal doc/manifest/hash contradictions — all fixable in one tiny surgical commit).

---

## 1. What Verified Cleanly (Independently Reproduced)

- **Static Hygiene (`aletheia v2.0.0 audit-check audits/2026-11-22 --strict-ancestors --safety-scan`):** `PASS` (`11` files scanned, `7` `.py`, `0` bare `assert`s, `0` CRLF, `0` `__pycache__`, `0` path leaks, `0` safety findings).
- **Manifest Integrity (`audits/2026-11-22/MANIFEST.sha256`):** **`10/10 OK`** (`sha256sum -c MANIFEST.sha256` exits `0`).
- **All `15/15` Filed Issues Confirmed Live:** GitHub issues `#44`–`#58` (`OPEN`) match `issues.md` Drafts `F1`–`F10`, `S1`, `D1`, `D2`, `C1`, `C2` verbatim in titles and labels (`needs decision` label created and attached to `#44`, `#51`, `#56`), with Draft `C3` held back as stated in PR `#43`'s body.
- **Core Technical Findings Confirmed Live on Both `063aaee` and Live `origin/main @ 6dcf9158`:**
  - `F1`–`F10` all reproduced live via `laneA_probes.py` (exact output SHA-256 `27aef84f4366123d...` matching `README.md:92` across `-I -B`, `-I -O -B`, `-I -B -W error`), `laneA_probes2.py`, and `falsify_probe.py`:
    - `F1`: invented self-hashed `FixedRadixCertificate` passes `verify_division_free` (`passed=True`); `bool` metric rejected.
    - `F2`: `verify_stage1(adapter_path=None)` returns `adapter_file_verified=False`; `WarpModeld.__init__` defaults `require_loaded_adapter_files=False` vs `cli.py` default `True`.
    - `F3`–`F10`: NaN scalar `ACCEPT`, tampered `ReceiptLog.append` succeeds, missing `list_slots` returns `True`, `list_lora_adapters` coerces `bool` id -> `1` & string `"nan"` -> `NaN`, `compile_and_bind` mounts before `candidate_digest_recorded`, kill switch absent from `infer`/`complete`, live `SignedLedger.append` trusts memory head, `validate_propose_context` accepts NaN constraint & `json.dumps` emits bare `NaN`.
  - `S1`: `experiments/demo-2026-11-22/receipt.schema.json` sets `properties.receipt_schema_version` to bare string `'0.1.0'` instead of `{"const": "0.1.0"}`.
  - `D1` & `D2`: `README.md:41` (`unittest`), `:77` (`53 passing... plus 1 opt-in live test`), and `:79` (`16.71 us`, `4.90 s`, `4.22 ms`, `84,384` bytes) confirmed verbatim.
  - `C1`: live `gh pr view 37` (`e39c6ba4`, `OPEN`, `CHANGES_REQUESTED`) and `gh pr view 41` (`0d3b5514`, `OPEN`, `0` reviews) confirm all `3` files of PR `#37` (`canary.py`, `verifier.py`, `tests/test_trust_boundary_residuals_31.py`) sit inside PR `#41`'s `8` files.
- **Cross-Check Against Open Fix PRs (`#41`, `#59`, `#60`, `#61`):**
  - `PR #41 @ 0d3b5514`: `F5` already closed (`F5_no_list_slots_clean=False`); `F1`–`F4`, `F6`–`F10` remain open.
  - `PR #59 @ 22ccaf93`: `apply_acceptance_policy` raises `ControllerError: task top1 must be finite, got nan` (closing `F3`).
  - `PR #60 @ 7369d3ee`: `list_lora_adapters` raises `LlamaClientError: adapter id must be an exact integer, got bool` (closing `F6`).
  - `PR #61 @ d01ead3c`: `falsify_probe.py` reports `F9_append_after_tamper=raise:LedgerTamperError` (closing `F9`).

---

## 2. Concrete Findings to Close Before Merge (`REQUEST_CHANGES`)

### 1. `WD43-01` [HIGH/MED] — `falsify_probe.py` Has a Live Manifest Check Bug (`MAN_file_sha_match=False`) and Uncaught Crashes on PR `#59`/`#60` Contradicting PR `#43`'s Comments
- **Where:** `audits/2026-11-22/checkers/falsify_probe.py:45, 76, 179` (and `laneD_checker.py:90`).
- **Observed (a) — False `MAN_file_sha_match=False`:** `experiments/demo-2026-11-22/manifest.sha256` uses standard `sha256sum` format (`63aae13a...  manifest.json`). Line `179` compares the bare 64-hex digest against `.read_text().strip()` instead of `.split()[0]` (as `laneB_checker.py:64` does), so `falsify_probe.py` outputs **`MAN_file_sha_match=False`** at both `063aaee` and live `origin/main @ 6dcf9158` — directly contradicting `README.md:77` (*"All 10 manifest digests and the combined digest recompute clean"*).
- **Observed (b) — Uncaught crashes on `PR #59` & `PR #60` contradicting PR `#43` comments:** Comments `#issuecomment-7087238471` and `#issuecomment-7087324298` on PR `#43` claim `falsify_probe.py` prints `F3_nan_verdict=raise:ControllerError`, `F4_append_after_tamper=raise:ControllerError` at `PR #59 @ 22ccaf93`, and `F6_bool_id=raise:LlamaClientError`, `F10_nan_constraint_accepted=raise:CerebrasSchemaError` at `PR #60 @ 7369d3ee`. In the committed `falsify_probe.py @ 458608a3`, neither line `45` (`apply_acceptance_policy(...)`) nor line `76` (`c.list_lora_adapters()`) is wrapped in `try/except`:
  - On `PR #59 @ 22ccaf93`, `falsify_probe.py` crashes uncaught at line `45` (`ControllerError: task top1 must be finite, got nan`, `rc=1`, `0` output lines — never reaches `F4`–`F10`).
  - On `PR #60 @ 7369d3ee`, `falsify_probe.py` crashes uncaught at line `76` (`LlamaClientError: adapter id must be an exact integer, got bool`, `rc=1`, `0` output lines — never reaches `F7`–`F10`).
- **Fix:** Parse `(expdir/"manifest.sha256").read_text().split()[0]` at `falsify_probe.py:179` (and `laneD_checker.py:90`), and wrap `F3` (`:45`) and `F6` (`:76`) in `try/except` blocks matching `F1`, `F4`, `F9`, `F10` so `falsify_probe.py` actually emits the documented `raise:<ExcType>` lines on fixed branches.

### 2. `WD43-02` [MED] — Internal Orchestration Bus Metadata Leaked in Public Repo (`README.md:9, 124`)
- **Where:** `audits/2026-11-22/README.md:9` and `:124`.
- **Observed:**
  - Line `9`: `- Claim record: Divan bus seq 1737 by amp-vela.`
  - Line `124`: `- PR 11 lane 7 fail open list was triaged on the bus at seq 1731. It is not refiled here.`
- **Impact:** `Moissanite-Labs/warp-drive` is public (`isPrivate=false`). Private internal bus sequence IDs (`Divan bus seq 1737`, `bus at seq 1731`) and internal agent handles (`amp-vela`) cannot be resolved or audited by external readers.
- **Fix:** Remove internal bus sequence numbers and internal agent handles from `README.md:9` and `:124`, linking instead to public GitHub commit/PR review URLs (`PR #11`).

### 3. `WD43-03` [MED] — Undeclared Third-Party Dependencies (`pytest`, `jsonschema`) Break `3/7` Checkers Under `python3 -I -B` in a Zero-Dependency Repo
- **Where:** `checkers/laneA_probes3.py:9`, `checkers/laneB_checker.py:84`, `checkers/run_pytest_iso.py:9`, `checkers/laneA_probes2.py:30`, `checkers/falsify_probe.py:154,161`, and `README.md:72, 88-98`.
- **Observed:** `README.md:83` notes the repo has zero dependencies, yet on a clean stdlib Python 3 host:
  - `laneA_probes3.py`, `laneB_checker.py`, and `run_pytest_iso.py` exit **`rc=1`** with `ModuleNotFoundError` (`pytest` / `jsonschema`).
  - `laneA_probes2.py` prints `P8_order_fakes: ERR :: No module named 'pytest'` (hash `7ad7a8c6...` vs `README.md:93` `3c7e7655...`).
  - `falsify_probe.py` prints `SCHEMA_check=raise:ModuleNotFoundError` and `SCHEMA_steelman_check=raise:ModuleNotFoundError` (hash `b4ad966b...` vs `README.md:97` `57895e7c...`).
  - Plain `PYTHONPATH=src python3 -B -m unittest discover -s tests` (`README.md:72`) also reports **`Ran 129 tests ... FAILED (errors=1, skipped=2)`** on a stdlib-only host because `tests/test_experiment_controller.py:14` imports `pytest` (`128 OK` requires `pytest` installed or excluding that module).
- **Fix:** Either document `pytest` and `jsonschema` explicitly as prerequisites for those checkers in `README.md:88` and qualify `unittest discover`'s `128 OK` count, or replace `laneA_probes3.py`'s `test_experiment_controller` import with inline stdlib fakes (as `falsify_probe.py:84-91` already does) and handle optional `jsonschema` cleanly in `laneB_checker.py`.

### 4. `WD43-04` [MED] — Four Internal Factual, Manifest, and Hash Contradictions (`README.md` & `issues.md`)
- **Where:** `audits/2026-11-22/README.md:34, 67, 96, 101, 139` and `audits/2026-11-22/issues.md:3`.
- **Observed:**
  1. `README.md:101` states *"Byte counts sit in MANIFEST.sha256."* Live `MANIFEST.sha256` (`10` lines) holds only `<sha256>  <filename>` entries and **zero byte counts**.
  2. `README.md:34` (*"Nobody committed, pushed, filed issues, or commented on GitHub in this audit"*), `README.md:139` (*"Nothing has been filed"*), and `issues.md:3` (*"Nothing below has been filed"*) contradict PR `#43`'s own body (*"Fifteen are filed alongside this pull request"*) and live GitHub issues `#44`–`#58`.
  3. `README.md:96` pins `laneD_checker.py` output hash prefix `7055aaa4b67337c7`, which does not reproduce either on `pr43 @ 458608a3` (`a794e9ab0893cd82...`, because `laneD_checker.py` hashes `git rev-parse HEAD` and `git ls-files`, which shift once PR `#43` commits `audits/2026-11-22/`) or even on the audited base `063aaee` (`c988d1a5ad6b1632...`).
  4. `README.md:67` states *"Severity counts: High 3, Medium 6, Low 6, Question 1. Total actionable findings: 16. F8 counts as a question, not a counted defect."* (`3 + 6 + 6 = 15` defects + `1` product question = `16` items).
- **Fix:** Remove the false byte-count claim (`:101`), reconcile the filed-issue status with `#44`–`#58` (`README.md:34,139`, `issues.md:3`), clarify `15 defects + 1 open product question (16 items total)` (`:67`), and note that `laneD_checker.py`'s output depends on `HEAD` and tracked files (or recompute and pin its exact hash at the final commit) and regenerate `MANIFEST.sha256`.

### 5. `WD43-05` [LOW] — Minor Probe & Attribution Notes (Non-Blocking)
- **`F6` stub precision (`falsify_probe.py:75`):** Stubs Python `float("nan")` rather than string `"nan"` (unlike `laneA_probes2.py:14`), slightly softening the exact `findings.md:60-62` narrowing (bare JSON `NaN` is rejected at parse; string `"nan"` is what passes `float()`).
- **`D2` upstream provenance (`findings.md:125-132`, `issues.md:225-239`):** Accurate that `warp-drive` holds no local receipt for `README.md:79`'s `16.71 us` / `4.90 s` / `4.22 ms` / `84,384 B` run; note for attribution clarity that those figures came from the parent `siliconcordat/warp` Wave 4 `llama-server 0.5.0-dev` run documented in `siliconcordat/.github` (`STATUS.md` / `UPDATES/2026-11-19-wave1-4-update.md`) prior to the fork.

---

## 3. Ready-to-Post GitHub Review Body (`REQUEST_CHANGES`)

> **Clean-room review of `PR #43 @ 458608a3`** (read-only offline replay against `063aaee`, live `main @ 6dcf9158`, and open PRs `#41`, `#59`, `#60`, `#61`).
>
> The underlying audit is strong and well-structured: `MANIFEST.sha256` verifies `10/10 OK`, `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan` passes on all `11` files (`0` bare asserts, `0` CRLF, `0` safety findings), `git merge-tree` is clean against `main` and `#41`/`#59`/`#60`/`#61`, all `15` filed issues (`#44`–`#58`) match `issues.md`, and the core findings (`F1`–`F10`, `S1`, `D1`, `D2`, `C1`) all reproduce cleanly (`laneA_probes.py` matches `27aef84f4366123d` across `-I -B`, `-I -O -B`, `-I -B -W error`).
>
> Requesting a small cleanup commit before merge for 4 concrete issues reproduced live:
>
> 1. **`checkers/falsify_probe.py` live bugs (`:45`, `:76`, `:179`):**
>    - Line `179` compares `sha256(manifest.json)` to `(expdir/"manifest.sha256").read_text().strip()` (which includes the trailing `  manifest.json` filename) instead of `.split()[0]` (as `laneB_checker.py:64` does), so `falsify_probe.py` prints `MAN_file_sha_match=False` on both `063aaee` and `main @ 6dcf9158` (contradicting `README.md:77`). Same `.split()[0]` cleanup applies to `laneD_checker.py:90`.
>    - Lines `45` (`apply_acceptance_policy`) and `76` (`c.list_lora_adapters`) are not wrapped in `try/except`, so running the committed `falsify_probe.py` on `PR #59 @ 22ccaf93` and `PR #60 @ 7369d3ee` exits `1` with uncaught `ControllerError` / `LlamaClientError` tracebacks (`0` output lines) rather than printing the `F3_nan_verdict=raise:ControllerError` / `F4` / `F6_bool_id=raise:LlamaClientError` / `F10` lines reported in the comments above. Wrapping `F3` and `F6` in `try/except` (matching `F1`, `F4`, `F9`, `F10`) makes the probe reusable across fix PRs. (Also consider stubbing `"scale": "nan"` at `:75` to match `laneA_probes2.py:14` and `findings.md:60-62`.)
> 2. **Internal orchestration bus metadata in public `README.md` (`:9`, `:124`):** Please remove private internal bus references (`Divan bus seq 1737 by amp-vela`, `triaged on the bus at seq 1731`) and cite public GitHub links (e.g., `PR #11`) instead.
> 3. **Checker dependency prerequisites (`README.md:72, 88-98`):** In a stdlib-only environment matching `pyproject.toml`, `laneA_probes3.py`, `laneB_checker.py`, and `run_pytest_iso.py` exit `1` (`ModuleNotFoundError` for `pytest` / `jsonschema`), `laneA_probes2.py` and `falsify_probe.py` emit `ModuleNotFoundError` lines diverging from the pinned output hashes, and plain `unittest discover -s tests` hits `1` import error on `test_experiment_controller.py`. Please state `pytest` and `jsonschema` as checker prerequisites in `README.md:88` (or use inline stdlib fakes in `laneA_probes3.py` as `falsify_probe.py` already does) and clarify the `unittest` runner note.
> 4. **Internal doc / manifest / hash reconciliations:**
>    - `README.md:101`: remove *"Byte counts sit in MANIFEST.sha256"* (`MANIFEST.sha256` lists SHA-256 + filename only).
>    - `README.md:34, 139` & `issues.md:3`: reconcile *"Nothing has been filed"* with the PR body and live filed issues `#44`–`#58`.
>    - `README.md:67`: reconcile *"Total actionable findings: 16. F8 counts as a question, not a counted defect"* -> `15 defects + 1 open product question (16 items)`.
>    - `README.md:96`: `laneD_checker.py` hashes `git rev-parse HEAD` and `git ls-files`, so `7055aaa4b67337c7` does not match either `063aaee` (`c988d1a5...`) or PR `#43` (`a794e9ab...`); please clarify `HEAD`-dependence and refresh `MANIFEST.sha256` after edits.
>
> *(Non-blocking attribution note on `D2` / `#56`: accurate that `warp-drive` tracks no local receipt for `README.md:79`'s `16.71 us` / `4.90 s` / `4.22 ms` / `84,384 B` figures; those numbers originated in parent `siliconcordat/warp`'s Wave 4 run recorded in `siliconcordat/.github/STATUS.md`.)*

---

## 4. Audited File Manifest (`458608a351ac2033de51e17ee233f9f6a2b020ba`)

| File | Lines | Bytes | SHA-256 |
|---|---:|---:|---|
| `audits/2026-11-22/MANIFEST.sha256` | `10` | `874` | `ff3bc24a21d7546533786f86ec28246212e37966f7137bb83bb8e5f66015763c` |
| `audits/2026-11-22/README.md` | `142` | `9,533` | `e59f942d5028694b04353c61e9ad7ee0343e84b8250c66c011df1733bf8b1cea` |
| `audits/2026-11-22/findings.md` | `160` | `12,364` | `4b4359fd60010803fa0def83f0b5a1fdc70fd19f6fccc70b147ff9ae1fc3ea59` |
| `audits/2026-11-22/issues.md` | `293` | `12,358` | `69315366c2422bd087d83a407aeae4af67347f7e3c75a4af5605a1ab24a4aae8` |
| `audits/2026-11-22/checkers/falsify_probe.py` | `186` | `9,692` | `75f2dd59b1bf489944bdd8a11b05b112dd83d06fbcb7c4edffaee9036c3ae684` |
| `audits/2026-11-22/checkers/laneA_probes.py` | `98` | `5,639` | `af35c7b70a6c18c1c607c89f2a27f3bf34ef962f4126f94ba0f5c239b17e3e5f` |
| `audits/2026-11-22/checkers/laneA_probes2.py` | `35` | `2,017` | `36f040975de91000203d3adfa87c3fef9206228ebc6289675b8dcee97b5cb9b5` |
| `audits/2026-11-22/checkers/laneA_probes3.py` | `41` | `2,541` | `4d41b3deda84ad61456fa004131a702f244cd31f0ec849114704a4b20e0ac86e` |
| `audits/2026-11-22/checkers/laneB_checker.py` | `216` | `12,222` | `1c0c0bdcb26e88076f0108ecff04d2fa7cee00d25d8c4319580f4ecc58dc9675` |
| `audits/2026-11-22/checkers/laneD_checker.py` | `186` | `7,904` | `b7cb425ced7da0b1aa15ad4a7c0beb0437250c0eced6f0882d9b88a919f13580` |
| `audits/2026-11-22/checkers/run_pytest_iso.py` | `10` | `407` | `3354c7cdeb109afd73287c564e7522459253cfb9be72cc3dec0a1684fd3ba46b` |
