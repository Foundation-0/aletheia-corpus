# External, Deterministic, & Live Probe Delta-3 Audit — `Foundation-0/bayt-al-hikma` Socratic Seminar

- **Target Repo:** `publish/bayt-al-hikma-socratic-seminar`
- **Branch / Commit:** `feat/trans-historical-socratic-seminar-and-lean4 @ b23fb580f407c0c136941710f199f97341113628` (`+1` DCO ahead of `origin/main @ 066228b65c20673b541ecc4defa334bc16b2ead0`, `DIRTY=0`, `PYC=0`)
- **Upstream Mergeability:** `git merge-tree --write-tree origin/main HEAD -> RC=0` (`6b15c10971bbf51f6aa2be21f4abf19c97001539`)
- **Snapshot Integrity:** `50/50` clean archived files matched manifest SHA-256 digests (`bayt_socratic_seminar_delta3_manifest.txt`, `45,958` lines / `2,257,133 B`) in read-only `/dev/shm` staging prior to external dispatch.
- **Disjoint External Provenance:** Mistral Vibe `mistral-large-4-0` (`vibe 3.1.4`, disjoint from Delta-1 Hermes and Delta-2 Claude; strict read-only `--enabled-tools read_file`, resumed via session `b0add11b-05c9-cd5b-7677-2855b1fd39b8`, `RC=0`, `9,492 B`).
- **Final Verdict:** **`NEEDS-FIX`** (`HIGH 0` after live falsification of external `H-1` · **`MED 3` live-confirmed** · `LOW 5`)

---

## 1. Status of Prior Delta-2 Findings & External Hypotheses

- **Delta-2 `MED-1` (generator-frame escape & sandbox hardening) — `CLOSED`:** Verified via disjoint static audit AND live AST/subprocess probes that `audit_conjecture_ast` and `run_isolated_referee` reject `gi_frame.f_back.f_globals` (`SANDBOX_FORBIDDEN_ATTR`), `Yield`/`YieldFrom`/`Async*`/`Await`/`FormattedValue`, reducer shadowing (`SANDBOX_FORBIDDEN_NAME: Shadowing reducer sum forbidden`), and `eval`, while allowing pure-reducer inline `GeneratorExp` (`sum(x for x in c['xs']) == c['s']`).
- **Delta-2 `MED-2` (four seminar entrypoints `RC=2` & symlink refusal) — `CLOSED` on those `4` scripts:** Verified `verify_pilot1_theorems.py`, `verify_ablation_scorecard.py`, and `verify_s150_lean_theorems.py` exit `RC=2` with structured JSON (`SYMLINK_FORBIDDEN`, zero tracebacks) when invoked via symlinks, and `verify_all_seminar.py` handles structured errors. Three residual `RC=1`/symlink gaps remain in `M-1`, `M-2`, `M-3` below.
- **Delta-2 Doc / Depth / SHA Parity — `CLOSED`:** `MAX_JSON_DEPTH = 32`, `RecursionError -> JSON_DEPTH`, `8/8` studies, `60` root + `42` seminar pinned files, `91`/`94`/`121` + `36` Lean theorem counts, and SHA-256 DAG cascade (`3e380a7e...` / `81278f4e...` / `c93eea19...`) verified.
- **External `H-1` (`_ISOLATED_RUNNER_SOURCE` `globals()["__builtins__"] = {}` breaks `exec`) — `DISPROVED LIVE (FALSE POSITIVE)`:** Live execution of `run_isolated_referee` returns `PASS_WITNESS 1 1` and blocks `eval` (`SANDBOX_FORBIDDEN_NAME`), because CPython binds `_eval_cases.__builtins__` at `def` time inside `_make_runtime()` before `globals()["__builtins__"] = {}` runs.

---

## 2. Live-Reproduced Blocking `MED` Findings (`3`)

1. **`M-1` (`socratic-operator-seminar/socratic_operator_seminar.py:1693,1841-1846`) — Unhandled `UnicodeDecodeError` in `main()` (`RC=1` traceback):**
   - `build_self_test_certificate()` calls `read_regular_file_bytes(Path(__file__), "MISSING_SELF").decode("utf-8")` without converting `UnicodeDecodeError` to `SeminarError`, while `main()` catches only `(SeminarError, OSError)`.
   - **Live Repro:** Mocking `read_regular_file_bytes` to return `b"\xff\xfe"` and invoking `sos.main([])` raised unhandled `UnicodeDecodeError: 'utf-8' codec can't decode byte 0xff in position 0: invalid start byte` instead of emitting structured JSON with `RC=2`.
2. **`M-2` (`socratic-operator-seminar/socratic_operator_seminar.py:1127`) — Pre-validation sort raises unhandled `ValueError`/`TypeError`/`AttributeError`:**
   - `evaluate_seminar_session()` runs `ordered_turns = sorted(turns, key=lambda t: (int(t.get("round_num", 0)), str(t.get("turn_id", ""))))` *before* `validate_seminar_turn(turn)`.
   - **Live Repro:** Calling `sos.evaluate_seminar_session("S1", "scholars", "aletheia", "T1", [{"round_num": "bad", "turn_id": "t1"}])` raised unhandled `ValueError: invalid literal for int() with base 10: 'bad'`.
3. **`M-3` (`verify_all_standalone.py:50,790-873`) — Symlinked `Path(__file__)` not refused & missing structured `RC=2` error wrapper:**
   - Uses `REPO_ROOT = Path(__file__).resolve().parent` with no symlinked-entrypoint self-refusal and no top-level handler converting `OSError`/`UnicodeDecodeError`/`RecursionError` to structured JSON `RC=2`.
   - **Live Repro:** Running `sym_standalone.py --json` through a symlink exited **`RC=0`** instead of failing closed (`SYMLINK_FORBIDDEN`, `RC=2`).

### Non-Blocking Notes (`LOW 5`)
- `L-1`: `refuse_symlink_path` (`idx >= 1 or idx == len(parts) - 2`) skips checking the first component immediately after anchor `/`.
- `L-2`: `verify_all_seminar.py` `_run_cmd` invokes pillar subprocesses without a `timeout=`.
- `L-3`: `audit_conjecture_ast` does not ban `.format`/`.format_map` calls (harmless inside sandbox without floats, unlike self-AST guard).
- `L-4`, `L-5`: Tautological `case == case` oracle is intentionally tested in the anti-theater baseline (`base_good`), and `run_isolated_referee` indexes `raw_out[...]` directly on sealed subprocess JSON.

---

## 3. Deterministic, Lean 4, & Partial Mutation Results

| Check | Result | Details |
|---|---|---|
| `aletheia audit-check` (root) | **`PASS`** | `157` files (`45` `.py`, `34` `.json`), `0` findings |
| `aletheia audit-check` (seminar) | **`PASS`** | `46` files (`10` `.py`, `26` `.json`), `5/5` R4, `6` Lean (`S150Pilot1Theorems`), `0` findings |
| `3x -I` `verify_all_standalone.py --json` / text | **`PASS`** | `-I -B`, `-I -O -B`, `-I -B -W error` bit-identical (`3e380a7e3d81eceb16b748efd30482bc5d06ee9c834bcc36b4a6f83325198607` / `ceeed4299296a57512dec5a6128c32c8a418ddbc341f0cc5ce35600b1e67f2ce`) |
| `3x -I` `verify_all_seminar.py --json` | **`PASS`** | Bit-identical `SHA-256 = 81278f4e9e5aa037c8ddf5fe39eb9fe82069818b25dec9e7516c9ef6e3a44471` |
| `3x -I -B` R5 & standalone test suites | **`PASS ×3`** | `test_verify_all_standalone.py` (`RC=0` silent), `test_socratic_operator_seminar_r5.py` (`5/5 OK`), `test_pilot1_theorems_r5.py` (`5/5 OK`), `test_ablation_scorecard_r5.py` (`5/5 OK`), `test_verify_all_seminar_r5.py` (`4/4 OK`), `test_verify_s150_lean_theorems_r5.py` (`5/5 OK`) |
| Cold `--live-lean` (`Lean 4.36.0`) | **`RC=0` ×2** | `verify_s150_lean_theorems.py --check --live-lean` (`36` thms, `2fc4a0de...`) & `verify_all_seminar.py --live-lean --json` (`4/4` pillars, `42` files, `d13f60ad...`) |
| Dual `aletheia mutate` (halted early on `NEEDS-FIX`) | **3/6 modules `100%`** | `verify_all_standalone.py`: `66/66` default & `66/66` `require_ok` + `BoolOp 12/12`; `socratic_operator_seminar.py`: `126/126` default & `126/126` `require_ok` (1 `BoolOp` timed out at 60s before sweep was halted cleanly on `NEEDS-FIX`); `verify_pilot1_theorems.py`: `55/55` default & `55/55` `require_ok` |
