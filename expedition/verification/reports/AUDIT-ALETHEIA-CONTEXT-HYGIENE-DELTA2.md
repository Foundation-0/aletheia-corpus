# External & Deterministic Delta-2 Audit — `aletheia` `CS-26` Python 3.11 CI Fix (`#4186` / `#4193`)

- **Audit ID / Queue Item:** `AUDIT-ALETHEIA-CONTEXT-HYGIENE-DELTA2` (`#4193`, verifying strict `+1` FF Python 3.11 CI fix for live PR after `#4185` / `#4186`)
- **Timestamp (UTC):** `2026-11-26T21:27:00Z`
- **Target Repo / Branch / Commit:** `publish/aletheia-context-lifecycle` (`feat/context-lifecycle-and-cache-hygiene @ e31eb8487229db2e9b77154daadb282f965d4ff3`, strict `0 1` fast-forward commit ahead of Delta-1 `65218995823358a50e7ddfd8d9d66afa743cbee4`; only `tests/test_context_hygiene_r5.py` touched `-10/+5`; `aletheia/context_hygiene.py` untouched)
- **Mergeability & Hygiene:** `git merge-tree --write-tree origin/main HEAD` -> `RC=0` (`0` dirty, `0` `.pyc`)
- **External Auditor Provenance:** `qwen` (`qwen4-max`, disjoint from Delta-0 `claude 2.1.332`, Delta-1 `vibe` `mistral-large-4-0`, and Delta-1-fix `muse`; zero model/harness identity inside external prompts; resumed via session recovery on `read_file`-only mode) -> **`Verdict: PASS`** (`15,044 B`, `HIGH 0 · MED 0 · LOW 0`).
- **Deterministic Environment:** `CUDA_VISIBLE_DEVICES=""` `PYTHONDONTWRITEBYTECODE=1` `OPENBLAS_NUM_THREADS=1`
- **Verdict:** **`PASS`** (Ready for fast-forward push to existing live PR branch.)

---

## 1. Key Digests Verified (`HEAD == /dev/shm` Snapshot)

| File | Role | SHA-256 |
|---|---|---|
| `tests/test_context_hygiene_r5.py` | Modified (`-10/+5` in `test_34_*`) | `3aa5075bb12d744b9b11719da0742c150f47753f801b659eb2cfca6b911af50c` |
| `aletheia/context_hygiene.py` | Untouched | `9fef28548dd33f37b243b4f7d066c67aee2690c2d79eeb388d2252f74a6e0c12` |
| `tests/run_all.py` | Untouched | `11d5f5f6b9db73bf8fcff3d0469f5f4a6e3a0815c25c6160e0359bca9ca82b58` |

---

## 2. Delta-2 Fix Verification (`test_context_hygiene_r5.py:605-636`)

1. **Removal of Fragile `sys.setrecursionlimit(20)`:** Zero remaining references to `setrecursionlimit` across the `tests/test_context_hygiene_r5.py` suite.
2. **Real Deep Nesting Proof (`:606-608`):** Passes `"[" * 2000 + "1" + "]" * 2000` into `ch._loads_strict_exact`, verifying `AletheiaError.code == "CONTEXT_HYGIENE_JSON_DEPTH"` (hits CPython `json.loads` `RecursionError` below 2000 on 3.11/3.12/3.14, or iterative depth-64 cap `MAX_JSON_DEPTH` if C limit is higher).
3. **Deterministic Mutation Kill & Mock Cleanup (`:609-612`):** `with mock.patch.object(ch.json, "loads", side_effect=RecursionError("max recursion depth")):` injects `RecursionError` on shallow `'{"a": [1, 2]}'` inside a `with`-managed block so zero mock state leaks across `run_all.py`, killing mutations/deletions/mergers of `except RecursionError` (`context_hygiene.py:139-140`).
4. **Full Suite Mock Hygiene (`qwen4-max` Audit):** `163/163` patch calls across `tests/` are context-managed (`0` `patcher.start()`/`.stop()` leaks), `os.chdir` restored in `finally`, `CS-26` invariants/cache-discount arithmetic/`O_NOFOLLOW|O_NONBLOCK`/`RC=2` intact.

---

## 3. Deterministic, Mutation, & Hygiene Gates (`Python 3.14.8`, Note: `3.11` / `3.12` Not Locally On System PATH)

| Gate | Command / Scope | Observed Result |
|---|---|---|
| `aletheia audit-check` | `PYTHONPATH=".:$FM"` `audit-check . --no-isolated --strict-ancestors --strict-unseeded --scripts tests/test_context_hygiene_r5.py` | **`PASS`** (`763` files, `1/1` R4, `0` leaks, `0` `.pyc`, `0` bare asserts) |
| `aletheia safety-scan` | `safety-scan aletheia/context_hygiene.py` & `tests/test_context_hygiene_r5.py` | **`clean=True`, `0` findings** on both files |
| `3× -I` `--self-test --json` | `-I -B`, `-I -O -B`, `-I -B -W error` `cli.main(['context-hygiene','--self-test','--json'])` | **Bit-identical** (`2e389c127c1831c6880559ce84afa925b8bf7d1eaeab213cc15eb4a9fbcdb6c0` ×3) |
| R5 Unit Suite (`3× -I`) | `-I -B`, `-I -O -B`, `-I -B -W error` `tests/test_context_hygiene_r5.py` | **`34/34 OK ×3`** (`0.464s`, `0.479s`, `0.478s`) |
| Full Repo Suite (`3× -I`) | `-I -B`, `-I -O -B`, `-I -B -W error` `tests/run_all.py` | **`299/299 OK ×3`** (`58.215s`, `57.711s`, `72.100s`) + `13/13` mutation self-check |
| Dual `aletheia mutate` | `default` & `--guards require_ok` (`aletheia/context_hygiene.py`, `--max-mutants 0`) | **`55/55 = 100.0%` KILLED** (`0` survived, `default`) & **`55/55 = 100.0%` KILLED** (`0` survived, `--guards require_ok`) |

---

## 4. Final Verdict

**`PASS`** — Strict `+1` fast-forward commit `e31eb8487229db2e9b77154daadb282f965d4ff3` resolves the Python 3.11 `setrecursionlimit(20)` CI regression cleanly (`HIGH 0 · MED 0 · LOW 0`), passes `3× -I` (`299/299` + `34/34`), `55/55` dual mutation testing, and `audit-check` + per-file `safety-scan`. *(Honest environment note: Python `3.11`/`3.12` binaries are absent from local `PATH`; cross-version 3.11 robustness is verified by deterministic AST/stdlib analysis while runtime execution was verified under Python `3.14.8`.)*
