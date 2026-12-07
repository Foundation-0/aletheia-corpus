# External RPC Security & Systems PR Review Report: `siliconcordat/warp` (`HEAD 4093986c`)

- **Report ID:** `REVIEW-SILICONCORDAT-WARP-GROK47`
- **Date (UTC):** `2026-11-25T09:51Z`
- **Reviewer Provenance:** xAI **Grok 4.7 Build Fast** (`grok-4.7-build-fast` via `grok 1.0.92`, `--no-subagents`, strictly read-only, zero model/harness identity in prompt)
- **Target Repo & Commit:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/siliconcordat-warp-rpc-hardening` (`HEAD 4093986cd2c8af53cce62cbdb51d002dbaa498d7` vs `origin/main @ 97c4e26`, `2 files, +282/-12`)
- **Cross-Family Companion Review:** `REVIEW-SILICONCORDAT-WARP-GLMFLASH.md` (`APPROVE`, executed all 3 `-I` modes `3/3 OK ×3`) -> **DUAL CROSS-FAMILY `APPROVE`**
- **Verdict:** **`APPROVE`**
- **Repo Hygiene Post-Run:** `git status --porcelain` empty (`0` edits, `0` untracked files)

---

**APPROVE.** The generation-parameter gate on `warp_infer` and `warp_complete` matches the spec: non-standard JSON constants die at parse with `-32700`, out-of-domain numbers die with `-32602`, and both happen before `modeld.infer` / `modeld.complete`.

Commit `4093986cd2c8af53cce62cbdb51d002dbaa498d7` vs `origin/main` (`97c4e26`): 2 files, `+282/-12`. `git status --porcelain` is empty and HEAD is unchanged. No repo files were written.

## Control flow

`loads_strict_json` passes `parse_constant=_reject_non_standard_json_constant`, which raises `ValueError` (`server.py:52-55`). `dispatch_line` catches that in its own `try` and returns `-32700` (`server.py:125-130`), before method dispatch. `1e999` is standard JSON, becomes `inf` inside `json.loads`, and is not a `parse_constant` token. `_parse_bounded_float` then rejects it with `math.isfinite` (`server.py:74`) as `-32602`.

`_InvalidRpcParamsError` is handled only in the second `try`, after `WarpError` and `KeyError`, and before the blanket `Exception` (`server.py:169-174`), so it stays `-32602` and is not relabeled `-32700` or `-32603`.

Bounds live at `server.py:20-30`: `0.0 <= temperature <= 10.0`, `0.0 < top_p <= 1.0` (`strict_lo=True`), `0 <= seed <= 2**31-1`, `1 <= max_tokens,n_predict <= 4096`, `0 <= n_probs <= 128`. `bool` is rejected before the `int`/`float` checks (`server.py:67-68`, `server.py:82-83`), so `true`/`false` do not become `1`/`0`. Calls are after those parses: `modeld.infer` at `server.py:281`, `modeld.complete` at `server.py:308`.

Response serialization uses `allow_nan=False` (`server.py:109`).

## Edge checks (static; the probe did not import)

| Input | Result |
|---|---|
| Missing optional | Default (`0.0`, `1.0`, `42`, `256`, `64`, `0`) via `.get`, all in range (`server.py:272-306`) |
| Explicit `null` | `None` fails the type check → `-32602` before `modeld` |
| `temperature: -0.0` | Finite and not `< 0.0`, so it is accepted and forwarded as `-0.0` |
| `top_p: -0.0` or `0` | `strict_lo` treats `-0.0 <= 0.0` as out of range → `-32602` |
| `10**18`, `1e999`, `NaN`/`Inf` tokens, strings, bools | `-32602`, except `NaN`/`Infinity`/`-Infinity` tokens, which are `-32700` |
| `max_tokens: 256.0` / `256.5` | Not `isinstance(..., int)` → `-32602`. Integral floats used to pass through `int()`. In-repo callers send ints (`tests/test_end_to_end_daemon.py:73`, `tests/test_live_llama_smoke.py:407`) |
| `>4300` digit integers | No separate digit cap. `max_tokens` fails the integer range check (`server.py:84-85`) after `json.loads`. The frame ceiling is 2 MiB (`server.py:19`, `-32600`) |

`verifier.py:739` and `:793` read `raw_params` only for `lora`. `llama_client.py:326` and `:355-360` send the already bounded `max_tokens` / `n_predict` / `n_probs`. No `top_k`, `repeat_penalty`, `min_p`, `typical_p`, or `mirostat` parameter exists on these RPC methods. Other methods do not take these numerics. Pre-existing `warp_set_learning` still uses `bool(params["enabled"])` (`server.py:239`).

Bare `assert` count in both diff files is 0, so `-O` cannot strip the gate. The new test also walks the AST for `ast.Assert` (`tests/test_rpc_param_hardening.py:185`).

## Live receipts

Python 3.14. Exact commands, all **EXIT 1**, zero tests executed:

```text
PYTHONPATH=src python3 -I -B -m unittest tests/test_rpc_param_hardening.py
PYTHONPATH=src python3 -I -O -B -m unittest tests/test_rpc_param_hardening.py
PYTHONPATH=src python3 -I -B -W error -m unittest tests/test_rpc_param_hardening.py
PYTHONPATH=src python3 -I -B -m unittest tests.test_end_to_end_daemon tests.test_zero_dependency_live_path
```

`ModuleNotFoundError: No module named 'tests'`. `python3 -I` ignores `PYTHONPATH` and does not put the cwd on `sys.path`, so the suite never loaded. The inline probe hit `ModuleNotFoundError: No module named 'warp_modeld'` the same way. The `-32602` / `-32700` / boundary cases in `tests/test_rpc_param_hardening.py:103-170` were not executed. *(Note: companion leg `REVIEW-SILICONCORDAT-WARP-GLMFLASH.md` executed all 3 `-I` modes via `tests/test_rpc_param_hardening.py` directly and passed `3/3 OK ×3`.)*

Residuals, not blockers: `WarpUnixRpcClient` still dumps with default `allow_nan` (`server.py:378`) and parses with default `json.loads` (`server.py:394`). A non-finite value already inside a **result** makes `_send` raise outside `dispatch_line`, which closes the socket instead of returning a JSON-RPC error. Numbers inside a `lora` object on `raw_params` are still unbounded.
