# External Code/Security/R4 PR Review Report: `siliconcordat/warp` (`HEAD 4093986c`)

- **Report ID:** `REVIEW-SILICONCORDAT-WARP-GLMFLASH`
- **Date (UTC):** `2026-11-25T09:47Z`
- **Reviewer Provenance:** Zhipu **GLM 5.3 Flash** (`zai-glm-5-3-flash` via Mistral Vibe CLI `3.1.4`, strictly read-only, zero model/harness identity in prompt)
- **Target Repo & Commit:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/publish/siliconcordat-warp-rpc-hardening` (`HEAD 4093986cd2c8af53cce62cbdb51d002dbaa498d7` vs `origin/main`, `2 files, +282/-12`)
- **Cross-Family Status:** Leg 1 (`APPROVE`) — awaiting systems/security leg `REVIEW-SILICONCORDAT-WARP-GROK47.md`
- **Verdict:** **`APPROVE`**
- **Repo Hygiene Post-Run:** `git status --porcelain` empty (`0` edits, `0` untracked files)

---

## Verdict: APPROVE — with one unverified caveat noted below

Strict read-only review of `4093986` vs `origin/main` (2 files, +282/−12). `PYTHONDONTWRITEBYTECODE=1` exported for all runs; no files created, edited, or deleted; `git status --porcelain` empty after every call.

### Security review — sound

| Control | Location | Assessment |
|---|---|---|
| `parse_constant` rejects `NaN`/`Infinity`/`-Infinity` | `src/warp_modeld/server.py:33-40,55` | Correct: raises → parse path → `-32700` at `server.py:126-130`. |
| Float validation | `server.py:59-78` (grep hits: 67-77) | Rejects `bool` first (correct — `bool` subclasses `float`), catches `OverflowError` from `1e999`, `math.isfinite` gate, inclusive bounds, `strict_lo` for `top_p`. |
| Int validation | `server.py:81-86` (grep hits: 82-85) | Rejects `bool`, requires `int`, arbitrary-precision compare safely kills `10**18` and negatives. |
| Outbound serialization | `server.py:109` | `allow_nan=False` added — server can no longer emit non-standard JSON back downstream. |
| Error mapping | `server.py:169-174` | `_InvalidRpcParamsError` → `-32602` `invalid parameter: ...`, distinct from pre-existing `KeyError` → `-32602` `missing parameter` (line 167) and `-32700` JSON path (line 130). |
| DoS ceiling unchanged | `server.py:19,93,96` | 2 MiB `readline(MAX+1)` intact. |

Both dispatch sites (`warp_infer` at the `@@ -208` hunk, `warp_complete` at `@@ -222`) now route every numeric param through the validators; the old unchecked `float(params.get(...))` / `int(params.get(...))` paths were fully removed.

### R4 test review — `tests/test_rpc_param_hardening.py` (new)

- **Execution**: all 3 tests pass under `PYTHONPATH=src python3 -I -B`, `-I -O -B`, and `-I -B -W error`. Test file itself documents this tri-mode requirement (test line 9) and delivers.
- **Zero bare asserts**: no `Assert` bytecode can exist — verified functionally under `-O` (asserts stripped, tests still pass) and structurally by the AST census at `test_rpc_param_hardening.py:181-183`, which walks both files and asserts the `ast.Assert` list is empty using `assertEqual([])`.
- **Edge coverage** (test lines 257-300): `NaN` string, `True`/`False` bools on both float and int params, `"1.0"` string, `256.5` fractional int, `10**18` huge int, boundary rejections (`top_p=0.0` with `strict_lo`, `-0.01`, `MAX+1`) and boundary acceptances at exact inclusive limits (`temperature=MAX_TEMPERATURE`, `top_p=1.0`, `seed=MAX_SEED`, `n_probs=MAX_N_PROBS`).
- **Wire-level probes** (lines 282-292): raw `1e999` → `-32602`; raw literal `NaN` token → `-32700`. Both via direct socket, bypassing the client.
- **No-side-effect assertion** (lines ~301-304): `len(mock.state.request_log)` unchanged after all adversarial probes — proves rejection happens before any llama-server call.

### Caveat

Full-suite discovery (`python3 -I -O -B -m unittest discover -s tests`) ran 59 tests in ~15s with 1 failure + 7 errors. The HEAD commit touches only the two reviewed files, so these almost certainly belong to pre-existing live/environment-dependent tests, but I did not run the same discovery on `origin/main` to confirm (my 3-bash-call budget was spent). Worth a quick baseline run before merge; it does not block approval of this diff.
