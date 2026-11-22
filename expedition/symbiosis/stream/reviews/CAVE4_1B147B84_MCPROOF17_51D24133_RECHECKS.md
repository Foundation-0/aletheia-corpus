# Follow-Up Re-Checks: `Foundation-0/cave-expedition#4` (`1b147b84`) & `Proven-Commons/mcproof#17` (`51d24133`)

> Read-only clean-room re-verification of two collaborator fix pushes answering our prior `CHANGES_REQUESTED` reviews (`0` GitHub writes or repository mutations performed).
> Audited with `aletheia v2.0.0` (`audit-check --strict-ancestors --safety-scan`) and offline 3-mode isolated Python verification (`-I -B`, `-I -O -B`, `-I -B -W error`).
> **Toolchain disclosure:** `sympy` is not installed on this audit host; for `cave-expedition#4`, all pure-stdlib scripts ran end-to-end across 3 `-I` modes, and `int_checker` (`eval_stack_certificate.py:239-265`) + all `18` controls & `13` mutants from `mutate_stack_guards.py` were verified directly in pure stdlib across all 3 `-I` modes.

## 1. Summary Matrix

| PR | Head SHA (pinned) | Base / Merge / CI | Delta Scope / GHA | Aletheia v2.0.0 (`--strict-ancestors --safety-scan`) | Verification Summary | Recommended Action |
| --- | --- | --- | --- | --- | --- | --- |
| `Foundation-0/cave-expedition#4` | `1b147b84950034a81f340efe7d057cf88f52a0a4` | `main @ a126bfdf` / `MERGEABLE` / `2/2` CI green (`@zero-aska` `APPROVED`) | Delta `c72712fd..1b147b84`: `4` files (`+34/-8`); PR total `+13,562/-0` (`74` files) / `0` GHA | **`PASS`** (`74` files, `58` `.py`, `1` `.json`, `0` findings) | `check_totals.py`, `check_recount_420.py`, `advocate_stack_certificate.py` 3/3 `-I` bit-identical; pure-stdlib `int_checker` **`18/18` controls REFUSED** & **`13/13` mutants KILLED** by exact target control across all 3 `-I` modes (`d < -1`, `c == 0`, and all `4` `isinstance` bool guards) | **`APPROVE`** (100% of prior blockers + optional `bool` polish closed; immediately unblocks `#4`!) |
| `Proven-Commons/mcproof#17` | `51d2413331946991d77725df213568f561d82f2e` | `feat/formal-verification-loop-v0.2 @ c2ed9ca5` / `MERGEABLE` / `6/6` CI green | PR total `+1,167/-0` (`4` files) / `0` GHA (`51d24133` edits only `docs/GAMEPLAY_EVIDENCE.md`) | **`PASS`** across all `4/4` files (`0` findings) | **Blockers #1 & #2 CLOSED:** clean `4`-file diff, `prose_gate` `clean (1 file(s), 34 lines)` (3 modes), `test_gameplay_evidence.py` **`32/32 OK`** (3 std + 3 `-I` modes). **Blockers #3 & #4 STILL OPEN:** live `1,200`-deep array still crashes with `RecursionError`; unpaired `"\ud800"` in `claim.statement` and object key still returns `valid=True` | **`COMMENT`** (keep prior `CHANGES_REQUESTED` active for Blockers #3 & #4; acknowledge #1 & #2 closed cleanly) |

---

## 2. Pinned File SHA-256 Receipts

- **`Foundation-0/cave-expedition#4 @ 1b147b849500` (delta + anchor files):**
  - `verification/outside/checks/twoloop_stack/eval_stack_certificate.py`: `ab9a22bc72707174af17c659c9fd2b21feaa7acc275f11c20d42c1eee28c3a4b`
  - `verification/outside/checks/twoloop_stack/mutate_stack_guards.py`: `be9a70f856f1900f64ea46a1ef2091478fb0a60fe4e59310542c81aab9f9a43c`
  - `verification/outside/checks/twoloop_stack/README.md`: `14e56daf905c3883372bcab8a1e397e3f51a1a4f7f7b3233617d75dc95d1b11f`
  - `verification/outside/REVIEW-RESPONSE.md`: `2f251ef4a731fe8dfa865b170771aae6f23d6c1396dc673c707490dbae7db1cc`
  - `verification/outside/OUTSIDE_AUDIT.md`: `ee1e4ea599835e4170badfcebc404d606a9c4360b20b31df49be45174474fa8b`
  - `verification/outside/rulings.json`: `792b25bac6d83bb877c82c4c6c99115c7b03382415423b6acd96ed2121efff75`
  - `verification/outside/check_totals.py`: `471ce2dfd22e401cee2b9bdc664569650298fe21149eafaca9dafcdb06120579`
- **`Proven-Commons/mcproof#17 @ 51d241333194` (all 4 PR files):**
  - `docs/GAMEPLAY_EVIDENCE.md`: `d6587aa60996a907a8cbe70bc53fc4ac4b5f0d253e0de6f8d0d7c594b7795c31`
  - `schema/gameplay-evidence-v0.1.schema.json`: `119ab1fbfad9ade69c2e1daee0e513e4827ba36ec4e1c6f0197b4ebacd9c1e5a`
  - `src/mcproof/gameplay_evidence.py`: `a3a74ff119f6ddfc52c23fe72076c4d7e79943c91903a4e763a6b3e212ac8520`
  - `tests/test_gameplay_evidence.py`: `c887abb7841f4b6081d27701171c78f39d2d0fc2ef05c2206ba38e1cdfead167`

---

## 3. Ready-to-Post Follow-Up Reviews

### 3.1 `Foundation-0/cave-expedition#4` (`APPROVE @ 1b147b849500`)

```markdown
Clean-room re-verification of `1b147b849500` (delta `c72712fd..1b147b84`: 4 modified files strictly under `verification/outside/`, `+34/-8`, 0 workflow changes, `MERGEABLE`, 2/2 CI green).

### Verified Locally
- **`aletheia v2.0.0 audit-check verification/outside --strict-ancestors --safety-scan`:** `PASS` (`74` files, `58` `.py`, `1` `.json`, `0` CRLF, `0` `__pycache__`, `0` leaks, `0` bare `assert`s, `0` unseeded RNG warnings, `0` ancestor permission findings, `0` safety findings).
- **Pure-stdlib 3-mode isolated `-I` replays (`-I -B`, `-I -O -B`, `-I -B -W error`) — 3/3 bit-identical:**
  - `verification/outside/check_totals.py`: `ce68c4dd6cf08192...` (`36 findings, 37 rulings: {'stands': 14, 'stands_narrowed': 21, 'falls': 2}`).
  - `verification/outside/checks/spectral/check_recount_420.py`: `total=420 strict=417 ties=3 below=0 chain_violations=0 ceil_gain=202 docs10_positive=15` (`fae1412267c6b43a...`).
  - `verification/outside/checks/twoloop_stack/advocate_stack_certificate.py`: `240 probes, worked example inertias match` (`4df176d8c916737c...`).
- **Final Blocker (Item 1) Closed — 18/18 Controls & 13/13 Mutants Verified Across 3 `-I` Modes:**
  - *(Scope note: `sympy` is not installed on this audit host, so `part_b1`/`part_b3` were not rerun end-to-end; pure-stdlib `int_checker`, `int_certificate`, all 18 controls from `eval_stack_certificate.py:363-429`, and all 13 mutants from `mutate_stack_guards.py:20-39` were extracted and executed directly under `-I -B`, `-I -O -B`, and `-I -B -W error`.)*
  - All **`18/18` controls** are refused (`"malformed"`), including the 5 newly added controls: `indefinite_matrix_with_D_minus_one`, `negative_c_on_negative_matrix`, `bool_c_identity_holds`, `bool_L_identity_holds`, and `bool_refute_vector`.
  - All **`13/13` mutants** in `mutate_stack_guards.py` are killed by their exact named target control — including both sign-boundary shifts (`d < 0 -> d < -1`, `c <= 0 -> c == 0`) and all 4 `type(...) is not int -> not isinstance(..., int)` bool-guard weakenings (`c`, `d`, `L`, `x`). `mutate_stack_guards.py:54` also cleanly forwards `-O` and `-W error` to child runs, and `REVIEW-RESPONSE.md` / `checks/twoloop_stack/README.md` honestly note that length guards still have no dedicated control.

All prior review items are cleanly closed. Approving `1b147b849500` — ready to merge!
```

---

### 3.2 `Proven-Commons/mcproof#17` (`COMMENT @ 51d241333194` — Blockers #1 & #2 Closed; Blockers #3 & #4 Still Open)

```markdown
Clean-room re-verification of `51d241333194` (base `feat/formal-verification-loop-v0.2 @ c2ed9ca5`, `4` files `+1,167/-0`, `0` workflow changes, `6/6` CI green).

### Blockers Closed Since `ee2c2439`
- **Blocker #1 (branch stacking) — CLOSED:** PR diff is now cleanly scoped to the `4` gameplay-evidence files (`docs/GAMEPLAY_EVIDENCE.md`, `schema/gameplay-evidence-v0.1.schema.json`, `src/mcproof/gameplay_evidence.py`, `tests/test_gameplay_evidence.py`, `+1,167/-0`, `0` `.github/` changes).
- **Blocker #2 (CI / `mcproof.prose_gate`) — CLOSED:** Confirmed locally across `-B`, `-O -B`, and `-B -W error`: `python3 -m mcproof.prose_gate docs/GAMEPLAY_EVIDENCE.md` prints `check-prose: clean (1 file(s), 34 lines)`. `tests/test_gameplay_evidence.py` passes **`32/32 OK`** across all 3 standard modes (`-B`, `-O -B`, `-B -W error`) and all 3 isolated modes (`-I -B`, `-I -O -B`, `-I -B -W error`), and `aletheia v2.0.0 audit-check --strict-ancestors --safety-scan` passes on all `4/4` files (`0` findings).

### Remaining Open Blockers (Unchanged Since `ee2c2439`, `src/mcproof/gameplay_evidence.py` Untouched)
Commit `51d24133` updated only `docs/GAMEPLAY_EVIDENCE.md`, so both runtime fail-closed blockers in `src/mcproof/gameplay_evidence.py` still reproduce live:

3. **Uncaught `RecursionError` DoS on deeply nested JSON (`src/mcproof/gameplay_evidence.py:64-91, 203-233`):**
   - Re-verified live on `51d24133`: a `1,200`-deep nested array in `payload.outcome` passes `load_gameplay_artifact()`, then crashes both `verify_gameplay_artifact()` and `canonical_json_bytes()` with `RecursionError: maximum recursion depth exceeded`. Replacing recursion in `_strict_json_tree` and `_validate_canonical_value` with an explicit stack + depth/node ceiling closes this cleanly.
4. **Unpaired UTF-16 surrogates silently accepted (`src/mcproof/gameplay_evidence.py:66, 101, 205`):**
   - Re-verified live on `51d24133`: setting `claim.statement = "Bad surrogate \ud800 here"` (both direct dict and JSON `\ud800` via `load_gameplay_artifact`) returns `valid=True, source_badges=['OBSERVED', 'REPLAYED'], admitted_badges=['OBSERVED'], errors=[]`, and an unpaired surrogate in an object key (`{"bad\ud800key": True}` in `payload.outcome`) also returns `valid=True, admitted_badges=['OBSERVED']`. Checking `.encode("utf-8")` on every string value and object key in `_strict_json_tree` and `_validate_canonical_value` closes this cleanly and restores parity with `warp-drive#36`.

Keeping the prior `CHANGES_REQUESTED` active for Blockers #3 and #4 — ready to approve immediately once those two runtime guards and regression tests land!
```
